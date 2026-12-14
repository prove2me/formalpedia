-- Prove2me | solution 1 for FixpReciprocal.SLReduces_trans
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:06:02.41951+00:00
-- url     : https://prove2.me/submissions/47cfdfef-5dd0-4546-ac9a-b1b130ddffc0

import Mathlib
import Definitions.hex_96.hex_52.Def_FixpReciprocal_RealSearch
import Definitions.hex_cd.hex_4d.Def_FixpReciprocal_SLReduces

open FixpReciprocal OnlineCRS.Combine Turing StateTransition

namespace SLComposition

abbrev W := List Sym
abbrev Tr := ℕ × ℚ × ℚ

def combine (s : List Tr) (e : Tr) : Tr :=
  let d := s.getD e.1 (0, 0, 0)
  (d.1, e.2.1 * d.2.1, e.2.1 * d.2.2 + e.2.2)

theorem entry {s : List Tr} {i : ℕ} (hi : i < s.length) :
    s.getD i (0, 0, 0) ∈ s := by
  simp [List.getD, List.getElem?_eq_getElem hi]

theorem recovered {m n k : ℕ} (r s : List Tr) (hr : r.length = n)
    (hb : ∀ e ∈ r, e.1 < m) (z : Fin k → ℝ) :
    recover n (r.map (combine s)) z = recover n r (recover m s z) := by
  funext i
  have h : i.val < r.length := hr.symm ▸ i.isLt
  have h' := hb _ (List.getElem_mem h)
  simp only [recover, List.getD, List.getElem?_map, List.getElem?_eq_getElem h,
    Option.map_some, Option.getD_some, lookup, dif_pos h', combine, Rat.cast_add, Rat.cast_mul]
  ring

abbrev Pn := Polynomial ℕ
open Polynomial

theorem monoEval (p : Pn) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using Nat.add_le_add hp hq
  | monomial n c => simp only [eval_monomial]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

abbrev Mem {K : Type} (G : K → Type) := ∀ k, List (G k)

/- A block has a finite set of labels. `Path` counts an upper bound on the
   number of transitions and permits unused time at the endpoint. Relabelling
   replaces the halt of one block by the entry point of its continuation. -/
section Blocks
variable {K : Type} {G : K → Type} {S : Type} [DecidableEq K]

structure Block (G : K → Type) (S : Type) where
  L : Type
  [fin : Fintype L]
  start : L
  code : L → TM2.Stmt G L S

attribute [instance] Block.fin

inductive Path {L : Type} (M : L → TM2.Stmt G L S) :
    TM2.Cfg G L S → TM2.Cfg G L S → ℕ → Prop
  | refl (a) (n) : Path M a a n
  | step {l v s c n} : Path M (TM2.stepAux (M l) v s) c n →
      Path M ⟨some l, v, s⟩ c (n+1)

variable {L : Type} {M : L → TM2.Stmt G L S}
  {a b c : TM2.Cfg G L S} {n m : ℕ}

theorem Path.trans (h : Path M a b n) (g : Path M b c m) : Path M a c (n + m) := by
  induction h with
  | refl _ n =>
    induction g generalizing n with
    | refl => constructor
    | step _ ih => exact .step (ih n)
  | step _ ih => rw [Nat.succ_add]; exact .step (ih g)

theorem Path.weaken (h : Path M a b n) (hm : n ≤ m) : Path M a b m := by
  induction h generalizing m with
  | refl => constructor
  | step _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .step (ih (by omega))

theorem Path.ofEval (h : EvalsToInTime (TM2.step M) a (some b) n) : Path M a b n := by
  obtain ⟨⟨t,e⟩,le⟩ := h
  suffices Path M a b t from this.weaken le
  clear le
  induction t generalizing a with
  | zero => simp at e; subst b; constructor
  | succ t ih =>
    rw [Function.iterate_succ_apply] at e
    rcases a with ⟨_|l,v,s⟩
    · have he : (flip bind (TM2.step M))^[t] (none : Option (TM2.Cfg G L S)) = none :=
        Function.iterate_fixed (by rfl) _
      change (flip bind (TM2.step M))^[t] none = some b at e
      rw [he] at e
      cases e
    · exact .step (ih e)

theorem Path.toEval (h : Path M a b n) :
    Nonempty (EvalsToInTime (TM2.step M) a (some b) n) := by
  induction h with
  | refl => exact ⟨⟨⟨0,rfl⟩,Nat.zero_le _⟩⟩
  | step _ ih =>
    obtain ⟨⟨⟨t,e⟩,le⟩⟩ := ih
    exact ⟨⟨⟨t+1, by rw [Function.iterate_succ_apply]; exact e⟩,Nat.succ_le_succ le⟩⟩

def Runs (B : Block G S) (d : S) (x y : Mem G) (t : ℕ) : Prop :=
  Path B.code ⟨some B.start, d, x⟩ ⟨none, d, y⟩ t

section Rename
variable {L' : Type} (i : L → L') (e : Option L')

def jump : Option L' → TM2.Stmt G L' S
  | none => .halt
  | some l => .goto (fun _ => l)

def rename : TM2.Stmt G L S → TM2.Stmt G L' S
  | .push k f q => .push k f (rename q)
  | .peek k f q => .peek k f (rename q)
  | .pop k f q => .pop k f (rename q)
  | .load f q => .load f (rename q)
  | .branch f q r => .branch f (rename q) (rename r)
  | .goto f => .goto (i ∘ f)
  | .halt => jump e

def relabel (a : TM2.Cfg G L S) : TM2.Cfg G L' S :=
  ⟨a.l.elim e (some ∘ i), a.var, a.stk⟩

theorem rename_aux (q : TM2.Stmt G L S) (v : S) (s : Mem G) :
    TM2.stepAux (rename i e q) v s = relabel i e (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | halt => cases e <;> rfl
  | goto => rfl
  | branch f p q hp hq => cases h : f v <;> simp [rename,h,hp,hq]
  | _ => simp_all [rename]

theorem Path.rename {N : L' → TM2.Stmt G L' S}
    (eq : ∀ l, N (i l) = rename i e (M l)) (h : Path M a b n) :
    Path N (relabel i e a) (relabel i e b) n := by
  induction h with
  | refl => constructor
  | @step l v s c t _ ih =>
    change Path N ⟨some (i l),v,s⟩ _ _
    apply Path.step
    rwa [eq, rename_aux]

end Rename

variable {d : S} {x y z : Mem G} {A B : Block G S}

def seq (A B : Block G S) : Block G S where
  L := A.L ⊕ B.L
  start := .inl A.start
  code := Sum.elim (fun l => rename Sum.inl (some (.inr B.start)) (A.code l))
    (fun l => rename Sum.inr none (B.code l))

theorem Runs.seq (h : Runs A d x y n) (g : Runs B d y z m) :
    Runs (seq A B) d x z (n + m) := by
  exact (Path.rename (N := (SLComposition.seq A B).code) Sum.inl
    (some (.inr B.start)) (fun _ => rfl) h).trans
    (Path.rename (N := (SLComposition.seq A B).code) Sum.inr none (fun _ => rfl) g)

def atom (q : TM2.Stmt G Unit S) : Block G S := ⟨Unit, (), fun _ => q⟩

theorem atomic {q : TM2.Stmt G Unit S} (h : TM2.stepAux q d x = ⟨none,d,y⟩) :
    Runs (atom q) d x y 1 := by
  apply Path.step
  change Path _ (TM2.stepAux q d x) _ 0
  rw [h]
  constructor

def noop : Block G S := atom .halt

theorem skip (s : Mem G) : Runs noop d s s 1 := atomic rfl

variable (k : K) (save : S → Option (G k) → S) (p : S → Bool)

def dispatch (d : S) (loop : Bool) (A B : Block G S) : Block G S where
  L := Option (A.L ⊕ B.L)
  start := none
  code
    | none => .peek k save (.branch p
        (.load (fun _ => d) (.goto (fun _ => some (.inl A.start))))
        (.load (fun _ => d) (.goto (fun _ => some (.inr B.start)))))
    | some (.inl l) => rename (some ∘ Sum.inl) (if loop then some none else none) (A.code l)
    | some (.inr l) => rename (some ∘ Sum.inr) none (B.code l)

theorem Runs.no {loop : Bool} (e : p (save d (x k).head?) = false) (h : Runs B d x y n) :
    Runs (dispatch k save p d loop A B) d x y (n+1) := by
  apply Path.step
  simp only [dispatch, TM2.stepAux, e, cond_false]
  exact Path.rename (N := (dispatch k save p d loop A B).code)
    (some ∘ Sum.inr) none (fun _ => rfl) h

theorem Runs.yes (e : p (save d (x k).head?) = true) (h : Runs A d x y n) :
    Runs (dispatch k save p d false A B) d x y (n+1) := by
  apply Path.step
  simp only [dispatch, TM2.stepAux, e, cond_true]
  exact Path.rename (N := (dispatch k save p d false A B).code)
    (some ∘ Sum.inl) none (fun _ => rfl) h

theorem Runs.more (e : p (save d (x k).head?) = true) (h : Runs A d x y n)
    (g : Runs (dispatch k save p d true A B) d y z m) :
    Runs (dispatch k save p d true A B) d x z (n+m+1) := by
  apply Path.step
  simp only [dispatch, TM2.stepAux, e, cond_true]
  exact (Path.rename (N := (dispatch k save p d true A B).code)
    (some ∘ Sum.inl) (some none) (fun _ => rfl) h).trans g

open Function

variable (i j : K) (f : G i ≃ Sym) (g : G j ≃ Sym)
  (put : S → Option Sym → S) (get : S → Option Sym)

def move (d : S) : Block G S :=
  let read := fun v o => put v (o.map f)
  dispatch i read (fun v => (get v).isSome) d true
    (atom (.pop i read (.push j (fun v => g.symm ((get v).getD 0)) (.load (fun _ => d) .halt))))
    noop

theorem moved (he : ∀ o, get (put d o) = o) (hne : i ≠ j)
    (m : W → W → Mem G)
    (hi : ∀ a b, m a b i = a.map f.symm)
    (hu : ∀ a b c, update (update (m (c::a) b) i (a.map f.symm)) j
      (g.symm c :: m (c::a) b j) = m a (c::b)) (a b : W) :
    Runs (move i j f g put get d) d (m a b) (m [] (a.reverse ++ b)) (2*a.length+2) := by
  induction a generalizing b with
  | nil =>
    apply Runs.no
    · simp [hi,he]
    · exact skip _
  | cons c a ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    have h := ih (c::b)
    rw [show 2*(a.length+1)+2 = 1+(2*a.length+2)+1 by omega]
    refine Runs.more _ _ _ ?_ (atomic ?_) h
    · simp [hi,he]
    simp only [TM2.stepAux, hi, List.map_cons, List.head?_cons, Option.map_some,
      Equiv.apply_symm_apply, he, Option.getD_some, List.tail_cons, update_of_ne (Ne.symm hne), hu]

end Blocks

/- Simulate a machine on a subset of a larger machine's stacks, leaving all
   other stacks unchanged. The old internal state is a retract of the new one. -/
section Embed
variable {K H S V L : Type} [DecidableEq K] [DecidableEq H]
variable {G : K → Type} {D : H → Type} (i : K → H)
  (e : ∀ k, G k ≃ D (i k)) (v : S → V) (u : V → S)

def embed : TM2.Stmt G L S → TM2.Stmt D L V
  | .push k f q => .push (i k) (fun w => e k (f (u w))) (embed q)
  | .peek k f q => .peek (i k) (fun w o => v (f (u w) (o.map (e k).symm))) (embed q)
  | .pop k f q => .pop (i k) (fun w o => v (f (u w) (o.map (e k).symm))) (embed q)
  | .load f q => .load (v ∘ f ∘ u) (embed q)
  | .branch f q r => .branch (f ∘ u) (embed q) (embed r)
  | .goto f => .goto (f ∘ u)
  | .halt => .halt

def liftCfg (r : Mem G → Mem D) (a : TM2.Cfg G L S) : TM2.Cfg D L V :=
  ⟨a.l,v a.var,r a.stk⟩

open Function
variable (r : Mem G → Mem D) (uv : ∀ a, u (v a) = a)
  (rs : ∀ s k, r s (i k) = (s k).map (e k))
  (ru : ∀ s k t, update (r s) (i k) (t.map (e k)) = r (update s k t))

include uv rs ru in
theorem embed_aux (q : TM2.Stmt G L S) (a : S) (s : Mem G) :
    TM2.stepAux (embed i e v u q) (v a) (r s) = liftCfg v r (TM2.stepAux q a s) := by
  have hh (s : Mem G) (k : K) :
      ((r s (i k)).head?.map (e k).symm) = (s k).head? := by
    rw [rs]; cases s k <;> simp
  induction q generalizing a s with
  | push k f q ih =>
    simp only [embed, TM2.stepAux, uv, rs, ← List.map_cons, ru, ih]
  | pop k f q ih =>
    have ht : (r s (i k)).tail = (s k).tail.map (e k) := by rw [rs]; cases s k <;> rfl
    simp only [embed, TM2.stepAux, uv, hh, ht, ru, ih]
  | branch f q p ih ig => cases h : f a <;> simp [embed,uv,h,ih,ig]
  | _ => simp_all [embed,liftCfg]

include uv rs ru in
theorem embed_path {M : L → TM2.Stmt G L S} {a b : TM2.Cfg G L S} {n : ℕ}
    (h : Path M a b n) :
    Path (fun l => embed i e v u (M l)) (liftCfg v r a) (liftCfg v r b) n := by
  induction h with
  | refl => constructor
  | step _ ih =>
    apply Path.step
    rw [embed_aux i e v u r uv rs ru]
    exact ih

end Embed

section Size
variable {K S L : Type} {G : K → Type} [DecidableEq K]

def cost : TM2.Stmt G L S → ℕ
  | .push _ _ q => cost q + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => cost q
  | .branch _ q r => cost q + cost r
  | .goto _ | .halt => 0

theorem growth (q : TM2.Stmt G L S) (v : S) (s : Mem G) (k : K) :
    ((TM2.stepAux q v s).stk k).length ≤ (s k).length + cost q := by
  induction q generalizing v s with
  | push j f q ih =>
    simp only [TM2.stepAux, cost]
    apply (ih _ _).trans
    by_cases h : k = j
    · subst j; simp [Nat.add_assoc,Nat.add_comm]
    · simp [Function.update_of_ne h]
  | pop j f q ih =>
    simp only [TM2.stepAux,cost]
    apply (ih _ _).trans
    by_cases h : k = j
    · subst j; simp
    · simp [Function.update_of_ne h]
  | branch f q r h g =>
    cases a : f v <;> simp only [TM2.stepAux,cost,a,cond_true,cond_false] <;>
      have := h v s <;> have := g v s <;> omega
  | _ => simp_all [cost]

def bound (M : FinTM2) : ℕ :=
  letI := M.ΛFin
  ∑ l, cost (M.m l)

theorem pathGrowth (M : FinTM2) {a b : M.Cfg} {n : ℕ} (k : M.K) (h : Path M.m a b n) :
    (b.stk k).length ≤ (a.stk k).length + n * bound M := by
  induction h with
  | refl => omega
  | @step l v s c n _ ih =>
    have le : cost (M.m l) ≤ bound M := by
      let := M.ΛFin
      exact Finset.single_le_sum (f := fun i => cost (M.m i)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)
    have := growth (M.m l) v s k
    simp only [Nat.succ_mul]
    omega

end Size

abbrev Machine := TM2ComputableAux Sym Sym
open Function

def solo {K : Type} [DecidableEq K] {G : K → Type} (i : K) (w : List (G i)) : Mem G :=
  update (fun _ => []) i w

theorem init_eq (M : FinTM2) (w : List (M.Γ M.k₀)) :
    initList M w = ⟨some M.main,M.initialState,solo (G := M.Γ) M.k₀ w⟩ := by
  unfold initList
  congr 1
  funext i
  by_cases h : i = M.k₀
  · subst i; simp [solo]
  · simp [h,solo]

theorem halt_eq (M : FinTM2) (w : List (M.Γ M.k₁)) :
    haltList M w = ⟨none,M.initialState,solo (G := M.Γ) M.k₁ w⟩ := by
  unfold haltList
  congr 1
  funext i
  by_cases h : i = M.k₁
  · subst i; simp [solo]
  · simp [h,solo]

def work (A : Machine) (x y : W) (t : ℕ) : Prop :=
  Path A.tm.m
    ⟨some A.tm.main,A.tm.initialState,solo (G := A.tm.Γ) A.tm.k₀ (x.map A.inputAlphabet.symm)⟩
    ⟨none,A.tm.initialState,solo (G := A.tm.Γ) A.tm.k₁ (y.map A.outputAlphabet.symm)⟩ t

variable {α β : Type}

/-- One polynomial-time machine takes `x i` to `y i` for every `i`. The index
itself is not supplied to the machine; it specifies the valid input-output pairs. -/
def Fast (x y : α → W) : Prop :=
  ∃ (A : Machine) (p : Pn), ∀ i, work A (x i) (y i) (p.eval (x i).length)

theorem fast_iff (x : α → W) (y : β → W) (f : α → β) :
    Fast x (fun i => y (f i)) ↔ Nonempty (TM2ComputableInPolyTime x y f) := by
  constructor
  · rintro ⟨A,p,h⟩
    refine ⟨⟨A,p,fun i => Classical.choice ?_⟩⟩
    unfold TM2OutputsInTime
    rw [Option.map_some,init_eq,halt_eq]
    exact Path.toEval (h i)
  · rintro ⟨A⟩
    refine ⟨A.toTM2ComputableAux,A.time,fun i => ?_⟩
    have h := A.outputsFun i
    unfold TM2OutputsInTime at h
    rw [Option.map_some,init_eq,halt_eq] at h
    exact Path.ofEval h

theorem size {A : Machine} {x y : W} {t : ℕ} (h : work A x y t) :
    y.length ≤ x.length + t * bound A.tm := by
  have g := pathGrowth A.tm A.tm.k₁ h
  by_cases e : A.tm.k₁ = A.tm.k₀
  · have le : (solo (G := A.tm.Γ) A.tm.k₀ (x.map A.inputAlphabet.symm) A.tm.k₁).length =
        x.length := by rw [e]; simp [solo]
    simp only [le] at g
    simpa [solo] using g
  · simp [solo,e] at g; omega

/- Two submachines with disjoint stacks and three additional word stacks.
   A call replaces X by its result, using Y for transfers and preserving Z.
   This makes both sequential composition and paired output possible. -/
section Deck
variable (A B : Machine)
abbrev Keys := Option (Option (Option (A.tm.K ⊕ B.tm.K)))
abbrev Lab : Keys A B → Type
  | none | some none | some (some none) => Sym
  | some (some (some (.inl i))) => A.tm.Γ i
  | some (some (some (.inr i))) => B.tm.Γ i

abbrev State := Option Sym × A.tm.σ × B.tm.σ
abbrev Deck := Block (Lab A B) (State A B)
abbrev ini : State A B := (none,A.tm.initialState,B.tm.initialState)
abbrev save : State A B → Option Sym → State A B := fun s o => (o,s.2)
abbrev read : State A B → Option Sym := Prod.fst
def piles (x y z : W) (a : Mem A.tm.Γ) (b : Mem B.tm.Γ) : Mem (Lab A B)
  | none => x
  | some none => y
  | some (some none) => z
  | some (some (some (.inl i))) => a i
  | some (some (some (.inr i))) => b i

abbrev reg (x y z : W) := piles A B x y z (fun _ => []) (fun _ => [])
abbrev xx : Keys A B := none
abbrev yy : Keys A B := some none
abbrev zz : Keys A B := some (some none)

variable {A B}
variable {x y z t : W}

@[simp] theorem ux (a : Mem A.tm.Γ) (b : Mem B.tm.Γ) :
    update (piles A B x y z a b) (xx A B) t = piles A B t y z a b := by
  funext k; rcases k with _|(_|(_|(_|_))) <;> rfl

@[simp] theorem uy (a : Mem A.tm.Γ) (b : Mem B.tm.Γ) :
    update (piles A B x y z a b) (yy A B) t = piles A B x t z a b := by
  funext k; rcases k with _|(_|(_|(_|_))) <;> rfl

@[simp] theorem uz (a : Mem A.tm.Γ) (b : Mem B.tm.Γ) :
    update (piles A B x y z a b) (zz A B) t = piles A B x y t a b := by
  funext k; rcases k with _|(_|(_|(_|_))) <;> rfl

abbrev acts (D : Deck A B) (x y z a b c : W) :=
  Runs D (ini A B) (reg A B x y z) (reg A B a b c)

variable (A B)
def xy : Deck A B := move (xx A B) (yy A B) (Equiv.refl Sym) (Equiv.refl Sym)
  (save A B) (read A B) (ini A B)
def yx : Deck A B := move (yy A B) (xx A B) (Equiv.refl Sym) (Equiv.refl Sym)
  (save A B) (read A B) (ini A B)
def zx : Deck A B := move (zz A B) (xx A B) (Equiv.refl Sym) (Equiv.refl Sym)
  (save A B) (read A B) (ini A B)

theorem runXY (x y z : W) : acts (xy A B) x y z [] (x.reverse ++ y) z (2*x.length+2) := by
  refine moved _ _ _ _ _ _ (fun _ => rfl) (by simp [xx,yy]) (fun a b => reg A B a b z) ?_ ?_ x y
  · intro a b; change a = a.map id; simp
  · intro a b c; simp [reg]; rfl

theorem runYX (x y z : W) : acts (yx A B) x y z (y.reverse ++ x) [] z (2*y.length+2) := by
  refine moved _ _ _ _ _ _ (fun _ => rfl) (by simp [xx,yy]) (fun a b => reg A B b a z) ?_ ?_ y x
  · intro a b; change a = a.map id; simp
  · intro a b c; simp [reg]; rfl

theorem runZX (x y z : W) : acts (zx A B) x y z (z.reverse ++ x) y [] (2*z.length+2) := by
  refine moved _ _ _ _ _ _ (fun _ => rfl) (by simp [xx,zz]) (fun a b => reg A B b y a) ?_ ?_ z x
  · intro a b; change a = a.map id; simp
  · intro a b c; simp [reg]; rfl

abbrev Mount (M : Machine) (i : M.tm.K → Keys A B) :=
  ∀ k, M.tm.Γ k ≃ Lab A B (i k)

variable (M : Machine) (i : M.tm.K → Keys A B) (e : Mount A B M i)
  (v : M.tm.σ → State A B) (u : State A B → M.tm.σ)

def inner : Deck A B where
  L := M.tm.Λ
  fin := M.tm.ΛFin
  start := M.tm.main
  code l := embed i e v u (M.tm.m l)

def call : Deck A B :=
  seq (xy A B) (seq
    (move (yy A B) (i M.tm.k₀) (Equiv.refl Sym) ((e _).symm.trans M.inputAlphabet)
      (save A B) (read A B) (ini A B))
    (seq (inner A B M i e v u)
      (seq (move (i M.tm.k₁) (yy A B) ((e _).symm.trans M.outputAlphabet) (Equiv.refl Sym)
        (save A B) (read A B) (ini A B)) (yx A B))))

theorem runCall (ne : ∀ k, i k ≠ yy A B) (uv : ∀ a, u (v a) = a)
    (vi : v M.tm.initialState = ini A B) (r : W → Mem M.tm.Γ → Mem (Lab A B))
    (rr : ∀ a, r a (fun _ => []) = reg A B [] a z)
    (ry : ∀ a s, r a s (yy A B) = a)
    (ry' : ∀ a s b, update (r a s) (yy A B) b = r b s)
    (rs : ∀ a s k, r a s (i k) = (s k).map (e k))
    (ru : ∀ a s k t, update (r a s) (i k) (t.map (e k)) = r a (update s k t))
    {n : ℕ} (h : work M x y n) :
    acts (call A B M i e v u) x [] z y [] z (4*x.length+n+4*y.length+8) := by
  let inp (w : W) := solo (G := M.tm.Γ) M.tm.k₀ (w.map M.inputAlphabet.symm)
  let out (w : W) := solo (G := M.tm.Γ) M.tm.k₁ (w.map M.outputAlphabet.symm)
  have p := runXY A B x [] z
  have q := moved (yy A B) (i M.tm.k₀) (Equiv.refl Sym)
    ((e _).symm.trans M.inputAlphabet) (save A B) (read A B)
    (d := ini A B) (fun _ => rfl) (ne _).symm (fun a b => r a (inp b))
    (by intro a b; simpa using ry a (inp b))
    (by
      intro a b c
      simp only [show (Equiv.refl Sym).symm = Equiv.refl Sym from rfl, Equiv.coe_refl,
        List.map_id, ry', rs, inp, solo, update_self, Equiv.symm_trans_apply, Equiv.symm_symm]
      rw [← List.map_cons,ru,update_idem]; rfl) x.reverse []
  have mid := embed_path i e v u (r []) uv (rs []) (ru []) h
  change Path _ ⟨some M.tm.main,v M.tm.initialState,r [] (inp x)⟩
    ⟨none,v M.tm.initialState,r [] (out y)⟩ _ at mid
  rw [vi] at mid
  have s := moved (i M.tm.k₁) (yy A B) ((e _).symm.trans M.outputAlphabet)
    (Equiv.refl Sym) (save A B) (read A B) (d := ini A B)
    (fun _ => rfl) (ne _) (fun a b => r b (out a))
    (by intro a b; simp [rs,out,solo,List.map_map,comp_def])
    (by
      intro a b c
      simp only [ry, out, solo]
      rw [show a.map ((e M.tm.k₁).symm.trans M.outputAlphabet).symm =
          (a.map M.outputAlphabet.symm).map (e M.tm.k₁) by simp [List.map_map,comp_def],
        ru, update_idem, ry']; rfl) y []
  have f := runYX A B [] y.reverse z
  have em (k : M.tm.K) : solo (G := M.tm.Γ) k [] = fun _ => [] := by
    funext j; by_cases hj : j = k <;> simp [solo,hj]
  simp only [List.append_nil,List.length_reverse,List.reverse_reverse] at p q s f
  simp only [inp,List.map_nil,em,rr] at q
  simp only [out,List.map_nil,em,rr] at s
  rw [show 4*x.length+n+4*y.length+8 =
    (2*x.length+2)+((2*x.length+2)+(n+((2*y.length+2)+(2*y.length+2)))) by omega]
  exact p.seq (q.seq (Runs.seq (A := inner A B M i e v u) mid (s.seq f)))

def left : Deck A B :=
  call A B A (fun k => some (some (some (.inl k)))) (fun _ => Equiv.refl _)
    (fun a => (none,a,B.tm.initialState)) (fun s => s.2.1)

def right : Deck A B :=
  call A B B (fun k => some (some (some (.inr k)))) (fun _ => Equiv.refl _)
    (fun b => (none,A.tm.initialState,b)) (fun s => s.2.2)

theorem runL {n : ℕ} (h : work A x y n) (z : W) :
    acts (left A B) x [] z y [] z (4*x.length+n+4*y.length+8) := by
  refine runCall A B A _ _ _ _ (by simp [yy]) (fun _ => rfl) rfl
    (fun a s => piles A B [] a z s (fun _ => [])) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => uy _ _) ?_ ?_ h
  · intro a s k; change s k = (s k).map id; simp
  · intro a s k t
    simp only [Equiv.coe_refl,List.map_id]
    funext j; rcases j with _|(_|(_|(j|j)))
    · rfl
    · rfl
    · rfl
    · by_cases hj : j = k
      · subst j; simp [piles]
      · rw [update_of_ne (by simp [hj])]; exact (update_of_ne hj _ _).symm
    · rfl

theorem runR {n : ℕ} (h : work B x y n) (z : W) :
    acts (right A B) x [] z y [] z (4*x.length+n+4*y.length+8) := by
  refine runCall A B B _ _ _ _ (by simp [yy]) (fun _ => rfl) rfl
    (fun a s => piles A B [] a z (fun _ => []) s) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => uy _ _) ?_ ?_ h
  · intro a s k; change s k = (s k).map id; simp
  · intro a s k t
    simp only [Equiv.coe_refl,List.map_id]
    funext j; rcases j with _|(_|(_|(j|j)))
    · rfl
    · rfl
    · rfl
    · rfl
    · by_cases hj : j = k
      · subst j; simp [piles]
      · rw [update_of_ne (by simp [hj])]; exact (update_of_ne hj _ _).symm

def close (D : Deck A B) : Machine :=
  letI := A.tm.kFin
  letI := B.tm.kFin
  letI := A.tm.σFin
  letI := B.tm.σFin
  { tm := { K := Keys A B
            k₀ := xx A B
            k₁ := xx A B
            Γ := Lab A B
            Γk₀Fin := inferInstanceAs (Fintype Sym)
            Λ := D.L
            main := D.start
            σ := State A B
            initialState := ini A B
            m := D.code }
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _ }

theorem runDeck (D : Deck A B) {n : ℕ} (h : acts D x [] [] y [] [] n) :
    work (close A B D) x y n := by
  have he (a : W) : solo (G := Lab A B) (xx A B) (a.map id) = reg A B a [] [] := by
    rw [List.map_id]
    funext j; rcases j with _|(_|(_|(_|_))) <;> rfl
  change Runs D (ini A B) (solo (G := Lab A B) (xx A B) (x.map id))
    (solo (G := Lab A B) (xx A B) (y.map id)) n
  rwa [he,he]

def yz : Deck A B := move (yy A B) (zz A B) (Equiv.refl Sym) (Equiv.refl Sym)
  (save A B) (read A B) (ini A B)

theorem runYZ (x y z : W) : acts (yz A B) x y z x [] (y.reverse ++ z) (2*y.length+2) := by
  refine moved _ _ _ _ _ _ (fun _ => rfl) (by simp [yy,zz]) (fun a b => reg A B x a b) ?_ ?_ y z
  · intro a b; change a = a.map id; simp
  · intro a b c; simp [reg]; rfl

def testX (p : Option Sym → Bool) := dispatch (G := Lab A B) (xx A B) (save A B)
  (fun s => p s.1) (ini A B)

def clearX : Deck A B :=
  testX A B Option.isSome true (atom (.pop (xx A B) (fun s _ => s) .halt)) noop

theorem cleared (x y z : W) : acts (clearX A B) x y z [] y z (2*x.length+2) := by
  induction x with
  | nil => exact Runs.no _ _ _ rfl (skip _)
  | cons c x ih =>
    rw [List.length_cons,show 2*(x.length+1)+2 = 1+(2*x.length+2)+1 by omega]
    refine Runs.more _ _ _ rfl (atomic ?_) ih
    change TM2.Cfg.mk none _ (update (reg A B (c::x) y z) (xx A B) x) = _
    rw [ux]

def dup : Deck A B :=
  testX A B Option.isSome true
    (atom (.pop (xx A B) (save A B) (.push (yy A B) (fun s => s.1.getD 0)
      (.push (zz A B) (fun s => s.1.getD 0) (.load (fun _ => ini A B) .halt))))) noop

theorem copied (x y z : W) :
    acts (dup A B) x y z [] (x.reverse ++ y) (x.reverse ++ z) (2*x.length+2) := by
  induction x generalizing y z with
  | nil => exact Runs.no _ _ _ rfl (skip _)
  | cons c x ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    rw [show 2*(x.length+1)+2 = 1+(2*x.length+2)+1 by omega]
    refine Runs.more _ _ _ rfl (atomic ?_) (ih (c::y) (c::z))
    change TM2.Cfg.mk none (ini A B)
      (update (update (update (reg A B (c::x) y z) (xx A B) x)
        (yy A B) (c::y)) (zz A B) (c::z)) = _
    rw [ux,uy,uz]

def gather : Deck A B :=
  seq (seq (seq (seq (seq (seq (seq (dup A B) (yx A B)) (left A B)) (xy A B))
    (zx A B)) (yz A B)) (right A B)) (zx A B)

theorem gathered {n m : ℕ} (h : work A x y n) (g : work B x z m) :
    acts (gather A B) x [] [] (y.reverse ++ z) [] []
      (14*x.length+10*y.length+4*z.length+n+m+28) := by
  have p := copied A B x [] []
  have q := runYX A B [] x.reverse x.reverse
  have r := runXY A B y [] x.reverse
  have s := runZX A B [] y.reverse x.reverse
  have t := runYZ A B x y.reverse []
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at p q r s t
  have d := (((((p.seq q).seq (runL A B h _)).seq r).seq s).seq t).seq (runR A B g _)
  exact Path.weaken (d.seq (runZX A B z [] y)) (by omega)

end Deck

noncomputable def time (A : Machine) (p : Pn) : Pn := X + p * C (bound A.tm)
theorem time_le {A : Machine} {p : Pn} {x y : W} (h : work A x y (p.eval x.length)) :
    y.length ≤ (time A p).eval x.length := by simpa [time] using size h

variable {x y z : α → W}

theorem Fast.change (h : Fast x y) (e : ∀ i, y i = z i) : Fast x z := funext e ▸ h

theorem Fast.reindex (h : Fast x y) (f : β → α) :
    Fast (fun i => x (f i)) (fun i => y (f i)) := by
  obtain ⟨M,p,h⟩ := h; exact ⟨M,p,fun i => h (f i)⟩

theorem Fast.length (h : Fast x y) : ∃ p : Pn, ∀ i, (y i).length ≤ p.eval (x i).length := by
  obtain ⟨M,p,h⟩ := h; exact ⟨time M p,fun i => time_le (h i)⟩

theorem Fast.trans (h : Fast x y) (g : Fast y z) : Fast x z := by
  obtain ⟨A,p,h⟩ := h
  obtain ⟨B,q,g⟩ := g
  refine ⟨close A B (seq (left A B) (right A B)),
    4*X + p + 8*time A p + q.comp (time A p) + 4*(time B q).comp (time A p) + 16,fun i =>
    runDeck A B _ (Path.weaken ((runL A B (h i) []).seq (runR A B (g i) [])) ?_)⟩
  have a := time_le (h i)
  have b := (time_le (g i)).trans (monoEval (time B q) a)
  have c := monoEval q a
  simp only [eval_add,eval_mul,eval_ofNat,eval_X,eval_comp]
  omega

noncomputable def blank : Machine := (idComputableInPolyTime (id : W → W)).toTM2ComputableAux

theorem fastId (x : α → W) : Fast x x :=
  (fast_iff x x id).mpr ⟨idComputableInPolyTime x⟩

theorem reversed (x : α → W) : Fast x (fun i => (x i).reverse) := by
  let A := blank
  refine ⟨close A A (seq (seq (xy A A) (yz A A)) (zx A A)), 6*X+6,fun i => ?_⟩
  have p := runXY A A (x i) [] []
  have q := runYZ A A [] (x i).reverse []
  have r := runZX A A [] [] (x i)
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at p q r
  exact runDeck A A _ (Path.weaken ((p.seq q).seq r) (by simp; omega))

theorem Fast.cat (h : Fast x y) (g : Fast x z) : Fast x (fun i => y i ++ z i) := by
  obtain ⟨A,p,h⟩ := h.trans (reversed y)
  obtain ⟨B,q,g⟩ := g
  refine ⟨close A B (gather A B),14*X+10*time A p+4*time B q+p+q+28,fun i => ?_⟩
  have k := gathered A B (h i) (g i)
  have a := time_le (h i)
  have b := time_le (g i)
  simp only [List.reverse_reverse,List.length_reverse] at k a
  exact runDeck A B _ (Path.weaken k (by
    simp only [eval_add,eval_mul,eval_ofNat,eval_X]; omega))

theorem constF (x : α → W) (a : W) : Fast x (fun _ => a) := by
  let A := blank
  induction a with
  | nil =>
    exact ⟨close A A (clearX A A),2*X+2,fun i =>
      runDeck A A _ (Path.weaken (cleared A A (x i) [] []) (by simp))⟩
  | cons c a ih =>
    refine ih.trans ⟨close A A (atom (.push (xx A A) (fun _ => c) .halt)),1,fun i =>
      runDeck A A _ (Path.weaken (atomic ?_) (by simp))⟩
    change TM2.Cfg.mk none (ini A A) (update (reg A A a [] []) (xx A A) (c::a)) = _
    rw [ux]

theorem Fast.tail (h : Fast x y) : Fast x (fun i => (y i).tail) := by
  let A := blank
  refine h.trans ⟨close A A (atom (.pop (xx A A) (fun s _ => s) .halt)),1,fun i =>
    runDeck A A _ (Path.weaken (atomic ?_) (by simp))⟩
  change TM2.Cfg.mk none (ini A A) (update (reg A A (y i) [] []) (xx A A) (y i).tail) = _
  rw [ux]

theorem Fast.cons (c : Sym) (h : Fast x y) : Fast x (fun i => c :: y i) :=
  (constF x [c]).cat h

theorem headCase (p : Option Sym → Bool)
    (h : Fast (fun i : {i // p (x i).head? = true} => x i) (fun i => y i))
    (g : Fast (fun i : {i // ¬p (x i).head? = true} => x i) (fun i => y i)) :
    Fast x y := by
  obtain ⟨A,a,h⟩ := h
  obtain ⟨B,b,g⟩ := g
  refine ⟨close A B (testX A B p false (left A B) (right A B)),
    4*X+a+b+4*time A a+4*time B b+9,fun i => ?_⟩
  by_cases e : p (x i).head? = true
  · have hi := h ⟨i,e⟩
    have : (y i).length ≤ (time A a).eval (x i).length := time_le hi
    refine runDeck A B _ (Path.weaken (Runs.yes _ _ _ e (runL A B hi [])) ?_)
    simp only [eval_add,eval_mul,eval_ofNat,eval_X]; omega
  · have hi := g ⟨i,e⟩
    have : (y i).length ≤ (time B b).eval (x i).length := time_le hi
    refine runDeck A B _ (Path.weaken (Runs.no _ _ _ (Bool.eq_false_iff.mpr e) (runR A B hi [])) ?_)
    simp only [eval_add,eval_mul,eval_ofNat,eval_X]; omega

/-- Use the recovery encoding's own framing as a pairing operation on words. -/
def pair (a b : W) : W := frame a ++ b
@[simp] theorem pair_nil (b : W) : pair [] b = 0::b := rfl
@[simp] theorem pair_cons (c : Sym) (a b : W) : pair (c::a) b = 3::c::pair a b := rfl
@[simp] theorem pair_len (a b : W) : (pair a b).length = 2*a.length+1+b.length := by
  induction a <;> simp_all <;> omega

section Coding
variable (A : Machine)
def wrap : Deck A A :=
  testX A A Option.isSome true
    (atom (.pop (xx A A) (save A A) (.push (yy A A) (fun _ => 3)
      (.push (yy A A) (fun s => s.1.getD 0) (.load (fun _ => ini A A) .halt)))))
    (atom (.push (xx A A) (fun _ => 0) .halt))

theorem wrapRun (a b : W) : acts (wrap A) a b [] [0]
    ((a.flatMap (fun c => [3,c])).reverse ++ b) [] (2*a.length+2) := by
  induction a generalizing b with
  | nil =>
    refine Runs.no _ _ _ rfl (atomic ?_)
    change TM2.Cfg.mk none (ini A A) (update (reg A A [] b []) (xx A A) [0]) = _
    rw [ux]; rfl
  | cons c a ih =>
    simp only [List.flatMap_cons,List.reverse_append,List.append_assoc,List.length_cons]
    rw [show 2*(a.length+1)+2 = 1+(2*a.length+2)+1 by omega]
    refine Runs.more _ _ _ rfl (atomic ?_) (ih (c::3::b))
    change TM2.Cfg.mk none (ini A A)
      (update (update (update (reg A A (c::a) b []) (xx A A) a)
        (yy A A) (3::b)) (yy A A) (c::3::b)) = _
    rw [ux,uy,uy]

def unpack : Deck A A :=
  testX A A (fun s => s == some 3) true
    (atom (.pop (xx A A) (fun s _ => s) (.pop (xx A A) (save A A)
      (.push (yy A A) (fun s => s.1.getD 0) (.load (fun _ => ini A A) .halt)))))
    (atom (.pop (xx A A) (fun s _ => s) .halt))

theorem unpackRun (a b u : W) :
    acts (unpack A) (pair a b) u [] b (a.reverse ++ u) [] (2*a.length+2) := by
  induction a generalizing u with
  | nil =>
    refine Runs.no _ _ _ rfl (atomic ?_)
    change TM2.Cfg.mk none (ini A A) (update (reg A A (0::b) u []) (xx A A) b) = _
    rw [ux]; rfl
  | cons c a ih =>
    simp only [pair_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    rw [show 2*(a.length+1)+2 = 1+(2*a.length+2)+1 by omega]
    refine Runs.more _ _ _ rfl (atomic ?_) (ih (c::u))
    change TM2.Cfg.mk none (ini A A)
      (update (update (update (reg A A (3::c::pair a b) u []) (xx A A) (c::pair a b))
        (xx A A) (pair a b)) (yy A A) (c::u)) = _
    rw [ux,ux,uy]

def clearY : Deck A A :=
  dispatch (yy A A) (save A A) (fun s => s.1.isSome) (ini A A) true
    (atom (.pop (yy A A) (fun s _ => s) .halt)) noop

theorem clearYRun (a b : W) : acts (clearY A) a b [] a [] [] (2*b.length+2) := by
  induction b with
  | nil => exact Runs.no _ _ _ rfl (skip _)
  | cons c b ih =>
    rw [List.length_cons,show 2*(b.length+1)+2 = 1+(2*b.length+2)+1 by omega]
    refine Runs.more _ _ _ rfl (atomic ?_) ih
    change TM2.Cfg.mk none (ini A A) (update (reg A A a (c::b) []) (yy A A) b) = _
    rw [uy]

end Coding

theorem Fast.frame (h : Fast x y) : Fast x (fun i => frame (y i)) := by
  let A := blank
  refine h.trans ⟨close A A (seq (wrap A) (yx A A)),6*X+4,fun i => ?_⟩
  have k := wrapRun A (y i) []
  have g := runYX A A [0] ((y i).flatMap fun c => [3,c]).reverse []
  have le (w : W) : (w.flatMap fun c => [3,c]).length = 2*w.length := by
    induction w <;> simp_all; omega
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,le] at k g
  exact runDeck A A _ (Path.weaken (k.seq g) (by simp; omega))

theorem Fast.join (h : Fast x y) (g : Fast x z) : Fast x (fun i => pair (y i) (z i)) :=
  h.frame.cat g

theorem fstF (y z : α → W) : Fast (fun i => pair (y i) (z i)) y := by
  let A := blank
  refine ⟨close A A (seq (seq (unpack A) (clearX A A)) (yx A A)),2*X+6,fun i => ?_⟩
  have p := unpackRun A (y i) (z i) []
  have q := runYX A A [] (y i).reverse []
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at p q
  exact runDeck A A _ (Path.weaken ((p.seq (cleared A A _ _ _)).seq q)
    (by simp only [pair_len,eval_mul,eval_X,eval_ofNat,eval_add]; omega))

theorem sndF (y z : α → W) : Fast (fun i => pair (y i) (z i)) z := by
  let A := blank
  refine ⟨close A A (seq (unpack A) (clearY A)),2*X+4,fun i => ?_⟩
  have p := unpackRun A (y i) (z i) []
  rw [List.append_nil] at p
  exact runDeck A A _ (Path.weaken (p.seq (clearYRun A _ _))
    (by simp only [List.length_reverse,pair_len,eval_mul,eval_X,eval_ofNat,eval_add]; omega))

theorem Fast.fst (h : Fast x (fun i => pair (y i) (z i))) : Fast x y :=
  h.trans (fstF y z)
theorem Fast.snd (h : Fast x (fun i => pair (y i) (z i))) : Fast x z :=
  h.trans (sndF y z)

def Knows (x : α → W) (P : α → Prop) : Prop :=
  ∃ (w : α → W) (f : Option Sym → Bool), Fast x w ∧ ∀ i, f (w i).head? = true ↔ P i

theorem Fast.test (h : Fast x y) (f : Option Sym → Bool) {P : α → Prop}
    (e : ∀ i, f (y i).head? = true ↔ P i) : Knows x P := ⟨y,f,h,e⟩

theorem Knows.branch {P : α → Prop} (d : Knows x P)
    (h : Fast (fun i : {i // P i} => x i) (fun i => y i))
    (g : Fast (fun i : {i // ¬P i} => x i) (fun i => y i)) : Fast x y := by
  obtain ⟨w,f,k,e⟩ := d
  have r : Fast x (fun i => bit (decide (f (w i).head? = true)) :: x i) := by
    refine Fast.cat (y := fun i => [bit (decide (f (w i).head? = true))]) ?_ (fastId x)
    refine k.trans (headCase f ?_ ?_)
    · exact (constF _ [1]).change fun i => by simp [i.property,bit]
    · exact (constF _ [0]).change fun i => by simp [i.property,bit]
  refine r.trans (headCase (fun s => s == some 1) ?_ ?_)
  · refine Fast.trans (y := fun i => x i.val) (fastId _).tail ?_
    refine h.reindex (fun i : {i // (bit (decide (f (w i).head? = true)) == 1) = true} =>
      ⟨i.val, (e _).mp ?_⟩)
    by_contra hn
    have := i.property
    simp [bit,hn] at this
  · refine Fast.trans (y := fun i => x i.val) (fastId _).tail ?_
    refine g.reindex (fun i : {i // ¬(bit (decide (f (w i).head? = true)) == 1) = true} =>
      ⟨i.val, fun hp => ?_⟩)
    apply i.property
    simp [bit,(e _).mpr hp]

theorem Knows.ite {P : α → Prop} [DecidablePred P] (d : Knows x P)
    (h : Fast x y) (g : Fast x z) : Fast x (fun i => if P i then y i else z i) := by
  apply d.branch
  · exact (h.reindex Subtype.val).change fun i => (if_pos i.property).symm
  · exact (g.reindex Subtype.val).change fun i => (if_neg i.property).symm

theorem Fast.empty (h : Fast x y) : Knows x (fun i => y i = []) :=
  h.test Option.isNone fun i => by cases y i <;> simp

theorem Fast.starts (h : Fast x y) (c : Sym) : Knows x (fun i => (y i).head? = some c) :=
  h.test (fun o => o == some c) fun i => by simp

section Loop
variable (A : Machine)

def popX : Deck A A := atom (.pop (xx A A) (fun s _ => s) .halt)
def cycleX : Deck A A :=
  testX A A (fun o => o == some 0) true (seq (popX A) (left A A)) (popX A)
theorem popXRun (b : Sym) (x : W) : acts (popX A) (b::x) [] [] x [] [] 1 := by
  refine atomic ?_
  change TM2.Cfg.mk none (ini A A) (update (reg A A (b::x) [] []) (xx A A) x) = _
  rw [ux]

/-- A step returns either `1 :: answer` or `0 :: newState`. The decreasing
rank bounds the number of steps, and the nonincreasing fuel bounds every
state's encoded length. Neither bound needs to be computed by the machine. -/
theorem loopF {σ : Type} (init : α → σ) (data value next : σ → W) (rank fuel : σ → ℕ)
    (p : Pn)
    (start : Fast x (fun i => data (init i)))
    (step : Fast data next)
    (law : ∀ s, next s = 1::value s ∨ ∃ t,
      next s = 0::data t ∧ value s = value t ∧ rank t < rank s ∧ fuel t ≤ fuel s)
    (bound : ∀ s, (data s).length ≤ fuel s)
    (lim : ∀ i, rank (init i) + fuel (init i) ≤ p.eval (x i).length) :
    Fast x (fun i => value (init i)) := by
  obtain ⟨A,q,h⟩ := step
  let k : Pn := 4*X + q + 4*time A q + 10
  have main (N : ℕ) (m : ℕ) (s : σ) (hf : fuel s ≤ N) (hr : rank s ≤ m) :
      acts (cycleX A) (0::data s) [] [] (value s) [] [] ((m+1)*k.eval N+2) := by
    induction m using Nat.strong_induction_on generalizing s with
    | h m ih =>
      have e := (popXRun A 0 (data s)).seq (runL A A (h s) [])
      have hk : 1+(4*(data s).length+q.eval (data s).length+4*(next s).length+8)+1 ≤ k.eval N := by
        have hh := (bound s).trans hf
        have := monoEval q hh
        have := (time_le (h s)).trans (monoEval (time A q) hh)
        simp only [k,eval_add,eval_mul,eval_X,eval_ofNat]; omega
      rw [Nat.succ_mul]
      rcases law s with a|⟨t,a,b,c,d⟩
      · rw [a] at e hk
        exact Path.weaken (Runs.more _ _ _ rfl e (Runs.no _ _ _ rfl (popXRun A 1 _))) (by omega)
      · have g := ih (m-1) (by omega) t (d.trans hf) (by omega)
        rw [show m-1+1 = m by omega] at g
        rw [a] at e hk
        rw [b]
        exact Path.weaken (Runs.more _ _ _ rfl e g) (by omega)
  obtain ⟨B,b,g⟩ := start.cons 0
  let D := close A A (cycleX A)
  let t : Pn := (p+1)*k.comp p+2
  refine ⟨close B D (seq (left B D) (right B D)),
    4*X+b+12*time B b+t+4*(t*C (SLComposition.bound D.tm))+16,fun i => ?_⟩
  have le := lim i
  have hD : work D (0::data (init i)) (value (init i)) (t.eval (x i).length) := by
    simp only [t,eval_add,eval_mul,eval_comp,eval_one,eval_ofNat]
    exact runDeck A A _ (main (p.eval (x i).length) (p.eval (x i).length) _ (by omega) (by omega))
  have hB : (0::data (init i)).length ≤ (time B b).eval (x i).length := time_le (g i)
  have hs := size hD
  refine runDeck B D _ (Path.weaken ((runL B D (g i) []).seq (runR B D hD [])) ?_)
  simp only [eval_add,eval_mul,eval_C,eval_ofNat,eval_X]
  omega

end Loop

theorem Knows.congr {P Q : α → Prop} (h : Knows x P) (e : ∀ i, P i ↔ Q i) : Knows x Q :=
  (funext (fun i => propext (e i))) ▸ h

theorem Knows.not {P : α → Prop} (h : Knows x P) : Knows x (fun i => ¬P i) := by
  obtain ⟨w,f,k,e⟩ := h
  exact k.test (fun o => !f o) fun i => by simp [← e i]

theorem Knows.and {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (h : Knows x P) (g : Knows x Q) : Knows x (fun i => P i ∧ Q i) := by
  have k := h.ite (g.ite (constF x [1]) (constF x [])) (constF x [])
  exact k.test Option.isSome fun i => by split_ifs <;> simp_all

theorem iterateF {σ : Type} (init : α → σ) (data value out : σ → W)
    (done : σ → Prop) [DecidablePred done] (go : σ → σ) (rank fuel : σ → ℕ) (p : Pn)
    (start : Fast x (fun i => data (init i)))
    (test : Knows data done) (endF : Fast data out) (step : Fast data (fun s => data (go s)))
    (finish : ∀ s, done s → out s = value s)
    (law : ∀ s, ¬done s → value s = value (go s) ∧ rank (go s) < rank s ∧ fuel (go s) ≤ fuel s)
    (bound : ∀ s, (data s).length ≤ fuel s)
    (lim : ∀ i, rank (init i) + fuel (init i) ≤ p.eval (x i).length) :
    Fast x (fun i => value (init i)) := by
  refine loopF init data value _ rank fuel p start (test.ite (endF.cons 1) (step.cons 0)) ?_ bound lim
  intro s
  split_ifs with hs
  · exact .inl (by rw [finish s hs])
  · exact .inr ⟨go s,rfl,law s hs⟩

/- The binary encoding is least-significant-bit first, with zero represented
   by the empty word. In particular, dropping a bit implements halving. -/
theorem natBitEnc (b : Bool) (n : ℕ) (h : Nat.bit b n ≠ 0) :
    encNat (Nat.bit b n) = bit b :: encNat n := by
  have he : (↑(Nat.bit b n) : Num) = cond b (Num.bit1 n) (Num.bit0 n) := by
    cases b
    · rw [Nat.bit_false_apply,two_mul,Nat.cast_add,Num.bit0_of_bit0]; rfl
    · rw [Nat.bit_true_apply,two_mul,Nat.cast_add,Nat.cast_add,Nat.cast_one,Num.bit1_of_bit1]; rfl
  unfold encNat Computability.encodeNat
  rw [he]
  cases e : (n : Num) with
  | zero =>
    have hn : n = 0 := by simpa using congrArg (fun a : Num => (a : ℕ)) e
    subst n; cases b <;> first | rfl | exact (h rfl).elim
  | pos m => cases b <;> rfl

@[simp] theorem encZero : encNat 0 = [] := rfl
@[simp] theorem encLen (n : ℕ) : (encNat n).length = n.size := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    have hn := Nat.bit_ne_zero_iff.mpr h
    rw [natBitEnc _ _ hn,List.length_cons,ih,Nat.size_bit hn]

theorem encStep (n : ℕ) (h : n ≠ 0) :
    encNat n = bit (decide (n%2 = 1)) :: encNat (n/2) := by
  have he : Nat.bit (decide (n%2 = 1)) (n/2) = n := by
    rw [Nat.bit_val]; by_cases e : n%2 = 1 <;> simp [e] <;> omega
  exact (congrArg encNat he.symm).trans (natBitEnc _ _ (he.symm ▸ h))

theorem halfSize {n : ℕ} (h : n ≠ 0) : (n/2).size+1 = n.size := by
  simpa using congrArg List.length (encStep n h).symm

abbrev NF (x : α → W) (n : α → ℕ) := Fast x (fun i => encNat (n i))

variable {m n : α → ℕ}
theorem isZero (h : NF x n) : Knows x (fun i => n i = 0) :=
  h.empty.congr fun i => by rw [← List.length_eq_zero_iff,encLen,Nat.size_eq_zero]

theorem halfF (h : NF x n) : NF x (fun i => n i / 2) :=
  h.tail.change fun i => by by_cases e : n i = 0; simp [e]; rw [encStep (n i) e]; rfl

theorem oddF (h : NF x n) : Knows x (fun i => n i % 2 = 1) :=
  (h.starts 1).congr fun i => by
    by_cases e : n i = 0
    · simp [e]
    rw [encStep _ e]
    by_cases a : n i % 2 = 1 <;> simp [bit,a]

theorem dblF (h : NF x n) (c : Bool) : NF x (fun i => Nat.bit c (n i)) := by
  refine ((isZero h).ite (constF x (encNat (Nat.bit c 0))) (h.cons (bit c))).change ?_
  intro i
  split_ifs with e
  · simp [e]
  · exact (natBitEnc _ _ (by simp [Nat.bit_eq_zero_iff,e])).symm

def digit (c : Sym) (n : ℕ) := Nat.bit (decide (c = 1)) n
def evalW (w : W) (n : ℕ) := w.foldl (fun m c => digit c m) n

theorem evalEnc (n : ℕ) : evalW (encNat n).reverse 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    rw [natBitEnc b n (Nat.bit_ne_zero_iff.mpr h),List.reverse_cons]
    unfold evalW at *
    rw [List.foldl_append,ih]
    cases b <;> rfl

abbrev Bin := W × ℕ × ℕ
def binKey (f : ℕ → ℕ → W) (s : Bin) := pair s.1 (f s.2.1 s.2.2)
def binGo (s : Bin) : Bin := (s.1.tail,s.2.1,digit (s.1.head?.getD 0) s.2.2)
def binFuel (s : Bin) := 8*(s.1.length+s.2.1.size+s.2.2.size+1)

/-- Read a word from most to least significant digit, maintaining `f a b`
where `b` is the value of the prefix already read. Used for normalizing
bit strings, schoolbook multiplication and long division. -/
theorem binaryF (f : ℕ → ℕ → W) (base : Fast encNat (fun a => f a 0))
    (updateF : Fast (fun i : Sym × ℕ × ℕ => i.1 :: f i.2.1 i.2.2)
      (fun i => f i.2.1 (digit i.1 i.2.2)))
    (sz : ∀ a b, (f a b).length ≤ 6*(a.size+b.size+1)) (h : NF x m) (w : Fast x y) :
    Fast x (fun i => f (m i) (evalW (y i) 0)) := by
  suffices Fast (fun i => pair (y i) (encNat (m i))) (fun i => f (m i) (evalW (y i) 0)) from
    (w.join h).trans this
  let k := binKey f
  have r : Fast k (fun s => s.1) := fstF _ _
  have g : Fast k (fun s => f s.2.1 s.2.2) := sndF _ _
  refine iterateF (fun i => (y i,m i,0)) k (fun s => f s.2.1 (evalW s.1 s.2.2))
    _ (fun s => s.1 = []) binGo (fun s => s.1.length) binFuel (9*X+9)
    ((fstF _ _).join ((sndF _ _).trans (base.reindex m))) r.empty g ?_ ?_ ?_ ?_ ?_
  · have hd : Fast k (fun s => [s.1.head?.getD 0]) := by
      have c := (r.starts 0).ite (constF k [0]) ((r.starts 1).ite (constF k [1])
        ((r.starts 2).ite (constF k [2]) ((r.starts 3).ite (constF k [3]) (constF k [0]))))
      exact c.change fun s => by cases s.1.head? with
        | none => rfl
        | some c => fin_cases c <;> rfl
    exact r.tail.join ((hd.cat g).trans
      (updateF.reindex (fun s : Bin => (s.1.head?.getD 0,s.2))))
  · intro s e; simp [evalW,e]
  · rintro ⟨_|⟨c,w⟩,a,b⟩ e
    · exact (e rfl).elim
    refine ⟨rfl,by simp [binGo],?_⟩
    have hsize : (digit c b).size ≤ b.size+1 := by
      by_cases e : digit c b = 0
      · simp [e]
      · exact (Nat.size_bit e).le
    simp only [binGo,binFuel,List.tail_cons,List.head?_cons,Option.getD_some,List.length_cons]
    omega
  · intro s; have := sz s.2.1 s.2.2; simp only [k,binKey,binFuel,pair_len]; omega
  · intro i; simp only [binFuel,pair_len,encLen,Nat.size_zero,eval_add,eval_mul,eval_X,eval_ofNat]; omega

theorem evalF (h : Fast x y) : NF x (fun i => evalW (y i) 0) := by
  refine binaryF (m := fun _ => 0) (fun _ n => encNat n) (constF _ []) ?_ ?_
    (constF x []) h
  · let w := fun i : Sym × ℕ × ℕ => i.1 :: encNat i.2.2
    have k : NF w (fun i => i.2.2) := (fastId w).tail
    exact (((fastId w).starts 1).ite (dblF k true) (dblF k false)).change fun i => by
      simp only [w,List.head?_cons,Option.some.injEq,digit]
      split_ifs <;> simp_all
  · intro a b; rw [encLen]; omega

theorem tableF {p : α → Bool} (hp : Knows x (fun i => p i = true))
    (f : α → Bool → W) (u : Fast x (fun i => f i true)) (v : Fast x (fun i => f i false)) :
    Fast x (fun i => f i (p i)) :=
  (hp.ite u v).change fun i => by cases e : p i <;> simp

theorem finite3 {p q c : α → Bool} (hp : Knows x (fun i => p i = true))
    (hq : Knows x (fun i => q i = true)) (hc : Knows x (fun i => c i = true))
    (f : Bool → Bool → Bool → W) : Fast x (fun i => f (p i) (q i) (c i)) := by
  refine tableF hp (fun i a => f a (q i) (c i)) ?_ ?_ <;>
    refine tableF hq (fun i b => f _ b (c i)) ?_ ?_ <;>
    exact tableF hc _ (constF _ _) (constF _ _)

/- Addition and truncated subtraction use a shared one-bit carry/borrow
   table. `balance` is the signed contribution of the unprocessed digits.
   A negative final balance discards the accumulator in the subtraction case. -/
def low (n : ℕ) := decide (n%2 = 1)
def carry (sub a b c : Bool) := (b && c) || ((if sub then !a else a) && (b || c))
def balance (sub : Bool) (m n : ℕ) (c : Bool) : ℤ :=
  if sub then (m : ℤ) - n - c.toNat else (m : ℤ) + n + c.toNat

theorem carryLaw (sub : Bool) (m n : ℕ) (c : Bool) :
    balance sub m n c = 2 * balance sub (m/2) (n/2) (carry sub (low m) (low n) c)
      + ((low m ^^ low n ^^ c).toNat : ℤ) := by
  have he (k : ℕ) : k = 2*(k/2)+(low k).toNat := by
    by_cases h : k%2 = 1 <;> simp [low,h] <;> omega
  have hm := he m
  have hn := he n
  generalize low m = a at hm ⊢
  generalize low n = b at hn ⊢
  cases sub <;> cases a <;> cases b <;> cases c <;>
    simp [balance,carry] at hm hn ⊢ <;> omega

def accum (w : W) (v : ℤ) := if v < 0 then 0 else evalW w v.toNat

theorem accumBit (w : W) (v : ℤ) (c : Bool) :
    accum w (2*v+c.toNat) = accum (bit c::w) v := by
  unfold accum
  cases c <;> simp [evalW,digit,bit,Nat.bit_val] <;>
    split_ifs <;> try omega
  all_goals congr 1; try omega

abbrev AddState := ℕ × ℕ × Bool × W
def addKey (s : AddState) :=
  pair (encNat s.1) (pair (encNat s.2.1) (bit s.2.2.1 :: s.2.2.2))
def addGo (sub : Bool) (s : AddState) : AddState :=
  let a := low s.1
  let b := low s.2.1
  (s.1/2,s.2.1/2,carry sub a b s.2.2.1,bit (a ^^ b ^^ s.2.2.1) :: s.2.2.2)
def addValue (sub : Bool) (s : AddState) :=
  encNat (accum s.2.2.2 (balance sub s.1 s.2.1 s.2.2.1))
def addRank (s : AddState) := s.1.size+s.2.1.size

theorem addLoop (sub : Bool) : Fast addKey (addValue sub) := by
  have a : NF addKey (fun s => s.1) := fstF _ _
  have b : NF addKey (fun s => s.2.1) := (sndF _ _).fst
  have c : Fast addKey (fun s => bit s.2.2.1 :: s.2.2.2) := (sndF _ _).snd
  have hc : Knows addKey (fun s => s.2.2.1 = true) :=
    (c.starts 1).congr fun s => by cases s.2.2.1 <;> simp [bit]
  have ha : Knows addKey (fun s => low s.1 = true) := (oddF a).congr fun i => by simp [low]
  have hb : Knows addKey (fun s => low s.2.1 = true) := (oddF b).congr fun i => by simp [low]
  have top : Fast addKey (fun s => if sub then [] else encNat (evalW (1::s.2.2.2) 0)) := by
    cases sub
    · exact evalF (c.tail.cons 1)
    · exact constF _ []
  have out := hc.ite top (evalF c.tail)
  refine iterateF id addKey (addValue sub) _ _ (addGo sub) addRank
    (fun s => (addKey s).length) (2*X) (fastId _) ((isZero a).and (isZero b))
    out ?_ ?_ ?_ (fun _ => le_rfl) ?_
  · exact (halfF a).join ((halfF b).join ((finite3 ha hb hc
      (fun d e f => [bit (carry sub d e f),bit (d ^^ e ^^ f)])).cat c.tail))
  · rintro ⟨m,n,d,w⟩ ⟨rfl,rfl⟩
    cases d <;> cases sub <;> rfl
  · rintro ⟨m,n,d,w⟩ h
    refine ⟨?_,?_⟩
    · simp only [addGo,addValue]
      rw [carryLaw,accumBit]
    · have e : (m/2).size+(n/2).size < m.size+n.size := by
        have hp := Nat.size_le_size (Nat.div_le_self m 2)
        by_cases k : n = 0
        · have := halfSize (n := m) (by simp_all)
          subst n; simp; omega
        · have := halfSize k; omega
      simp only [addGo,addRank,addKey,pair_len,encLen,List.length_cons]; omega
  · intro s; simp only [id_eq,addRank,addKey,pair_len,encLen,eval_mul,eval_X,eval_ofNat]; omega

theorem addF (h : NF x m) (g : NF x n) : NF x (fun i => m i+n i) := by
  refine ((h.join (g.join (constF x [0]))).trans
    ((addLoop false).reindex (fun i : α => (m i,n i,false,[])))).change ?_
  intro i; simp [addValue,accum,balance,evalW]; congr 1

theorem subF (h : NF x m) (g : NF x n) : NF x (fun i => m i-n i) := by
  refine ((h.join (g.join (constF x [0]))).trans
    ((addLoop true).reindex (fun i : α => (m i,n i,false,[])))).change ?_
  intro i; simp [addValue,accum,balance,evalW]; congr 1; split_ifs <;> omega

theorem leF (h : NF x m) (g : NF x n) : Knows x (fun i => m i ≤ n i) :=
  (isZero (subF h g)).congr fun i => by omega

theorem chooseN {P : α → Prop} [DecidablePred P]
    (k : Knows x P) (h : NF x m) (g : NF x n) :
    NF x (fun i => if P i then m i else n i) :=
  (k.ite h g).change fun i => by split_ifs <;> simp_all

theorem applyBin (f : ℕ → ℕ → W) (base : Fast encNat (fun a => f a 0))
    (updateF : Fast (fun i : Sym × ℕ × ℕ => i.1 :: f i.2.1 i.2.2)
      (fun i => f i.2.1 (digit i.1 i.2.2)))
    (sz : ∀ a b, (f a b).length ≤ 6*(a.size+b.size+1)) (h : NF x m) (g : NF x n) :
    Fast x (fun i => f (m i) (n i)) :=
  (binaryF f base updateF sz h (g.trans (reversed _))).change fun i => by rw [evalEnc]

def mulKey (a b : ℕ) := pair (encNat a) (encNat (a*b))
theorem mulF (h : NF x m) (g : NF x n) : NF x (fun i => m i*n i) := by
  suffices Fast x (fun i => mulKey (m i) (n i)) from this.snd
  refine applyBin mulKey ?_ ?_ ?_ h g
  · exact ((fastId _).join (constF _ [])).change fun a => by simp [mulKey]
  · let w := fun i : Sym × ℕ × ℕ => i.1 :: mulKey i.2.1 i.2.2
    have a : NF w (fun i => i.2.1) := (fastId w).tail.fst
    have b : NF w (fun i => i.2.1*i.2.2) := (fastId w).tail.snd
    have k := dblF b false
    refine (a.join (((fastId w).starts 1).ite (addF k a) k)).change ?_
    rintro ⟨c,a,b⟩
    by_cases e : c = 1 <;> simp [w,mulKey,digit,e,Nat.bit_val] <;> ring_nf
  · intro a b
    have hm : (a*b).size ≤ a.size+b.size := by
      rw [Nat.size_le,pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)
    simp only [mulKey,pair_len,encLen]; omega

theorem digitDiv (a b : ℕ) (c : Sym) :
    let r := digit c (b%a)
    let t := a ≠ 0 ∧ a ≤ r
    (digit c b / a = if t then Nat.bit true (b/a) else Nat.bit false (b/a)) ∧
    (digit c b % a = if t then r-a else r) := by
  dsimp only
  by_cases ha : a = 0
  · simp [ha]
  have he : digit c b = digit c (b%a) + a * (2*(b/a)) := by
    simp only [digit,Nat.bit_val]
    have := Nat.mod_add_div b a
    rw [show a*(2*(b/a)) = 2*(a*(b/a)) by ring]; omega
  have lt : digit c (b%a) < 2*a := by
    have := Nat.mod_lt b (by omega : 0 < a)
    unfold digit; rw [Nat.bit_val]; cases decide (c = 1) <;> simp <;> omega
  rw [he,Nat.add_mul_div_left _ _ (by omega),Nat.add_mul_mod_self_left]
  by_cases h : a ≤ digit c (b%a)
  · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega), Nat.mod_eq_sub_mod h,
      Nat.mod_eq_of_lt (by omega : digit c (b%a)-a < a)]
    simp [h,ha,Nat.bit_true_apply,add_comm]
  · simp [h, Nat.div_eq_of_lt (by omega : digit c (b%a) < a),
      Nat.mod_eq_of_lt (by omega : digit c (b%a) < a),Nat.bit_false_apply]

def divKey (a b : ℕ) := pair (encNat a) (pair (encNat (b/a)) (encNat (b%a)))

theorem divModF (h : NF x m) (g : NF x n) : Fast x (fun i => divKey (n i) (m i)) := by
  refine applyBin divKey ?_ ?_ ?_ g h
  · exact ((fastId _).join (constF _ (pair [] []))).change fun a => by simp [divKey]
  · let w := fun i : Sym × ℕ × ℕ => i.1 :: divKey i.2.1 i.2.2
    have a : NF w (fun i => i.2.1) := (fastId w).tail.fst
    have b : NF w (fun i => i.2.2/i.2.1) := (fastId w).tail.snd.fst
    have r : NF w (fun i => i.2.2%i.2.1) := (fastId w).tail.snd.snd
    have t : NF w (fun i => digit i.1 (i.2.2%i.2.1)) := by
      refine (((fastId w).starts 1).ite (dblF r true) (dblF r false)).change ?_
      intro i; by_cases e : i.1 = 1 <;> simp [w,e,digit]
    have k := (isZero a).not.and (leF a t)
    refine (a.join ((chooseN k (dblF b true) (dblF b false)).join
      (chooseN k (subF t a) t))).change ?_
    rintro ⟨c,a,b⟩
    simp only [divKey,(digitDiv a b c).1,(digitDiv a b c).2]
  · intro a b
    have := Nat.size_le_size (Nat.div_le_self b a)
    have := Nat.size_le_size (Nat.mod_le b a)
    simp only [divKey,pair_len,encLen]; omega

theorem divF (h : NF x m) (g : NF x n) : NF x (fun i => m i/n i) := (divModF h g).snd.fst
theorem modF (h : NF x m) (g : NF x n) : NF x (fun i => m i%n i) := (divModF h g).snd.snd

/- Two Euclidean divisions per iteration ensure the second argument loses
   at least one bit, even when the first remainder is close to the divisor. -/
def gcdKey (s : ℕ × ℕ) := pair (encNat s.1) (encNat s.2)
def gcdGo (s : ℕ × ℕ) : ℕ × ℕ :=
  let r := s.1 % s.2
  if r = 0 then (s.2,0) else (r,s.2%r)
def gcdFuel (s : ℕ × ℕ) := 3*max s.1.size s.2.size+1

theorem gcdF (h : NF x m) (g : NF x n) : NF x (fun i => Nat.gcd (m i) (n i)) := by
  have a : NF gcdKey (fun s => s.1) := fstF _ _
  have b : NF gcdKey (fun s => s.2) := sndF _ _
  have c := modF a b
  refine (h.join g).trans (iterateF (fun i => (m i,n i)) gcdKey
    (fun s => encNat (Nat.gcd s.1 s.2)) _ _ gcdGo (fun s => s.2.size) gcdFuel (4*X+1)
    (fastId _) (isZero b) a ?_ ?_ ?_ ?_ ?_)
  · exact ((isZero c).ite (b.join (constF _ [])) (c.join (modF b c))).change fun s => by
      by_cases e : s.1%s.2 = 0 <;> simp [gcdGo,gcdKey,e]
  · intro s e; simp [e]
  · rintro ⟨a,b⟩ h
    have hb : b ≠ 0 := h
    have hp := halfSize hb
    have lt := Nat.mod_lt a (by omega : 0 < b)
    have hg : Nat.gcd a b = Nat.gcd b (a%b) := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm (a%b)]
    by_cases e : a%b = 0
    · simp only [gcdGo,gcdFuel,e,if_true,Nat.size_zero,Nat.gcd_zero_right]
      rw [e,Nat.gcd_zero_right] at hg
      exact ⟨congrArg _ hg,by omega,by omega⟩
    have hh : b%(a%b) ≤ b/2 := by
      have := Nat.mod_lt b (by omega : 0 < a%b)
      by_cases hv : a%b ≤ b/2
      · omega
      rw [Nat.mod_eq_sub_mod lt.le]
      exact (Nat.mod_le _ _).trans (by omega)
    have := Nat.size_le_size hh
    have := Nat.size_le_size lt.le
    simp only [gcdGo,gcdFuel,if_neg e]
    rw [hg,Nat.gcd_comm b,Nat.gcd_rec (a%b) b,Nat.gcd_comm (b%(a%b))]
    exact ⟨rfl,by omega,by omega⟩
  · intro s; simp only [gcdKey,pair_len,encLen,gcdFuel]; omega
  · intro i; simp only [pair_len,encLen,gcdFuel,eval_add,eval_mul,eval_X,eval_ofNat,eval_one]; omega

/-- Work with positive and negative parts separately until encoding the sign. -/
def IFast (x : α → W) (a : α → ℤ) :=
  NF x (fun i => (a i).toNat) ∧ NF x (fun i => (-a i).toNat)

def RF (x : α → W) (a : α → ℚ) :=
  IFast x (fun i => (a i).num) ∧ NF x (fun i => (a i).den)

section Signed
variable {u v : α → ℤ} {a b : α → ℚ}

theorem fromDiff (h : NF x m) (g : NF x n) (e : ∀ i, u i = (m i : ℤ) - n i) :
    IFast x u := by
  constructor
  · refine (subF h g).change ?_
    intro i; dsimp; rw [e]; congr 1; omega
  · refine (subF g h).change ?_
    intro i; dsimp; rw [e]; congr 1; omega

theorem natI (h : NF x m) : IFast x (fun i => m i) := by
  apply fromDiff h (n := fun _ => 0) (constF _ [])
  simp

theorem plusI (h : IFast x u) (g : IFast x v) : IFast x (fun i => u i + v i) := by
  apply fromDiff (addF h.1 g.1) (addF h.2 g.2)
  intro i; dsimp; omega

theorem timesI (h : IFast x u) (g : IFast x v) : IFast x (fun i => u i * v i) := by
  apply fromDiff (addF (mulF h.1 g.1) (mulF h.2 g.2))
    (addF (mulF h.1 g.2) (mulF h.2 g.1))
  intro i
  have e (z : ℤ) : (z.toNat : ℤ) - (-z).toNat = z := by omega
  dsimp
  conv_lhs => rw [← e (u i), ← e (v i)]
  ring

theorem absI (h : IFast x u) : NF x (fun i => (u i).natAbs) := by
  refine (addF h.1 h.2).change ?_
  intro i; dsimp; congr 1; omega

theorem normalized (q : ℚ) (n : ℤ) (d : ℕ) (hd : d ≠ 0)
    (he : q = Rat.divInt n d) :
    let g := Nat.gcd n.natAbs d
    n.toNat/g = q.num.toNat ∧ (-n).toNat/g = (-q.num).toNat ∧ d/g = q.den := by
  obtain ⟨c,hc,hdc⟩ := Rat.num_den_mk (by exact_mod_cast hd) he
  have cp : 0 < c := by
    have hd' : (0 : ℤ) < d := by omega
    rw [hdc] at hd'
    exact pos_of_mul_pos_left hd' (by positivity)
  have hdc' : d = c.natAbs*q.den := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hdc
  have hg : Nat.gcd n.natAbs d = c.natAbs := by
    rw [hc,hdc',Int.natAbs_mul,Nat.gcd_mul_left,q.reduced.gcd_eq_one,mul_one]
  have hn (z : ℤ) : (c*z).toNat = c.natAbs * z.toNat := by
    by_cases e : 0 ≤ z
    · apply Int.ofNat_inj.mp
      rw [Int.toNat_of_nonneg (mul_nonneg cp.le e),Int.natCast_mul,
        Int.toNat_of_nonneg e,Int.natCast_natAbs,abs_of_pos cp]
    · rw [Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos cp.le (by omega)),
        Int.toNat_of_nonpos (by omega : z ≤ 0),mul_zero]
  have hp : 0 < c.natAbs := by omega
  dsimp only
  rw [hg,hc,← mul_neg,hn,hn,hdc']
  simp [Nat.mul_div_cancel_left _ hp]

theorem normalizeF (h : IFast x u) (g : NF x n) (hd : ∀ i, n i ≠ 0)
    (he : ∀ i, a i = Rat.divInt (u i) (n i)) : RF x a := by
  have d := gcdF (absI h) g
  have t (i : α) := normalized _ _ _ (hd i) (he i)
  exact ⟨⟨(divF h.1 d).change fun i => congrArg encNat (t i).1,
    (divF h.2 d).change fun i => congrArg encNat (t i).2.1⟩,
    (divF g d).change fun i => congrArg encNat (t i).2.2⟩

theorem RF.mul (h : RF x a) (g : RF x b) : RF x (fun i => a i * b i) := by
  apply normalizeF (timesI h.1 g.1) (mulF h.2 g.2)
  · exact fun i => Nat.mul_ne_zero (a i).den_ne_zero (b i).den_ne_zero
  intro i; dsimp
  rw [← Rat.divInt_mul_divInt,Rat.num_divInt_den,Rat.num_divInt_den]

theorem RF.add (h : RF x a) (g : RF x b) : RF x (fun i => a i + b i) := by
  apply normalizeF (plusI (timesI h.1 (natI g.2)) (timesI (natI h.2) g.1)) (mulF h.2 g.2)
  · exact fun i => Nat.mul_ne_zero (a i).den_ne_zero (b i).den_ne_zero
  intro i; dsimp; exact Rat.add_num_den _ _

theorem RF.write (h : RF x a) : Fast x (fun i => encRat (a i)) := by
  have k := (isZero h.1.2).ite (constF x [0]) (constF x [1])
  refine (((k.cat (absI h.1)).cat (constF x [2])).cat h.2).change ?_
  intro i
  by_cases e : (a i).num < 0
  · have hn : (-(a i).num).toNat ≠ 0 := by omega
    simp [e,hn,encRat,encInt,bit]
  · have hn : (-(a i).num).toNat = 0 := by omega
    simp [e,hn,encRat,encInt,bit]

end Signed

theorem Fast.first (h : Fast x y) : Fast x (fun i => [(y i).head?.getD 0]) := by
  have c := (h.starts 0).ite (constF x [0]) ((h.starts 1).ite (constF x [1])
    ((h.starts 2).ite (constF x [2]) ((h.starts 3).ite (constF x [3]) (constF x [0]))))
  exact c.change fun i => by cases (y i).head? with
    | none => rfl
    | some c => fin_cases c <;> rfl

abbrev Sep := {a : W // 2 ∉ a} × W × W
def sepKey (s : Sep) := pair (s.1.val ++ 2::s.2.1) s.2.2
def sepGo (s : Sep) : Sep :=
  (⟨s.1.val.tail,fun h => s.1.property (List.mem_of_mem_tail h)⟩,
   s.2.1, s.2.2 ++ [(s.1.val ++ 2::s.2.1).head?.getD 0])

theorem splitF (h : Fast x (fun i => y i ++ 2::z i)) (hn : ∀ i, 2 ∉ y i) :
    Fast x (fun i => pair (y i) (z i)) := by
  have a : Fast sepKey (fun s => s.1.val ++ 2::s.2.1) := fstF _ _
  have b : Fast sepKey (fun s => s.2.2) := sndF _ _
  have t : Knows sepKey (fun s => s.1.val = []) := by
    refine (a.starts 2).congr ?_
    rintro ⟨⟨_|⟨c,l⟩,ne⟩,d,w⟩
    · simp
    · simp at ne; simp [Ne.symm ne.1]
  refine h.trans (iterateF (fun i => (⟨y i,hn i⟩,z i,[])) sepKey
    (fun s => pair (s.2.2 ++ s.1.val) s.2.1) _ _ sepGo (fun s => s.1.val.length)
    (fun s => (sepKey s).length) (3*X+1) ((fastId _).join (constF _ [])) t
    (b.join a.tail) ?_ ?_ ?_ (fun _ => le_rfl) ?_)
  · refine ((t.ite a a.tail).join (b.cat a.first)).change ?_
    rintro ⟨⟨_|⟨c,l⟩,ne⟩,d,w⟩ <;> simp [sepKey,sepGo]
  · rintro ⟨⟨u,hu⟩,d,w⟩ e
    change u = [] at e; simp [e]
  · rintro ⟨⟨_|⟨c,l⟩,ne⟩,d,w⟩ e
    · exact (e rfl).elim
    · simp [sepGo,sepKey]; omega
  · intro i; simp only [sepKey,pair_len,List.length_nil,List.length_append,List.length_cons,
      eval_add,eval_mul,eval_X,eval_ofNat,eval_one]; omega

theorem readRF {a : α → ℚ} (h : Fast x (fun i => encRat (a i))) : RF x a := by
  have p : Fast x (fun i => pair (encInt (a i).num) (encNat (a i).den)) := by
    apply splitF _ (fun i => two_notMem_encInt _)
    exact h.change fun i => by simp [encRat]
  have c := p.fst
  have k : Knows x (fun i => (a i).num < 0) := by
    refine (c.starts 1).congr ?_
    intro i; by_cases e : (a i).num < 0 <;> simp [encInt,bit,e]
  have d : NF x (fun i => (a i).num.natAbs) := c.tail
  have u : NF x (fun _ => 0) := constF x []
  refine ⟨fromDiff (chooseN k u d) (chooseN k d u) ?_,p.snd⟩
  intro i; split_ifs <;> omega

/- `raw` omits only the length header. Lookup consumes one row per iteration,
   so even a large binary index cannot cause more iterations than rows. -/
def row (e : Tr) := pair (encNat e.1) (pair (encRat e.2.1) (pair (encRat e.2.2) []))
def raw (l : List Tr) := l.flatMap row
def front (l : List Tr) : Tr := l.headD (0,0,0)

@[simp] theorem raw_nil : raw [] = [] := rfl
theorem raw_cons (e : Tr) (l : List Tr) : raw (e::l) = row e ++ raw l := rfl
theorem rawSize (l : List Tr) : l.length ≤ (raw l).length := by
  induction l with
  | nil => exact le_rfl
  | cons e l ih =>
    rw [List.length_cons,raw_cons,List.length_append]
    have : 0 < (row e).length := by simp [row]
    omega

theorem encR (l : List Tr) : encRecovery l = pair (encNat l.length) (raw l) := by
  simp [encRecovery,fList,fNat,fRat,pair,raw,List.append_assoc]
  congr 1
  funext e
  simp [row,pair]

variable {l s : α → List Tr}

theorem nullF (h : Fast x (fun i => raw (l i))) : Knows x (fun i => l i = []) := by
  refine h.empty.congr fun i => ⟨fun e => ?_,fun e => by rw [e]; rfl⟩
  have g := rawSize (l i)
  rw [e] at g
  simpa using g

theorem unpackF (h : Fast x (fun i => raw (l i))) :
    Fast x (fun i => row (front (l i))) ∧ Fast x (fun i => raw (l i).tail) := by
  have t : Fast x (fun i => pair (encNat (front (l i)).1)
      (pair (encRat (front (l i)).2.1) (pair (encRat (front (l i)).2.2) (raw (l i).tail)))) := by
    refine ((nullF h).ite (constF _ (row (0,0,0))) h).change ?_
    intro i; cases l i with
    | nil => rfl
    | cons e l => simp [raw_cons,row,front,pair,List.append_assoc]
  exact ⟨t.fst.join (t.snd.fst.join (t.snd.snd.fst.join (constF _ []))), t.snd.snd.snd⟩

def scanKey (s : ℕ × List Tr) := pair (encNat s.1) (raw s.2)
def scanGo (s : ℕ × List Tr) := (s.1-1,s.2.tail)

theorem lookupF (h : NF x n) (g : Fast x (fun i => raw (l i))) :
    Fast x (fun i => row ((l i).getD (n i) (0,0,0))) := by
  have a : NF scanKey (fun s => s.1) := fstF _ _
  have b : Fast scanKey (fun s => raw s.2) := sndF _ _
  have u : NF scanKey (fun _ => 1) := constF _ _
  refine (h.join g).trans (iterateF (fun i => (n i,l i)) scanKey
    (fun s => row (s.2.getD s.1 (0,0,0))) _ _ scanGo (fun s => s.2.length)
    (fun s => (scanKey s).length) (2*X) (fastId _)
    (((isZero a).not.and (nullF b).not).not) (unpackF b).1
    ((subF a u).join (unpackF b).2) ?_ ?_ (fun _ => le_rfl) ?_)
  · rintro ⟨_|n,_|⟨e,l⟩⟩ h <;> first | rfl | simp at h
  · rintro ⟨_|n,_|⟨e,l⟩⟩ h <;> try simp at h
    refine ⟨rfl,by simp [scanGo],?_⟩
    have : n.size ≤ (n+1).size := Nat.size_le_size (Nat.le_succ n)
    simp only [scanGo,scanKey,Nat.add_sub_cancel,List.tail_cons,pair_len,encLen,
      raw_cons,List.length_append]; omega
  · intro i; have := rawSize (l i)
    simp only [scanKey,pair_len,eval_mul,eval_ofNat,eval_X]; omega

theorem combineF {e : α → Tr} (h : Fast x (fun i => raw (s i)))
    (g : Fast x (fun i => row (e i))) :
    Fast x (fun i => row (combine (s i) (e i))) := by
  have k := lookupF g.fst h
  have a := readRF g.snd.fst
  have b := readRF g.snd.snd.fst
  have a' := readRF k.snd.fst
  have b' := readRF k.snd.snd.fst
  exact k.fst.join ((a.mul a').write.join (((a.mul b').add b).write.join (constF _ [])))

abbrev MapState := List Tr × List Tr × W
def mapKey (t : MapState) := pair (raw t.1) (pair (raw t.2.1) t.2.2)
def mapGo (t : MapState) : MapState :=
  (t.1,t.2.1.tail,t.2.2 ++ row (combine t.1 (front t.2.1)))
/-- Reserve the polynomial output-size bound of `combineF` for each remaining
row. Appending a result consumes at most one row's reserve. -/
def mapFuel (p : Pn) (t : MapState) :=
  (mapKey t).length + t.2.1.length * p.eval (pair (raw t.1) (raw t.2.1)).length

theorem mapF (h : Fast x (fun i => raw (s i))) (g : Fast x (fun i => raw (l i))) :
    Fast x (fun i => raw ((l i).map (combine (s i)))) := by
  have a : Fast mapKey (fun t => raw t.1) := fstF _ _
  have b : Fast mapKey (fun t => raw t.2.1) := (fastId _).snd.fst
  have c : Fast mapKey (fun t => t.2.2) := (fastId _).snd.snd
  have e : Fast (fun t : List Tr × Tr => pair (raw t.1) (row t.2))
      (fun t => row (combine t.1 t.2)) := combineF (fstF _ _) (sndF _ _)
  obtain ⟨p,hp⟩ := e.length
  refine (h.join g).trans (iterateF (fun i => (s i,l i,[])) mapKey
    (fun t => t.2.2 ++ raw (t.2.1.map (combine t.1))) _ _ mapGo (fun t => t.2.1.length)
    (mapFuel p) (3*X+1+X*p)
    ((fstF _ _).join ((sndF _ _).join (constF _ []))) (nullF b) c
    (a.join ((unpackF b).2.join (c.cat (combineF a (unpackF b).1)))) ?_ ?_ ?_ ?_)
  · intro t e; simp [e]
  · rintro ⟨s,_|⟨e,l⟩,w⟩ ne
    · exact (ne rfl).elim
    refine ⟨by simp [mapGo,raw_cons,front],by simp [mapGo],?_⟩
    have le₁ : (pair (raw s) (row e)).length ≤ (pair (raw s) (raw (e::l))).length := by
      simp [pair_len,raw_cons]
    have le₂ : (pair (raw s) (raw l)).length ≤ (pair (raw s) (raw (e::l))).length := by
      simp [pair_len,raw_cons]
    have hrow : (row (combine s e)).length ≤ p.eval (pair (raw s) (raw (e::l))).length :=
      (hp (s,e)).trans (monoEval p le₁)
    have htail := Nat.mul_le_mul_left l.length (monoEval p le₂)
    simp only [mapFuel,mapGo,mapKey,front,List.headD_cons,List.tail_cons,List.length_cons,
      Nat.succ_mul,pair_len,raw_cons,List.length_append] at hrow htail ⊢
    omega
  · intro t; exact Nat.le_add_right _ _
  · intro i
    have le : (l i).length ≤ (pair (raw (s i)) (raw (l i))).length := by
      rw [pair_len]; have := rawSize (l i); omega
    have hm := Nat.mul_le_mul_right (p.eval (pair (raw (s i)) (raw (l i))).length) le
    simp only [mapFuel,mapKey,pair_len,List.length_nil,eval_add,eval_mul,eval_X,eval_one,eval_ofNat]
      at le hm ⊢
    omega

theorem recoveryF (h : Fast x (fun i => encRecovery (l i)))
    (g : Fast x (fun i => encRecovery (s i))) :
    Fast x (fun i => encRecovery ((l i).map (combine (s i)))) := by
  simp only [encR,List.length_map] at h g ⊢
  exact h.fst.join (mapF g.snd h.snd)

end SLComposition

open SLComposition

theorem solution {P Q R : RealSearch} (hPQ : SLReduces P Q) (hQR : SLReduces Q R) :
    SLReduces P R := by
  obtain ⟨J,r,hJ,hr,h⟩ := hPQ
  obtain ⟨K,s,hK,hs,g⟩ := hQR
  have f := (fast_iff _ _ _).mpr hJ
  refine ⟨fun i => K (J i),fun i => (r i).map (combine (s (J i))),
    (fast_iff _ _ _).mp (f.trans (((fast_iff _ _ _).mpr hK).reindex J)),
    (fast_iff _ _ _).mp (recoveryF ((fast_iff _ _ _).mpr hr)
      (f.trans (((fast_iff _ _ _).mpr hs).reindex J))),fun i => ?_⟩
  obtain ⟨lr,br,vr⟩ := h i
  obtain ⟨ls,bs,vs⟩ := g (J i)
  refine ⟨(List.length_map _).trans lr,?_,?_⟩
  · intro e he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    exact bs ((s (J i)).getD d.1 (0,0,0)) (entry (by rw [ls]; exact br d hd))
  · intro z hz
    rw [recovered _ _ lr br]
    exact vr _ (vs z hz)
