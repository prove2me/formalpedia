-- Prove2me | solution 1 for FourBlockIP350.Main.Bridge.intmul_of_trace
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:22:34.313052+00:00
-- url     : https://prove2.me/submissions/a0b14c9f-57fb-4d5e-bf6a-1d9bab23812b

import Mathlib
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_6e.hex_3b.Def_FourBlockIP350_Main_BinaryEncoding
noncomputable section
namespace FourBlockIP350.Main.BridgeSim
open OAI.MetricKMedian.Binary Turing
variable (M : Machine)
noncomputable def Sset : Finset (TM2.Stmt (fun _ : M.K => Bool) M.Label M.State) := by
  classical
  exact Finset.univ.biUnion (fun l => TM2.stmts₁ (M.code l))
abbrev Sub := {q // q ∈ Sset M}
theorem code_mem (l : M.Label) : M.code l ∈ Sset M := by
  classical
  unfold Sset
  exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, TM2.stmts₁_self⟩
theorem sset_trans {q q' : TM2.Stmt (fun _ : M.K => Bool) M.Label M.State}
    (hq : q ∈ Sset M) (h : q' ∈ TM2.stmts₁ q) : q' ∈ Sset M := by
  classical
  unfold Sset at *
  obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.1 hq
  exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, TM2.stmts₁_trans hl h⟩
noncomputable def sub (q : TM2.Stmt (fun _ : M.K => Bool) M.Label M.State) : Sub M := by
  classical
  exact if h : q ∈ Sset M then ⟨q, h⟩ else ⟨M.code M.main, code_mem M M.main⟩
theorem sub_val {q : TM2.Stmt (fun _ : M.K => Bool) M.Label M.State} (h : q ∈ Sset M) :
    (sub M q).val = q := by
  classical
  unfold sub; rw [dif_pos h]
inductive Q where
  | init | seek | copy
  | exec (q : Sub M) (v : M.State)
  | pushB (q : Sub M) (v : M.State) (κ : M.K) (b : Bool)
  | copyOut | halt
  deriving Fintype
abbrev Sym := Fin 5
def bs (b : Bool) : Sym := if b then 3 else 2
def dec (x : Sym) : Option Bool := if x = 3 then some true else if x = 2 then some false else none
@[simp] theorem dec_bs (b : Bool) : dec (bs b) = some b := by cases b <;> decide
@[simp] theorem bs_ne_one (b : Bool) : bs b ≠ 1 := by cases b <;> decide
@[simp] theorem bs_ne_zero (b : Bool) : bs b ≠ 0 := by cases b <;> decide
@[simp] theorem bs_ne_four (b : Bool) : bs b ≠ 4 := by cases b <;> decide
def nt : ℕ := Fintype.card M.K + 2
theorem nt_eq : nt M = Fintype.card M.K + 2 := rfl
def t0 : Fin (nt M) := ⟨0, by rw [nt_eq]; omega⟩
def t1 : Fin (nt M) := ⟨1, by rw [nt_eq]; omega⟩
def tk (κ : M.K) : Fin (nt M) := ⟨(Fintype.equivFin M.K κ).val + 2, by
  have := (Fintype.equivFin M.K κ).isLt; rw [nt_eq]; omega⟩
theorem t0_ne_t1 : t0 M ≠ t1 M := by simp [t0, t1, Fin.ext_iff]
theorem tk_ne_t0 (κ : M.K) : tk M κ ≠ t0 M := by simp [tk, t0, Fin.ext_iff]
theorem tk_ne_t1 (κ : M.K) : tk M κ ≠ t1 M := by simp [tk, t1, Fin.ext_iff]
theorem tk_inj {κ κ' : M.K} : tk M κ = tk M κ' ↔ κ = κ' := by
  constructor
  · intro h
    simp only [tk, Fin.ext_iff, Nat.add_right_cancel_iff] at h
    exact (Fintype.equivFin M.K).injective (Fin.ext h)
  · rintro rfl; rfl
theorem tape_cases (i : Fin (nt M)) : i = t0 M ∨ i = t1 M ∨ ∃ κ, i = tk M κ := by
  rcases i with ⟨i, hi⟩
  rcases i with _ | _ | i
  · left; rfl
  · right; left; rfl
  · right; right
    refine ⟨(Fintype.equivFin M.K).symm ⟨i, by rw [nt_eq] at hi; omega⟩, ?_⟩
    simp [tk]
def san (a : Fin (nt M) → Sym) (act : Fin (nt M) → Sym × IntMul.Move) :
    Fin (nt M) → Sym × IntMul.Move := fun i =>
  if a i = 1 then (1, if (act i).2 = IntMul.Move.left then IntMul.Move.stay else (act i).2)
  else (if i = t0 M then a i else if (act i).1 = 1 then 0 else (act i).1, (act i).2)
def keep (a : Fin (nt M) → Sym) : Fin (nt M) → Sym × IntMul.Move := fun i => (a i, IntMul.Move.stay)
open Classical in
noncomputable def intended : Q M → (Fin (nt M) → Sym) → Q M × (Fin (nt M) → Sym × IntMul.Move)
  | .init, a => (.seek, Function.update (Function.update (keep M a) (t0 M) (a (t0 M), .right))
      (t1 M) (a (t1 M), .right))
  | .seek, a => if a (t0 M) = 4 then
        (.copy, Function.update (Function.update (keep M a) (t0 M) (a (t0 M), .left))
          (tk M M.input) (a (tk M M.input), .right))
      else (.seek, Function.update (keep M a) (t0 M) (a (t0 M), .right))
  | .copy, a => if a (t0 M) = 1 then
        (.exec (sub M (M.code M.main)) M.initial,
          Function.update (keep M a) (tk M M.input) (a (tk M M.input), .left))
      else (.copy, Function.update (Function.update (keep M a) (t0 M) (a (t0 M), .left))
          (tk M M.input) (a (t0 M), .right))
  | .exec q v, a =>
      match q.val with
      | .push κ f q' => (.pushB (sub M q') v κ (f v),
          Function.update (keep M a) (tk M κ) (a (tk M κ), .right))
      | .peek κ f q' => (.exec (sub M q') (f v (dec (a (tk M κ)))), keep M a)
      | .pop κ f q' => (.exec (sub M q') (f v (dec (a (tk M κ)))),
          if dec (a (tk M κ)) = none then keep M a
          else Function.update (keep M a) (tk M κ) (0, .left))
      | .load g q' => (.exec (sub M q') (g v), keep M a)
      | .branch g q₁ q₂ => (.exec (sub M (cond (g v) q₁ q₂)) v, keep M a)
      | .goto g => (.exec (sub M (M.code (g v))) v, keep M a)
      | .halt => (.copyOut, keep M a)
  | .pushB q v κ b, a => (.exec q v, Function.update (keep M a) (tk M κ) (bs b, .stay))
  | .copyOut, a => if dec (a (tk M M.output)) = none then (.halt, keep M a)
      else (.copyOut, Function.update (Function.update (keep M a) (t1 M) (a (tk M M.output), .right))
          (tk M M.output) (0, .left))
  | .halt, a => (.halt, keep M a)
noncomputable def δ (q : Q M) (a : Fin (nt M) → Sym) : Q M × (Fin (nt M) → Sym × IntMul.Move) :=
  ((intended M q a).1, san M a (intended M q a).2)
theorem δ_halt (a : Fin (nt M) → Sym) : δ M .halt a = (.halt, fun i => (a i, IntMul.Move.stay)) := by
  simp only [δ, intended]
  congr 1
  funext i
  simp only [san, keep]
  split_ifs with h1 h2 <;> simp_all [t0]
@[reducible] noncomputable def P : IntMul.MultitapeTM where
  Sym := Sym
  blank := 0
  startSym := 1
  zero := 2
  one := 3
  sep := 4
  syms_distinct := by decide
  K := Q M
  qStart := .init
  qHalt := .halt
  start_ne_halt := by simp
  k := nt M
  two_le_k := by rw [nt_eq]; omega
  δ := δ M
  start_preserved := by
    intro q a i h
    simp only [δ, san, h, if_true]
    refine ⟨trivial, ?_⟩
    split_ifs <;> simp_all
  start_only_at_start := by
    intro q a i h
    simp only [δ, san, h, if_false]
    split_ifs with h1 h2
    · subst h1; exact h
    · decide
    · exact h2
  halt_fixed := δ_halt M
  input_readonly := by
    intro q a
    simp only [δ, san]
    show (san M a _ (t0 M)).1 = a (t0 M)
    unfold san
    split_ifs with h1 <;> simp_all
def Good (x : Sym) (i : Fin (nt M)) (y : Sym × IntMul.Move) : Prop :=
  (x = 1 → y.1 = 1 ∧ y.2 ≠ IntMul.Move.left) ∧ (x ≠ 1 → y.1 ≠ 1) ∧ (i = t0 M → y.1 = x)
theorem san_eq (a : Fin (nt M) → Sym) (act : Fin (nt M) → Sym × IntMul.Move)
    (h : ∀ i, Good M (a i) i (act i)) : san M a act = act := by
  funext i
  obtain ⟨h1, h2, h3⟩ := h i
  unfold san
  by_cases ha : a i = 1
  · obtain ⟨e1, e2⟩ := h1 ha
    rw [if_pos ha, if_neg e2]
    exact Prod.ext e1.symm rfl
  · rw [if_neg ha]
    by_cases hi : i = t0 M
    · rw [if_pos hi]; exact Prod.ext (h3 hi).symm rfl
    · rw [if_neg hi, if_neg (h2 ha)]
theorem good_keep (a : Fin (nt M) → Sym) : ∀ i, Good M (a i) i (keep M a i) := by
  intro i; refine ⟨fun h => ⟨h, by simp [keep]⟩, fun h => h, fun _ => rfl⟩
theorem good_update {a : Fin (nt M) → Sym} {act : Fin (nt M) → Sym × IntMul.Move}
    (h : ∀ i, Good M (a i) i (act i)) {j : Fin (nt M)} {x : Sym × IntMul.Move}
    (hj : Good M (a j) j x) : ∀ i, Good M (a i) i (Function.update act j x i) := by
  intro i
  by_cases hij : i = j
  · subst hij; rw [Function.update_self]; exact hj
  · rw [Function.update_of_ne hij]; exact h i
def mv : IntMul.Move → ℕ → ℕ
  | .left, p => p - 1
  | .stay, p => p
  | .right, p => p + 1
theorem step_of (c : (P M).Cfg) {st' : Q M} {act : Fin (nt M) → Sym × IntMul.Move}
    (hI : intended M c.state (fun i => c.cells i (c.head i)) = (st', act))
    (hg : ∀ i, Good M (c.cells i (c.head i)) i (act i)) :
    (P M).step c = ⟨st', fun i => Function.update (c.cells i) (c.head i) (act i).1,
      fun i => mv (act i).2 (c.head i)⟩ := by
  have hs := san_eq M _ _ hg
  unfold IntMul.MultitapeTM.step
  have e : (P M).δ c.state (fun i => c.cells i (c.head i)) = (st', act) := by
    show δ M _ _ = _
    unfold δ
    have h1 := congrArg Prod.fst hI
    have h2 := congrArg Prod.snd hI
    simp only at h1 h2
    erw [h1, h2, hs]
  have e' : δ M c.state (fun i => c.cells i (c.head i)) = (st', act) := e
  simp only [e']
  congr 1
  funext i
  cases (act i).2 <;> rfl
def kOf (i : Fin (nt M)) : M.K :=
  if h : i.val - 2 < Fintype.card M.K then (Fintype.equivFin M.K).symm ⟨i.val - 2, h⟩ else M.input
theorem kOf_tk (κ : M.K) : kOf M (tk M κ) = κ := by
  have h : (tk M κ).val - 2 < Fintype.card M.K := by
    simp only [tk]; have := (Fintype.equivFin M.K κ).isLt; omega
  unfold kOf; rw [dif_pos h]
  apply (Fintype.equivFin M.K).injective
  simp [tk]
def pick {α : Type} (x y : α) (z : M.K → α) (i : Fin (nt M)) : α :=
  if i = t0 M then x else if i = t1 M then y else z (kOf M i)
@[simp] theorem pick_t0 {α : Type} (x y : α) (z : M.K → α) : pick M x y z (t0 M) = x := by
  simp [pick]
@[simp] theorem pick_t1 {α : Type} (x y : α) (z : M.K → α) : pick M x y z (t1 M) = y := by
  simp [pick, (t0_ne_t1 M).symm]
@[simp] theorem pick_tk {α : Type} (x y : α) (z : M.K → α) (κ : M.K) :
    pick M x y z (tk M κ) = z κ := by
  simp [pick, tk_ne_t0, tk_ne_t1, kOf_tk]
def tp (w : List Sym) : ℕ → Sym
  | 0 => 1
  | p + 1 => w.getD p 0
theorem tapeOf_eq (w : List Sym) : (P M).tapeOf w = tp w := by
  funext p; cases p <;> rfl
def mk (st : Q M) (inW outW : List Sym) (stk : M.K → List Sym) (inH outH : ℕ) (stH : M.K → ℕ) :
    (P M).Cfg := ⟨st, fun i => tp (pick M inW outW stk i), pick M inH outH stH⟩
theorem cfg_eq {c d : (P M).Cfg} (h1 : c.state = d.state) (h2 : c.cells = d.cells)
    (h3 : c.head = d.head) : c = d := by
  cases c; cases d; simp_all
theorem fun_eq {α : Type} {f g : Fin (nt M) → α} (h0 : f (t0 M) = g (t0 M))
    (h1 : f (t1 M) = g (t1 M)) (hk : ∀ κ, f (tk M κ) = g (tk M κ)) : f = g := by
  funext i
  rcases tape_cases M i with rfl | rfl | ⟨κ, rfl⟩
  · exact h0
  · exact h1
  · exact hk κ
theorem tp_append (w : List Sym) (x : Sym) :
    Function.update (tp w) (w.length + 1) x = tp (w ++ [x]) := by
  funext p
  rcases p with _ | p
  · simp [tp]
  · by_cases hp : p = w.length
    · subst hp; simp [tp]
    · rw [Function.update_of_ne (by omega)]
      simp only [tp]
      rcases Nat.lt_or_gt_of_ne hp with h | h
      · rw [List.getD_append _ _ _ _ h]
      · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simp; omega)]
theorem tp_pop (w : List Sym) (x : Sym) :
    Function.update (tp (w ++ [x])) (w.length + 1) 0 = tp w := by
  rw [← tp_append, Function.update_idem]
  funext p
  by_cases hp : p = w.length + 1
  · subst hp; simp [tp, List.getD_eq_default]
  · rw [Function.update_of_ne hp]
theorem tp_read_len (w : List Sym) (x : Sym) : tp (w ++ [x]) (w.length + 1) = x := by
  simp [tp]
def sw (l : List Bool) : List Sym := l.reverse.map bs
theorem sw_cons (b : Bool) (l : List Bool) : sw (b :: l) = sw l ++ [bs b] := by
  simp [sw]
theorem sw_length (l : List Bool) : (sw l).length = l.length := by simp [sw]
theorem read_stack (l : List Bool) : dec (tp (sw l) l.length) = l.head? := by
  rcases l with _ | ⟨b, l⟩
  · rfl
  · rw [sw_cons, List.length_cons, ← sw_length l, tp_read_len, dec_bs]; rfl
theorem read_stack_ne (l : List Bool) : tp (sw l) l.length = 1 ↔ l = [] := by
  rcases l with _ | ⟨b, l⟩
  · simp [tp]
  · rw [sw_cons, List.length_cons, ← sw_length l, tp_read_len]; simp
def rd (c : (P M).Cfg) : Fin (nt M) → Sym := fun i => c.cells i (c.head i)
theorem step_keep (c : (P M).Cfg) {st' : Q M}
    (hI : intended M c.state (rd M c) = (st', keep M (rd M c))) :
    (P M).step c = ⟨st', c.cells, c.head⟩ := by
  rw [step_of M c hI (good_keep M _)]
  congr 1
  funext i; exact Function.update_eq_self _ _
theorem step_upd1 (c : (P M).Cfg) {st' : Q M} (j : Fin (nt M)) (x : Sym) (m : IntMul.Move)
    (hI : intended M c.state (rd M c) = (st', Function.update (keep M (rd M c)) j (x, m)))
    (hg : Good M (rd M c j) j (x, m)) :
    (P M).step c = ⟨st', Function.update c.cells j (Function.update (c.cells j) (c.head j) x),
      Function.update c.head j (mv m (c.head j))⟩ := by
  rw [step_of M c hI (good_update M (good_keep M _) hg)]
  congr 1
  · funext i
    by_cases h : i = j
    · subst h; simp
    · simp only [Function.update_of_ne h]; exact Function.update_eq_self _ _
  · funext i
    by_cases h : i = j
    · subst h; simp
    · simp only [Function.update_of_ne h]; rfl
theorem step_upd2 (c : (P M).Cfg) {st' : Q M} (j j' : Fin (nt M)) (hj : j' ≠ j) (x x' : Sym)
    (m m' : IntMul.Move)
    (hI : intended M c.state (rd M c) = (st',
      Function.update (Function.update (keep M (rd M c)) j (x, m)) j' (x', m')))
    (hg : Good M (rd M c j) j (x, m)) (hg' : Good M (rd M c j') j' (x', m')) :
    (P M).step c = ⟨st', Function.update (Function.update c.cells j
        (Function.update (c.cells j) (c.head j) x)) j'
        (Function.update (c.cells j') (c.head j') x'),
      Function.update (Function.update c.head j (mv m (c.head j))) j' (mv m' (c.head j'))⟩ := by
  rw [step_of M c hI (good_update M (good_update M (good_keep M _) hg) hg')]
  congr 1
  · funext i
    by_cases h' : i = j'
    · subst h'; simp
    · by_cases h : i = j
      · subst h; simp [Function.update_of_ne h']
      · simp only [Function.update_of_ne h, Function.update_of_ne h']
        exact Function.update_eq_self _ _
  · funext i
    by_cases h' : i = j'
    · subst h'; simp
    · by_cases h : i = j
      · subst h; simp [Function.update_of_ne h']
      · simp only [Function.update_of_ne h, Function.update_of_ne h']; rfl
theorem mk_state (st st' : Q M) (inW outW : List Sym) (stk : M.K → List Sym) (inH outH : ℕ)
    (stH : M.K → ℕ) :
    (⟨st', (mk M st inW outW stk inH outH stH).cells, (mk M st inW outW stk inH outH stH).head⟩ :
      (P M).Cfg) = mk M st' inW outW stk inH outH stH := rfl
theorem pick_update_tk {α : Type} (x y : α) (z : M.K → α) (κ : M.K) (v : α) :
    Function.update (pick M x y z) (tk M κ) v = pick M x y (Function.update z κ v) := by
  apply fun_eq M
  · simp [Function.update_of_ne (tk_ne_t0 M κ).symm]
  · simp [Function.update_of_ne (tk_ne_t1 M κ).symm]
  · intro κ'
    by_cases h : κ' = κ
    · subst h; simp
    · rw [Function.update_of_ne (by rwa [Ne, tk_inj])]; simp [Function.update_of_ne h]
theorem pick_update_t0 {α : Type} (x y : α) (z : M.K → α) (v : α) :
    Function.update (pick M x y z) (t0 M) v = pick M v y z := by
  apply fun_eq M
  · simp
  · simp [Function.update_of_ne (t0_ne_t1 M).symm]
  · intro κ'; simp [Function.update_of_ne (tk_ne_t0 M κ')]
theorem pick_update_t1 {α : Type} (x y : α) (z : M.K → α) (v : α) :
    Function.update (pick M x y z) (t1 M) v = pick M x v z := by
  apply fun_eq M
  · simp [Function.update_of_ne (t0_ne_t1 M)]
  · simp
  · intro κ'; simp [Function.update_of_ne (tk_ne_t1 M κ')]
theorem cells_update_tk (x y : List Sym) (z : M.K → List Sym) (κ : M.K) (v : List Sym) :
    Function.update (fun i => tp (pick M x y z i)) (tk M κ) (tp v) =
      fun i => tp (pick M x y (Function.update z κ v) i) := by
  rw [← pick_update_tk M x y z κ v]
  funext i
  by_cases h : i = tk M κ
  · subst h; simp
  · simp [Function.update_of_ne h]
theorem cells_update_t0 (x y : List Sym) (z : M.K → List Sym) (v : List Sym) :
    Function.update (fun i => tp (pick M x y z i)) (t0 M) (tp v) =
      fun i => tp (pick M v y z i) := by
  rw [← pick_update_t0 M x y z v]
  funext i
  by_cases h : i = t0 M
  · subst h; simp
  · simp [Function.update_of_ne h]
theorem cells_update_t1 (x y : List Sym) (z : M.K → List Sym) (v : List Sym) :
    Function.update (fun i => tp (pick M x y z i)) (t1 M) (tp v) =
      fun i => tp (pick M x v z i) := by
  rw [← pick_update_t1 M x y z v]
  funext i
  by_cases h : i = t1 M
  · subst h; simp
  · simp [Function.update_of_ne h]
def inW (s : List Bool) : List Sym := s.map bs ++ [4]
def simC (s : List Bool) (st : Q M) (w : List Bool) (S : M.K → List Bool) : (P M).Cfg :=
  mk M st (inW s) (w.map bs) (fun κ => sw (S κ)) 0 (w.length + 1) (fun κ => (S κ).length)
@[simp] theorem simC_state (s : List Bool) (st : Q M) (w : List Bool) (S : M.K → List Bool) :
    (simC M s st w S).state = st := rfl
@[simp] theorem mk_state' (st : Q M) (inW outW : List Sym) (stk : M.K → List Sym) (inH outH : ℕ)
    (stH : M.K → ℕ) : (mk M st inW outW stk inH outH stH).state = st := rfl
@[simp] theorem sw_nil : sw [] = [] := rfl
@[simp] theorem tp_zero (w : List Sym) : tp w 0 = 1 := rfl
@[simp] theorem dec_one : dec 1 = none := by decide
@[simp] theorem dec_zero : dec 0 = none := by decide
theorem tp_past (w : List Sym) : tp w (w.length + 1) = 0 := by
  simp [tp]
theorem rd_simC_tk (s : List Bool) (st : Q M) (w : List Bool) (S : M.K → List Bool) (κ : M.K) :
    rd M (simC M s st w S) (tk M κ) = tp (sw (S κ)) (S κ).length := by
  simp [rd, simC, mk]
theorem mem_sub {q q' : TM2.Stmt (fun _ : M.K => Bool) M.Label M.State} (hq : q ∈ Sset M)
    (h : q' ∈ TM2.stmts₁ q) : (sub M q').val = q' := sub_val M (sset_trans M hq h)
theorem step_simC_keep (s : List Bool) (w : List Bool) (S : M.K → List Bool) (st st' : Q M)
    (hI : intended M st (rd M (simC M s st w S)) = (st', keep M (rd M (simC M s st w S)))) :
    (P M).step (simC M s st w S) = simC M s st' w S := by
  rw [step_keep M _ hI]; rfl
def cost : TM2.Stmt (fun _ : M.K => Bool) M.Label M.State → ℕ
  | .push _ _ q => 2 + cost q
  | .peek _ _ q => 1 + cost q
  | .pop _ _ q => 1 + cost q
  | .load _ q => 1 + cost q
  | .branch _ q r => 1 + max (cost q) (cost r)
  | .goto _ => 1
  | .halt => 1
def tgt (s w : List Bool) (c : M.Cfg) : (P M).Cfg :=
  match c.l with
  | some l => simC M s (.exec (sub M (M.code l)) c.var) w c.stk
  | none => simC M s .copyOut w c.stk
theorem iter_succ (n : ℕ) (x : (P M).Cfg) : (P M).step^[n + 1] x = (P M).step^[n] ((P M).step x) :=
  Function.iterate_succ_apply _ _ _
theorem execA (s w : List Bool) : ∀ q : TM2.Stmt (fun _ : M.K => Bool) M.Label M.State,
    q ∈ Sset M → ∀ v S, ∃ n ≤ cost M q,
      (P M).step^[n] (simC M s (.exec (sub M q) v) w S) = tgt M s w (TM2.stepAux q v S) := by
  intro q
  induction q with
  | push κ f q ih =>
      intro hq v S
      have hq' : q ∈ Sset M := sset_trans M hq (by simp [TM2.stmts₁, TM2.stmts₁_self])
      obtain ⟨n, hn, hrun⟩ := ih hq' v (Function.update S κ (f v :: S κ))
      refine ⟨n + 2, by simp [cost]; omega, ?_⟩
      rw [show n + 2 = n + 1 + 1 from rfl, iter_succ, iter_succ]
      have h1 : (P M).step (simC M s (.exec (sub M (.push κ f q)) v) w S) =
          mk M (.pushB (sub M q) v κ (f v)) (inW s) (w.map bs) (fun κ => sw (S κ)) 0
            (w.length + 1) (Function.update (fun κ => (S κ).length) κ ((S κ).length + 1)) := by
        rw [step_upd1 M _ (tk M κ) (rd M (simC M s (.exec (sub M (.push κ f q)) v) w S) (tk M κ))
          .right]
        · apply cfg_eq M
          · rfl
          · apply fun_eq M
            · simp [Function.update_of_ne (tk_ne_t0 M κ).symm, simC, mk]
            · simp [Function.update_of_ne (tk_ne_t1 M κ).symm, simC, mk]
            · intro κ'
              by_cases h : κ' = κ
              · subst h; simp [simC, mk, rd]
              · simp [Function.update_of_ne (show tk M κ' ≠ tk M κ by rwa [Ne, tk_inj]), simC, mk]
          · apply fun_eq M
            · simp [Function.update_of_ne (tk_ne_t0 M κ).symm, simC, mk]
            · simp [Function.update_of_ne (tk_ne_t1 M κ).symm, simC, mk]
            · intro κ'
              by_cases h : κ' = κ
              · subst h; simp [simC, mk, mv]
              · simp [Function.update_of_ne (show tk M κ' ≠ tk M κ by rwa [Ne, tk_inj]), simC, mk,
                  Function.update_of_ne h]
        · simp [intended, sub_val M hq, sub_val M hq']
        · refine ⟨fun h => ⟨h, by simp⟩, fun h => h, fun h => absurd h (tk_ne_t0 M κ)⟩
      have h2 : (P M).step (mk M (.pushB (sub M q) v κ (f v)) (inW s) (w.map bs)
            (fun κ => sw (S κ)) 0 (w.length + 1)
            (Function.update (fun κ => (S κ).length) κ ((S κ).length + 1))) =
          simC M s (.exec (sub M q) v) w (Function.update S κ (f v :: S κ)) := by
        rw [step_upd1 M _ (tk M κ) (bs (f v)) .stay]
        · apply cfg_eq M
          · rfl
          · apply fun_eq M
            · simp [Function.update_of_ne (tk_ne_t0 M κ).symm, simC, mk]
            · simp [Function.update_of_ne (tk_ne_t1 M κ).symm, simC, mk]
            · intro κ'
              by_cases h : κ' = κ
              · subst h
                simp only [simC, mk, Function.update_self, pick_tk]
                rw [← sw_length, tp_append, ← sw_cons]
              · simp [Function.update_of_ne (show tk M κ' ≠ tk M κ by rwa [Ne, tk_inj]), simC, mk,
                  Function.update_of_ne h]
          · apply fun_eq M
            · simp [Function.update_of_ne (tk_ne_t0 M κ).symm, simC, mk]
            · simp [Function.update_of_ne (tk_ne_t1 M κ).symm, simC, mk]
            · intro κ'
              by_cases h : κ' = κ
              · subst h; simp [simC, mk, mv]
              · simp [Function.update_of_ne (show tk M κ' ≠ tk M κ by rwa [Ne, tk_inj]), simC, mk,
                  Function.update_of_ne h]
        · simp [intended, rd, mk]
        · refine ⟨fun h => ?_, fun _ => by simp, fun h => absurd h (tk_ne_t0 M κ)⟩
          simp [rd, mk] at h
          rw [← sw_length, tp_past] at h
          exact absurd h (by decide)
      rw [h1, h2]
      simpa [TM2.stepAux] using hrun
  | peek κ f q ih =>
      intro hq v S
      have hq' : q ∈ Sset M := sset_trans M hq (by simp [TM2.stmts₁, TM2.stmts₁_self])
      obtain ⟨n, hn, hrun⟩ := ih hq' (f v (S κ).head?) S
      refine ⟨n + 1, by simp [cost]; omega, ?_⟩
      rw [iter_succ, step_simC_keep M s w S _ (.exec (sub M q) (f v (S κ).head?))]
      · simpa [TM2.stepAux] using hrun
      · simp [intended, sub_val M hq, rd_simC_tk, read_stack]
  | pop κ f q ih =>
      intro hq v S
      have hq' : q ∈ Sset M := sset_trans M hq (by simp [TM2.stmts₁, TM2.stmts₁_self])
      obtain ⟨n, hn, hrun⟩ := ih hq' (f v (S κ).head?) (Function.update S κ (S κ).tail)
      refine ⟨n + 1, by simp [cost]; omega, ?_⟩
      rw [iter_succ]
      rcases hS : S κ with _ | ⟨b, l⟩
      · have hU : Function.update S κ [] = S := by
          rw [← hS]; exact Function.update_eq_self _ _
        rw [step_simC_keep M s w S _ (.exec (sub M q) (f v none))]
        · simpa [TM2.stepAux, hS, hU] using hrun
        · simp [intended, sub_val M hq, rd_simC_tk, hS]
      · rw [step_upd1 M _ (tk M κ) 0 .left]
        · rw [show (⟨Q.exec (sub M q) (f v (some b)), _, _⟩ : (P M).Cfg) =
              simC M s (.exec (sub M q) (f v (some b))) w (Function.update S κ l) from ?_]
          · simpa [TM2.stepAux, hS] using hrun
          · apply cfg_eq M
            · rfl
            · apply fun_eq M
              · simp [Function.update_of_ne (tk_ne_t0 M κ).symm, simC, mk]
              · simp [Function.update_of_ne (tk_ne_t1 M κ).symm, simC, mk]
              · intro κ'
                by_cases h : κ' = κ
                · subst h
                  simp only [simC, mk, Function.update_self, pick_tk, hS, sw_cons, List.length_cons]
                  rw [← sw_length, tp_pop]
                · simp [Function.update_of_ne (show tk M κ' ≠ tk M κ by rwa [Ne, tk_inj]), simC, mk,
                    Function.update_of_ne h]
            · apply fun_eq M
              · simp [Function.update_of_ne (tk_ne_t0 M κ).symm, simC, mk]
              · simp [Function.update_of_ne (tk_ne_t1 M κ).symm, simC, mk]
              · intro κ'
                by_cases h : κ' = κ
                · subst h; simp [simC, mk, mv, hS]
                · simp [Function.update_of_ne (show tk M κ' ≠ tk M κ by rwa [Ne, tk_inj]), simC, mk,
                    Function.update_of_ne h]
        · have hr : dec (rd M (simC M s (Q.exec (sub M (TM2.Stmt.pop κ f q)) v) w S) (tk M κ)) =
              some b := by rw [rd_simC_tk, read_stack, hS]; rfl
          simp [intended, sub_val M hq, hr]
        · refine ⟨fun h => ?_, fun _ => by decide, fun h => absurd h (tk_ne_t0 M κ)⟩
          rw [rd_simC_tk, read_stack_ne, hS] at h; simp at h
  | load g q ih =>
      intro hq v S
      have hq' : q ∈ Sset M := sset_trans M hq (by simp [TM2.stmts₁, TM2.stmts₁_self])
      obtain ⟨n, hn, hrun⟩ := ih hq' (g v) S
      refine ⟨n + 1, by simp [cost]; omega, ?_⟩
      rw [iter_succ, step_simC_keep M s w S _ (.exec (sub M q) (g v))]
      · simpa [TM2.stepAux] using hrun
      · simp [intended, sub_val M hq]
  | branch g q r ihq ihr =>
      intro hq v S
      have hq' : q ∈ Sset M := sset_trans M hq (by simp [TM2.stmts₁, TM2.stmts₁_self])
      have hr' : r ∈ Sset M := sset_trans M hq (by simp [TM2.stmts₁, TM2.stmts₁_self])
      cases hg : g v
      · obtain ⟨n, hn, hrun⟩ := ihr hr' v S
        refine ⟨n + 1, by simp [cost]; omega, ?_⟩
        rw [iter_succ, step_simC_keep M s w S _ (.exec (sub M r) v)]
        · simpa [TM2.stepAux, hg] using hrun
        · simp [intended, sub_val M hq, hg]
      · obtain ⟨n, hn, hrun⟩ := ihq hq' v S
        refine ⟨n + 1, by simp [cost]; omega, ?_⟩
        rw [iter_succ, step_simC_keep M s w S _ (.exec (sub M q) v)]
        · simpa [TM2.stepAux, hg] using hrun
        · simp [intended, sub_val M hq, hg]
  | goto g =>
      intro hq v S
      refine ⟨1, by simp [cost], ?_⟩
      rw [iter_succ, step_simC_keep M s w S _ (.exec (sub M (M.code (g v))) v)]
      · simp [TM2.stepAux, tgt]
      · simp [intended, sub_val M hq]
  | halt =>
      intro hq v S
      refine ⟨1, by simp [cost], ?_⟩
      rw [iter_succ, step_simC_keep M s w S _ .copyOut]
      · simp [TM2.stepAux, tgt]
      · simp [intended, sub_val M hq]
def Bnd : ℕ := ∑ l, cost M (M.code l)
theorem cost_le (l : M.Label) : cost M (M.code l) ≤ Bnd M :=
  Finset.single_le_sum (f := fun x => cost M (M.code x)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ l)
theorem iter_add (a b : ℕ) (x : (P M).Cfg) :
    (P M).step^[a + b] x = (P M).step^[b] ((P M).step^[a] x) := by
  rw [Nat.add_comm, Function.iterate_add_apply]
theorem traceB (s : List Bool) (u : List Bool) : ∀ (t : ℕ) (l : M.Label) (v : M.State)
    (S : M.K → List Bool), Trace M.step t ⟨some l, v, S⟩ (M.finalCfg u) →
    ∃ n ≤ t * Bnd M, (P M).step^[n] (simC M s (.exec (sub M (M.code l)) v) [] S) =
      simC M s .copyOut [] (M.finalCfg u).stk := by
  intro t
  induction t with
  | zero =>
      intro l v S h
      cases h
  | succ t ih =>
      intro l v S h
      cases h with
      | cons hs ht =>
        rename_i b
        have hb : b = TM2.stepAux (M.code l) v S := (Option.some.inj hs).symm
        obtain ⟨n1, hn1, hr1⟩ := execA M s [] (M.code l) (code_mem M l) v S
        rw [← hb] at hr1
        rcases b with ⟨l', v', S'⟩
        cases l' with
        | none =>
            cases t with
            | zero =>
                cases ht
                exact ⟨n1, by have := cost_le M l; nlinarith, by rw [hr1]; rfl⟩
            | succ t =>
                cases ht with
                | cons hs' _ => simp [Machine.step, TM2.step] at hs'
        | some l' =>
            obtain ⟨n2, hn2, hr2⟩ := ih l' v' S' ht
            refine ⟨n1 + n2, ?_, ?_⟩
            · have := cost_le M l; rw [Nat.succ_mul]; omega
            · rw [iter_add, hr1]; exact hr2
theorem copyOut_run (s : List Bool) : ∀ (l w : List Bool) (S : M.K → List Bool),
    S M.output = l → (P M).step^[l.length] (simC M s .copyOut w S) =
      simC M s .copyOut (w ++ l) (Function.update S M.output []) := by
  intro l
  induction l with
  | nil =>
      intro w S hS
      simp only [List.length_nil, Function.iterate_zero, id, List.append_nil]
      rw [← hS, Function.update_eq_self]
  | cons b l ih =>
      intro w S hS
      rw [List.length_cons, iter_succ]
      have h1 : (P M).step (simC M s .copyOut w S) =
          simC M s .copyOut (w ++ [b]) (Function.update S M.output l) := by
        have hr : dec (rd M (simC M s .copyOut w S) (tk M M.output)) = some b := by
          rw [rd_simC_tk, read_stack, hS]; rfl
        have hr' : rd M (simC M s .copyOut w S) (tk M M.output) = bs b := by
          rw [rd_simC_tk]; rw [hS, sw_cons, List.length_cons, ← sw_length, tp_read_len]
        rw [step_upd2 M _ (t1 M) (tk M M.output) (tk_ne_t1 M _) (bs b) 0 .right .left]
        · apply cfg_eq M
          · rfl
          · apply fun_eq M
            · simp [Function.update_of_ne (tk_ne_t0 M _).symm, Function.update_of_ne (t0_ne_t1 M),
                simC, mk]
            · simp only [Function.update_of_ne (tk_ne_t1 M _).symm, Function.update_self, simC, mk,
                pick_t1, List.map_append, List.map_cons, List.map_nil, List.length_append]
              rw [← List.length_map (f := bs), tp_append]
            · intro κ'
              by_cases h : κ' = M.output
              · subst h
                simp only [simC, mk, Function.update_self, pick_tk, hS, sw_cons, List.length_cons]
                rw [← sw_length, tp_pop]
              · simp [Function.update_of_ne (show tk M κ' ≠ tk M M.output by rwa [Ne, tk_inj]),
                  Function.update_of_ne (tk_ne_t1 M κ'), simC, mk, Function.update_of_ne h]
          · apply fun_eq M
            · simp [Function.update_of_ne (tk_ne_t0 M _).symm, Function.update_of_ne (t0_ne_t1 M),
                simC, mk]
            · simp [Function.update_of_ne (tk_ne_t1 M _).symm, simC, mk, mv]
            · intro κ'
              by_cases h : κ' = M.output
              · subst h; simp [simC, mk, mv, hS]
              · simp [Function.update_of_ne (show tk M κ' ≠ tk M M.output by rwa [Ne, tk_inj]),
                  Function.update_of_ne (tk_ne_t1 M κ'), simC, mk, Function.update_of_ne h]
        · simp [intended, hr, hr']
        · refine ⟨fun h => ?_, fun _ => by simp, fun h => absurd h.symm (t0_ne_t1 M)⟩
          simp [rd, simC, mk, tp_past] at h
          rw [← List.length_map (f := bs), tp_past] at h
          exact absurd h (by decide)
        · refine ⟨fun h => ?_, fun _ => by decide, fun h => absurd h (tk_ne_t0 M _)⟩
          rw [rd_simC_tk, read_stack_ne, hS] at h; simp at h
      rw [h1, ih (w ++ [b]) _ (by simp)]
      simp
theorem bitSym_eq (b : Bool) : (P M).bitSym b = bs b := by cases b <;> rfl
theorem init_eq (s : List Bool) :
    (P M).initCfg s [] = mk M .init (inW s) [] (fun _ => []) 0 0 (fun _ => 0) := by
  apply cfg_eq M
  · rfl
  · apply fun_eq M
    · have hb : (P M).bitSym = bs := funext (bitSym_eq M)
      simp only [IntMul.MultitapeTM.initCfg]
      rw [if_pos (show t0 M = (P M).inTape from rfl), tapeOf_eq]; simp [mk, inW, hb]
    · simp only [IntMul.MultitapeTM.initCfg]
      rw [if_neg (show t1 M ≠ (P M).inTape from (t0_ne_t1 M).symm), tapeOf_eq]; simp [mk]
    · intro κ
      simp only [IntMul.MultitapeTM.initCfg]
      rw [if_neg (show tk M κ ≠ (P M).inTape from tk_ne_t0 M κ), tapeOf_eq]; simp [mk]
  · apply fun_eq M
    · rfl
    · rfl
    · intro κ; rfl
theorem tp_inW (s : List Bool) (q : ℕ) (hq : q < s.length) : tp (inW s) (q + 1) = bs s[q] := by
  simp only [tp, inW]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hq)]
  simp [List.getElem?_eq_getElem hq]
theorem tp_inW_end (s : List Bool) : tp (inW s) (s.length + 1) = 4 := by
  simp [tp, inW]
def seekC (s : List Bool) (p : ℕ) : (P M).Cfg := mk M .seek (inW s) [] (fun _ => []) p 1 (fun _ => 0)
@[simp] theorem seekC_state (s : List Bool) (p : ℕ) : (seekC M s p).state = .seek := rfl
theorem init_step (s : List Bool) :
    (P M).step (mk M .init (inW s) [] (fun _ => []) 0 0 (fun _ => 0)) = seekC M s 1 := by
  rw [step_upd2 M _ (t0 M) (t1 M) (t0_ne_t1 M).symm
    (rd M (mk M .init (inW s) [] (fun _ => []) 0 0 (fun _ => 0)) (t0 M))
    (rd M (mk M .init (inW s) [] (fun _ => []) 0 0 (fun _ => 0)) (t1 M)) .right .right]
  · apply cfg_eq M
    · rfl
    · apply fun_eq M
      · simp [Function.update_of_ne (t0_ne_t1 M), rd, mk, seekC]
      · simp [rd, mk, seekC]
      · intro κ; simp [Function.update_of_ne (tk_ne_t0 M κ), Function.update_of_ne (tk_ne_t1 M κ),
          mk, seekC]
    · apply fun_eq M
      · simp [Function.update_of_ne (t0_ne_t1 M), mk, seekC, mv]
      · simp [mk, seekC, mv]
      · intro κ; simp [Function.update_of_ne (tk_ne_t0 M κ), Function.update_of_ne (tk_ne_t1 M κ),
          mk, seekC]
  · simp [intended]
  · refine ⟨fun h => ⟨h, by simp⟩, fun h => h, fun _ => rfl⟩
  · refine ⟨fun h => ⟨h, by simp⟩, fun h => h, fun h => absurd h.symm (t0_ne_t1 M)⟩
theorem seek_step (s : List Bool) (p : ℕ) (hp1 : 1 ≤ p) (hp : p ≤ s.length) :
    (P M).step (seekC M s p) = seekC M s (p + 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hr : rd M (seekC M s (q + 1)) (t0 M) = bs s[q] := by
    simp only [rd, seekC, mk, pick_t0]; exact tp_inW s q (by omega)
  rw [step_upd1 M _ (t0 M) (bs s[q]) .right]
  · apply cfg_eq M
    · rfl
    · apply fun_eq M
      · simp only [Function.update_self]; rw [← hr]; simp [rd, seekC, mk]
      · simp [Function.update_of_ne (t0_ne_t1 M).symm, seekC, mk]
      · intro κ; simp [Function.update_of_ne (tk_ne_t0 M κ), seekC, mk]
    · apply fun_eq M
      · simp [seekC, mk, mv]
      · simp [Function.update_of_ne (t0_ne_t1 M).symm, seekC, mk]
      · intro κ; simp [Function.update_of_ne (tk_ne_t0 M κ), seekC, mk]
  · have : bs s[q] ≠ 4 := bs_ne_four _
    simp [intended, hr, this]
  · rw [hr]; exact ⟨fun h => absurd h (bs_ne_one _), fun _ => bs_ne_one _, fun _ => rfl⟩
theorem seek_run (s : List Bool) : ∀ m p, 1 ≤ p → p + m ≤ s.length + 1 →
    (P M).step^[m] (seekC M s p) = seekC M s (p + m) := by
  intro m
  induction m with
  | zero => intro p _ _; rfl
  | succ m ih =>
      intro p h1 h2
      rw [iter_succ, seek_step M s p h1 (by omega), ih (p + 1) (by omega) (by omega)]
      congr 1; omega
def copyC (s : List Bool) (j : ℕ) : (P M).Cfg :=
  mk M .copy (inW s) [] (Function.update (fun _ => []) M.input (sw (s.drop (s.length - j))))
    (s.length - j) 1 (Function.update (fun _ => 0) M.input (j + 1))
@[simp] theorem copyC_state (s : List Bool) (j : ℕ) : (copyC M s j).state = .copy := rfl
theorem seek_end (s : List Bool) : (P M).step (seekC M s (s.length + 1)) = copyC M s 0 := by
  have hr : rd M (seekC M s (s.length + 1)) (t0 M) = 4 := by
    simp only [rd, seekC, mk, pick_t0]; exact tp_inW_end s
  rw [step_upd2 M _ (t0 M) (tk M M.input) (tk_ne_t0 M _) 4
    (rd M (seekC M s (s.length + 1)) (tk M M.input)) .left .right]
  · apply cfg_eq M
    · rfl
    · apply fun_eq M
      · simp only [Function.update_of_ne (tk_ne_t0 M _).symm, Function.update_self]
        rw [← hr]; simp [rd, seekC, mk, copyC]
      · simp [Function.update_of_ne (tk_ne_t1 M _).symm, Function.update_of_ne (t0_ne_t1 M).symm,
          seekC, mk, copyC]
      · intro κ
        by_cases h : κ = M.input
        · subst h; simp [rd, seekC, mk, copyC]
        · simp [Function.update_of_ne (show tk M κ ≠ tk M M.input by rwa [Ne, tk_inj]),
            Function.update_of_ne (tk_ne_t0 M κ), seekC, mk, copyC, Function.update_of_ne h]
    · apply fun_eq M
      · simp [Function.update_of_ne (tk_ne_t0 M _).symm, seekC, mk, copyC, mv]
      · simp [Function.update_of_ne (tk_ne_t1 M _).symm, Function.update_of_ne (t0_ne_t1 M).symm,
          seekC, mk, copyC]
      · intro κ
        by_cases h : κ = M.input
        · subst h; simp [seekC, mk, copyC, mv]
        · simp [Function.update_of_ne (show tk M κ ≠ tk M M.input by rwa [Ne, tk_inj]),
            Function.update_of_ne (tk_ne_t0 M κ), seekC, mk, copyC, Function.update_of_ne h]
  · simp [intended, hr]
  · rw [hr]; exact ⟨fun h => absurd h (by decide), fun _ => by decide, fun _ => rfl⟩
  · have : rd M (seekC M s (s.length + 1)) (tk M M.input) = 1 := by simp [rd, seekC, mk]
    rw [this]; exact ⟨fun _ => ⟨rfl, by simp⟩, fun h => h, fun h => absurd h (tk_ne_t0 M _)⟩
theorem copy_step (s : List Bool) (j : ℕ) (hj : j < s.length) :
    (P M).step (copyC M s j) = copyC M s (j + 1) := by
  set n := s.length with hn
  obtain ⟨q, hq⟩ : ∃ q, n - j = q + 1 := ⟨n - j - 1, by omega⟩
  have hq' : q < s.length := by omega
  have hr : rd M (copyC M s j) (t0 M) = bs s[q] := by
    simp only [rd, copyC, mk, pick_t0]; rw [hq]; exact tp_inW s q hq'
  have hdrop : s.drop q = s[q] :: s.drop (n - j) := by
    rw [hq]; exact List.drop_eq_getElem_cons hq'
  have hlen : (sw (s.drop (n - j))).length = j := by rw [sw_length, List.length_drop]; omega
  rw [step_upd2 M _ (t0 M) (tk M M.input) (tk_ne_t0 M _) (bs s[q]) (bs s[q]) .left .right]
  · apply cfg_eq M
    · rfl
    · apply fun_eq M
      · simp only [Function.update_of_ne (tk_ne_t0 M _).symm, Function.update_self]
        rw [← hr]; simp [rd, copyC, mk]
      · simp [Function.update_of_ne (tk_ne_t1 M _).symm, Function.update_of_ne (t0_ne_t1 M).symm,
          copyC, mk]
      · intro κ
        by_cases h : κ = M.input
        · subst h
          simp only [copyC, mk, Function.update_self, pick_tk]
          have ha := tp_append (sw (s.drop (n - j))) (bs s[q])
          rw [hlen] at ha
          rw [← hn, ha, show n - (j + 1) = q by omega, hdrop, sw_cons]
        · simp [Function.update_of_ne (show tk M κ ≠ tk M M.input by rwa [Ne, tk_inj]),
            Function.update_of_ne (tk_ne_t0 M κ), copyC, mk, Function.update_of_ne h]
    · apply fun_eq M
      · simp [Function.update_of_ne (tk_ne_t0 M _).symm, copyC, mk, mv]; omega
      · simp [Function.update_of_ne (tk_ne_t1 M _).symm, Function.update_of_ne (t0_ne_t1 M).symm,
          copyC, mk]
      · intro κ
        by_cases h : κ = M.input
        · subst h; simp [copyC, mk, mv]
        · simp [Function.update_of_ne (show tk M κ ≠ tk M M.input by rwa [Ne, tk_inj]),
            Function.update_of_ne (tk_ne_t0 M κ), copyC, mk, Function.update_of_ne h]
  · have : bs s[q] ≠ 1 := bs_ne_one _
    simp [intended, hr, this]
  · rw [hr]; exact ⟨fun h => absurd h (bs_ne_one _), fun _ => bs_ne_one _, fun _ => rfl⟩
  · have : rd M (copyC M s j) (tk M M.input) = 0 := by
      have ha := tp_past (sw (s.drop (n - j)))
      rw [hlen] at ha
      simp only [rd, copyC, mk, pick_tk, Function.update_self]; rw [← hn, ha]
    rw [this]; exact ⟨fun h => absurd h (by decide), fun _ => bs_ne_one _,
      fun h => absurd h (tk_ne_t0 M _)⟩
theorem copy_run (s : List Bool) : ∀ m, m ≤ s.length →
    (P M).step^[m] (copyC M s 0) = copyC M s m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
      intro h
      rw [Function.iterate_succ_apply', ih (by omega), copy_step M s m (by omega)]
theorem copy_end (s : List Bool) :
    (P M).step (copyC M s s.length) =
      simC M s (.exec (sub M (M.code M.main)) M.initial) [] (M.initialCfg s).stk := by
  have hr : rd M (copyC M s s.length) (t0 M) = 1 := by simp [rd, copyC, mk]
  have hlen : (sw s).length = s.length := sw_length s
  rw [step_upd1 M _ (tk M M.input) (rd M (copyC M s s.length) (tk M M.input)) .left]
  · apply cfg_eq M
    · rfl
    · apply fun_eq M
      · simp [Function.update_of_ne (tk_ne_t0 M _).symm, copyC, mk, simC, inW]
      · simp [Function.update_of_ne (tk_ne_t1 M _).symm, copyC, mk, simC]
      · intro κ
        by_cases h : κ = M.input
        · subst h; simp [rd, copyC, mk, simC, Machine.initialCfg]
        · simp [Function.update_of_ne (show tk M κ ≠ tk M M.input by rwa [Ne, tk_inj]),
            copyC, mk, simC, Function.update_of_ne h, Machine.initialCfg, h]
    · apply fun_eq M
      · simp [Function.update_of_ne (tk_ne_t0 M _).symm, copyC, mk, simC]
      · simp [Function.update_of_ne (tk_ne_t1 M _).symm, copyC, mk, simC]
      · intro κ
        by_cases h : κ = M.input
        · subst h; simp [copyC, mk, mv, simC, Machine.initialCfg]
        · simp [Function.update_of_ne (show tk M κ ≠ tk M M.input by rwa [Ne, tk_inj]),
            copyC, mk, simC, Function.update_of_ne h, Machine.initialCfg, h]
  · simp [intended, hr]
  · have : rd M (copyC M s s.length) (tk M M.input) = 0 := by
      have ha := tp_past (sw s)
      rw [hlen] at ha
      simp only [rd, copyC, mk, pick_tk, Function.update_self, Nat.sub_self, List.drop_zero]
      rw [ha]
    rw [this]; exact ⟨fun h => absurd h (by decide), fun _ => by decide,
      fun h => absurd h (tk_ne_t0 M _)⟩
theorem halt_step (s w : List Bool) (S : M.K → List Bool) (hS : S M.output = []) :
    (P M).step (simC M s .copyOut w S) = simC M s .halt w S := by
  apply step_simC_keep
  have : dec (rd M (simC M s .copyOut w S) (tk M M.output)) = none := by
    rw [rd_simC_tk, read_stack, hS]; rfl
  simp [intended, this]
theorem load_run (s : List Bool) :
    (P M).step^[2 * s.length + 3] ((P M).initCfg s []) =
      simC M s (.exec (sub M (M.code M.main)) M.initial) [] (M.initialCfg s).stk := by
  have e1 : (P M).step^[1] ((P M).initCfg s []) = seekC M s 1 := by
    rw [init_eq]; exact init_step M s
  have e2 : (P M).step^[s.length] (seekC M s 1) = seekC M s (s.length + 1) := by
    rw [seek_run M s s.length 1 (le_refl 1) (by omega), Nat.add_comm]
  have e3 : (P M).step^[1] (seekC M s (s.length + 1)) = copyC M s 0 := seek_end M s
  have e4 : (P M).step^[s.length] (copyC M s 0) = copyC M s s.length := copy_run M s _ le_rfl
  have e5 : (P M).step^[1] (copyC M s s.length) = _ := copy_end M s
  rw [show 2 * s.length + 3 = 1 + s.length + 1 + s.length + 1 by ring, iter_add, iter_add,
    iter_add, iter_add, e1, e2, e3, e4, e5]
theorem simulation : ∃ (Pm : IntMul.MultitapeTM) (c : ℕ), ∀ (s u : List Bool) (t : ℕ),
    Trace M.step t (M.initialCfg s) (M.finalCfg u) →
      ComputesWithin Pm s u (c * (t + s.length + 1)) := by
  refine ⟨P M, Bnd M + M.growth + 4, fun s u t htr => ?_⟩
  have hvol := M.trace_volume htr
  simp only [Machine.initial_volume, Machine.final_volume] at hvol
  obtain ⟨n1, hn1, hr1⟩ := traceB M s u t M.main M.initial (M.initialCfg s).stk htr
  have hout : (M.finalCfg u).stk M.output = u := by simp [Machine.finalCfg]
  have hcp := copyOut_run M s u [] (M.finalCfg u).stk hout
  have hS : (Function.update (M.finalCfg u).stk M.output []) M.output = [] := by simp
  refine ⟨2 * s.length + 3 + n1 + u.length + 1, ?_, ?_⟩
  · have h1 : n1 + u.length ≤ t * (Bnd M + M.growth) + s.length := by
      rw [Nat.mul_add]; omega
    nlinarith
  · have hrun : (P M).step^[2 * s.length + 3 + n1 + u.length + 1] ((P M).initCfg s []) =
        simC M s .halt u (Function.update (M.finalCfg u).stk M.output []) := by
      rw [iter_add, iter_add, iter_add, load_run, hr1, hcp, iter_succ, Function.iterate_zero, id,
        halt_step M s _ _ hS]
      simp
    refine ⟨?_, ?_⟩
    · rw [hrun]; rfl
    · rw [hrun]
      have hb : (P M).bitSym = bs := funext (bitSym_eq M)
      show tp (pick M _ _ _ (t1 M)) = (P M).tapeOf _
      rw [tapeOf_eq, pick_t1, hb]
end FourBlockIP350.Main.BridgeSim
end
open OAI.MetricKMedian.Binary in
theorem solution (M : Machine) :
    ∃ (P : IntMul.MultitapeTM) (c : ℕ), ∀ (s u : List Bool) (t : ℕ),
      Trace M.step t (M.initialCfg s) (M.finalCfg u) →
        FourBlockIP350.Main.ComputesWithin P s u (c * (t + s.length + 1)) :=
  FourBlockIP350.Main.BridgeSim.simulation M
