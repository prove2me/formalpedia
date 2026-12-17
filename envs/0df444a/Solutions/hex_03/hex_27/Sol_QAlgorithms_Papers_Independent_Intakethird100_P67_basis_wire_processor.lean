-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P67.basis_wire_processor
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T19:14:00.324825+00:00
-- url     : https://prove2.me/submissions/d5252425-7c74-45d0-8ba8-93a5f43fdf32

import Definitions.hex_c6.hex_01.Def_QAlgorithms_Papers_Independent_Intakethird100_P67
open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P67 Matrix
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator Kronecker InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1600000
namespace Processor
variable {n T L N r : ℕ}
abbrev Q := Qubits
abbrev M (X : Type) := Matrix X X ℂ
abbrev W (n T L : ℕ) := (Fin n ⊕ (Fin (L+1) × Fin n)) ⊕ (Fin T ⊕ Bool)
abbrev Layout (n T L N : ℕ) := W n T L ≃ Fin N
abbrev Tape (n L : ℕ) := Fin L → Q n
abbrev Work (n T r : ℕ) := Q T × Q n ≃ Q r
abbrev D (n r : ℕ) := Q n × Q r
abbrev Rest (n L r : ℕ) := Q r × Tape n L × Bool × Bool
abbrev X (n L r : ℕ) := Q n × Rest n L r
variable (q : Layout n T L N) (w : Work n T r)

-- Decode the arbitrary wire numbering into system, work, tape and helper coordinates.
def sys (i : Fin n) : Fin N := q (.inl (.inl i))
def reg (j : Fin (L+1)) (i : Fin n) : Fin N := q (.inl (.inr (j,i)))
def hist (j : Fin T) : Fin N := q (.inr (.inl j))
def aux (b : Bool) : Fin N := q (.inr (.inr b))
def word (x : D n r) (t : Tape n L) (b d : Bool) (z : W n T L) : Bool :=
  match z with
  | .inl (.inl i) => x.1 i
  | .inl (.inr (j,i)) => Fin.cons (α:=fun _ => Q n) (w.symm x.2).2 t j i
  | .inr (.inl j) => (w.symm x.2).1 j
  | .inr (.inr h) => if h then d else b
def enc (x : D n r) (t : Tape n L) (b d : Bool) : Q N :=
  fun i => word w x t b d (q.symm i)
@[simp] lemma enc_sys (x : D n r) (t : Tape n L) (b d : Bool) (i : Fin n) :
    enc q w x t b d (sys q i) = x.1 i := by simp [enc,sys,word]
@[simp] lemma enc_reg (x : D n r) (t : Tape n L) (b d : Bool) (i : Fin n) :
    enc q w x t b d (reg q 0 i) = (w.symm x.2).2 i := by simp [enc,reg,word]
@[simp] lemma enc_ref (x : D n r) (t : Tape n L) (b d : Bool) (j : Fin L) (i : Fin n) :
    enc q w x t b d (reg q j.succ i) = t j i := by simp [enc,reg,word]
@[simp] lemma enc_hist (x : D n r) (t : Tape n L) (b d : Bool) (j : Fin T) :
    enc q w x t b d (hist q j) = (w.symm x.2).1 j := by simp [enc,hist,word]
@[simp] lemma enc_aux (x : D n r) (t : Tape n L) (b d h : Bool) :
    enc q w x t b d (aux q h) = if h then d else b := by simp [enc,aux,word]
def dec (y : Q N) : X n L r :=
  (y ∘ sys q,w (y ∘ hist q,y ∘ reg q 0),fun j => y ∘ reg q j.succ,y (aux q false),y (aux q true))
lemma decode (x : D n r) (t : Tape n L) (b d : Bool) :
    dec q w (enc q w x t b d) = (x.1,x.2,t,b,d) := by
  simp [dec,Function.comp_def]
def coord : X n L r ≃ Q N where
  toFun z := enc q w (z.1,z.2.1) z.2.2.1 z.2.2.2.1 z.2.2.2.2
  invFun := dec q w
  left_inv z := decode q w _ _ _ _
  right_inv y := by
    funext i
    obtain ⟨z,rfl⟩ := q.surjective i
    rcases z with ((i|⟨j,i⟩)|(j|b))
    · simp [enc,word,dec,sys]
    · cases j using Fin.cases <;> simp [enc,word,dec,reg]
    · simp [enc,word,dec,hist]
    cases b <;> simp [enc,word,dec,aux]
lemma cover (y : Q N) : ∃ x t b d, y = enc q w x t b d := by
  obtain ⟨⟨a,u,t,b,d⟩,rfl⟩ := (coord q w).surjective y
  exact ⟨(a,u),t,b,d,rfl⟩

-- The first helper is in the minus state and the second stays at one.
def amp (b : Bool) : ℂ := QAlgorithms.hadamard b true
lemma neg_amp (b : Bool) : amp (!b) = -amp b := by cases b <;> simp [amp,QAlgorithms.hadamard]
lemma amp_norm : ∑ b, star (amp b) * amp b = 1 := by
  have h : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simp [amp,QAlgorithms.hadamard,h]
  ring
def A (t : Tape n L) : Matrix (Q N) (D n r) ℂ :=
  Matrix.of fun y x =>
    let z := dec q w y
    if z.2.2.1 = t ∧ z.2.2.2.2 = true ∧ (z.1,z.2.1) = x then amp z.2.2.2.1 else 0
lemma entry (x y : D n r) (t u : Tape n L) (b d : Bool) :
    A q w t (enc q w x u b d) y =
    if u=t ∧ d=true ∧ x=y then amp b else 0 := by simp [A,decode]
lemma row {Y : Type} (x : D n r) (t u : Tape n L) (b d : Bool)
    (B : Matrix (D n r) Y ℂ) (y : Y) :
    (A q w t * B) (enc q w x u b d) y =
      if u=t ∧ d=true then amp b * B x y else 0 := by
  by_cases h : u=t ∧ d=true
  · obtain ⟨rfl,rfl⟩ := h
    simp [Matrix.mul_apply,entry]
  simp [Matrix.mul_apply,entry,← and_assoc,h]
lemma orth (t u : Tape n L) :
    (A q w t)ᴴ * A q w u = if t=u then 1 else 0 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [Matrix.mul_apply,← (coord q w).sum_comp]
  have he (z : X n L r) (v : Tape n L) (a : D n r) : A q w v (coord q w z) a =
      if z.2.2.1=v ∧ z.2.2.2.2=true ∧ (z.1,z.2.1)=a then amp z.2.2.2.1 else 0 := by
    exact entry q w _ _ _ _ _ _
  simp only [Fintype.sum_prod_type,conjTranspose_apply,he,Prod.mk.injEq,ite_and,
    apply_ite star,star_zero,ite_mul,zero_mul,mul_ite,mul_zero,Finset.sum_ite_irrel]
  have hh : conj (amp true) * amp true + conj (amp false) * amp false = 1 := by simpa using amp_norm
  by_cases h : t=u <;> by_cases e : i=k <;> by_cases f : j=l <;>
    simp [h,e,f,Matrix.one_apply,Finset.sum_ite_irrel,hh] <;> (intros; subst_vars; first | contradiction | exact Ne.symm f | exact Ne.symm e | exact Ne.symm h)
abbrev Op (N : ℕ) := ℕ × M (Q N)
def valid (n : ℕ) (g : Op N) : Prop :=
        (g.1 = 1 ∧ ∃ e : ElementaryGate N, g.2 = elementaryMatrix e) ∨
        (g.1 = 2*n+1 ∧ ∃ (θ : ℝ) (w : (Bool ⊕ (Fin n × Bool)) ↪ Fin N)
          (p : Qubits N → Qubits N),
          (∀ y, p y (w (.inl false)) = !(y (w (.inl false))) ∧
            p y (w (.inl true)) = y (w (.inl true)) ∧
            (∀ i b, p y (w (.inr (i,b))) = if y (w (.inl true)) then
              y (w (.inr (i,!b))) else y (w (.inr (i,b)))) ∧
            (∀ q, q ∉ Set.range w → p y q = y q)) ∧
          g.2 = (Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) •
            Matrix.of (fun x y => if x = p y then 1 else 0))
def ev (l : List (Op N)) := (l.map Prod.snd).foldl (fun V G => G * V) 1
def ok (n : ℕ) (l : List (Op N)) := (∀ g ∈ l, valid n g) ∧ ev l ∈ unitary _
lemma ev_app (l k : List (Op N)) : ev (l++k) = ev k * ev l := by
  have h (t : List (M (Q N))) (x : M (Q N)) :
      t.foldl (fun V G => G * V) x = t.foldl (fun V G => G * V) 1 * x := by
    induction t generalizing x with
    | nil => simp
    | cons g t ih => simp only [List.foldl_cons,mul_one]; rw [ih (g*x),ih g,mul_assoc]
  unfold ev
  rw [List.map_append,List.foldl_append,h]
lemma ok_app {l k : List (Op N)} (a : ok n l) (b : ok n k) : ok n (l++k) :=
  ⟨by simpa only [List.forall_mem_append] using And.intro a.1 b.1,by rw [ev_app]; exact mul_mem b.2 a.2⟩
lemma empty : ok n ([] : List (Op N)) := ⟨by simp,one_mem _⟩
@[simp] lemma ev_nil : ev ([] : List (Op N)) = 1 := rfl
@[simp] lemma ev_single (g : Op N) : ev [g] = g.2 := by simp [ev]
def one (j : Fin N) (U : Matrix.unitaryGroup Bool ℂ) : Op N := (1,elementaryMatrix (.one j U))
lemma one_action {Y : Type} (j : Fin N) (U : Matrix.unitaryGroup Bool ℂ)
    (B : Matrix (Q N) Y ℂ) (x : Q N) (y : Y) :
    ((one j U).2 * B) x y = ∑ b, U.val (x j) b * B (Function.update x j b) y := by
  have he (z : Q N) : (one j U).2 x z = ∑ b, if Function.update x j b = z then U.val (x j) b else 0 := by
    unfold one
    simp only [elementaryMatrix]
    by_cases h : ∀ l, l ≠ j → x l = z l
    · have e (b : Bool) : Function.update x j b = z ↔ b = z j := by
        constructor
        · intro he; simpa using congrFun he j
        rintro rfl
        funext l
        by_cases hl : l = j
        · subst l; simp
        simp [hl,h l hl]
      rw [if_pos h]
      simp [e]
    have e (b : Bool) : Function.update x j b ≠ z := by
      rintro rfl; exact h fun l hl => by simp [hl]
    rw [if_neg h]
    simp [e]
  rw [Matrix.mul_apply]
  simp_rw [he,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp
lemma ok_one (j : Fin N) (U : Matrix.unitaryGroup Bool ℂ) : ok n [one j U] := by
  refine ⟨?_,?_⟩
  · intro g h
    obtain rfl := List.mem_singleton.mp h
    exact .inl ⟨rfl,.one j U,rfl⟩
  rw [ev_single,Matrix.mem_unitaryGroup_iff',star_eq_conjTranspose]
  have ha : (one j U).2ᴴ = (one j (star U)).2 := by
    ext x y
    rw [Matrix.conjTranspose_apply]
    simp [one,elementaryMatrix,eq_comm,apply_ite (starRingEnd ℂ)]
  rw [ha]
  ext x y
  rw [one_action]
  have e (b : Bool) : (∀ l, l ≠ j → Function.update x j b l = y l) ↔ (∀ l, l ≠ j → x l = y l) := by
    constructor <;> intro h l hl <;> simpa [hl] using h l hl
  by_cases h : ∀ l, l ≠ j → x l = y l
  · have he : x = y ↔ x j = y j := ⟨fun a => by rw [a],fun a => funext fun l => by
      by_cases hl : l=j
      · rwa [hl]
      exact h l hl⟩
    simp only [one,elementaryMatrix,e,if_pos h,Function.update_self,Matrix.one_apply,he]
    exact congrArg (fun B : M Bool => B (x j) (y j)) U.property.1
  have ne : x ≠ y := by rintro rfl; simp at h
  simp only [one,elementaryMatrix,e,if_neg h,mul_zero,Finset.sum_const_zero,Matrix.one_apply,if_neg ne]
private lemma hadU : QAlgorithms.hadamard ∈ unitary (Matrix Bool Bool ℂ) := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
  have h : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ext i j
  cases i <;> cases j <;> simp [QAlgorithms.hadamard,Matrix.mul_apply,
    neg_mul,mul_neg,h]
  ring
def had : Matrix.unitaryGroup Bool ℂ := ⟨QAlgorithms.hadamard,hadU⟩
def put (x : D n r) (j : Fin T) (v : Bool) : D n r :=
  (x.1,w (Function.update (w.symm x.2).1 j v,(w.symm x.2).2))
lemma edit (x : D n r) (t : Tape n L) (b d : Bool) (j : Fin T) (v : Bool) :
    Function.update (enc q w x t b d) (hist q j) v = enc q w (put w x j v) t b d := by
  funext i
  obtain ⟨z,rfl⟩ := q.surjective i
  rcases z with ((i|⟨j,i⟩)|(j|h)) <;> simp [enc,word,hist,put,Function.update_apply]
lemma edit_aux (x : D n r) (t : Tape n L) (b d v : Bool) :
    Function.update (enc q w x t b d) (aux q false) v = enc q w x t v d := by
  funext i
  obtain ⟨z,rfl⟩ := q.surjective i
  rcases z with ((i|⟨j,i⟩)|(j|(_|_))) <;> simp [enc,word,aux]
-- The history bits already prepared carry minus amplitudes. All others are fixed at one.
def stage (l : List (Fin T)) (x : Q T) : ℂ :=
  if ∀ j, j ∉ l → x j = true then (l.map fun i => amp (x i)).prod else 0
lemma stage_step (l : List (Fin T)) (j : Fin T) (hj : j ∉ l) (x : Q T) :
    ∑ b, had.val (x j) b * stage l (Function.update x j b) = stage (j::l) x := by
  have e (b) : (∀ i, i ∉ l → Function.update x j b i = true) ↔
      b=true ∧ ∀ i, i ∉ j::l → x i = true := by
    constructor
    · intro h
      refine ⟨by simpa using h j hj,?_⟩
      intro i hi
      simp at hi
      simpa [hi.1] using h i hi.2
    rintro ⟨rfl,h⟩ i hi
    by_cases a : i = j
    · simp [a]
    simpa [a] using h i (by simp [hi,a])
  have f (b) : (l.map fun i => amp (Function.update x j b i)) = l.map fun i => amp (x i) := by
    apply List.map_congr_left
    intro i hi
    have ne : i ≠ j := by rintro rfl; contradiction
    simp [ne]
  simp only [stage,e,f,List.map_cons,List.prod_cons]
  simp [had,amp]
lemma stage_end (x : Q T) : stage (List.finRange T) x = minusRegister T x := by
  simp [stage,List.finRange, List.prod_ofFn,minusRegister,amp,QAlgorithms.hadamard]
def ports : (Fin n ⊕ (Fin (L+1) × Fin n)) ↪ Fin N :=
  ⟨fun p => q (.inl p),fun _ _ h => Sum.inl.inj (q.injective h)⟩
def ready (x : Q N) := ∀ i, i ∉ Set.range (ports q) → x i = true
open Classical in
def Z (t : Tape n L) : Matrix (Q N) (Q n × Q n) ℂ :=
  Matrix.of fun x y => if ready q x ∧ (fun i => x ∘ reg q i.succ) = t ∧
    (x ∘ sys q,x ∘ reg q 0) = y then 1 else 0
def H0 : Matrix (D n r) (Q n × Q n) ℂ :=
  Matrix.of fun x y => if (x.1,(w.symm x.2).2) = y then minusRegister T (w.symm x.2).1 else 0
lemma ready_enc (x : D n r) (t : Tape n L) (b d : Bool) :
    ready q (enc q w x t b d) ↔ (∀ j, (w.symm x.2).1 j = true) ∧ b=true ∧ d=true := by
  have off (y : Fin T ⊕ Bool) : q (.inr y) ∉ Set.range (ports q) := by
    rintro ⟨z,hz⟩
    exact Sum.inl_ne_inr (q.injective hz)
  constructor
  · intro h
    refine ⟨fun j => ?_,?_,?_⟩
    · simpa [enc,word] using h _ (off (.inl j))
    · simpa [enc,word] using h _ (off (.inr false))
    · simpa [enc,word] using h _ (off (.inr true))
  rintro ⟨h,rfl,rfl⟩ i hi
  obtain ⟨z,rfl⟩ := q.surjective i
  rcases z with z|(j|a)
  · exact False.elim (hi ⟨z,rfl⟩)
  · exact (enc_hist q w x t true true j).trans (h j)
  simp [enc,word]
def init (l : List (Fin T)) := [one (aux q false) had] ++
  l.reverse.map (fun j => one (hist q j) had)
lemma init_ok (l : List (Fin T)) : ok n (init q l) := by
  induction l with
  | nil => exact ok_one _ _
  | cons i l ih =>
    rw [show init q (i::l) = init q l ++ [one (hist q i) had] by simp [init]]
    exact ok_app ih (ok_one _ _)
lemma init_at (l : List (Fin T)) (hl : l.Nodup) (t u : Tape n L)
    (x : D n r) (b d : Bool) (y : Q n × Q n) :
    (ev (init q l) * Z q t) (enc q w x u b d) y =
      if u=t ∧ d=true ∧ (x.1,(w.symm x.2).2)=y then amp b * stage l (w.symm x.2).1 else 0 := by
  induction l generalizing x with
  | nil =>
    rw [show init q [] = [one (aux q false) had] by rfl,ev_single,one_action]
    simp only [edit_aux,Z,Matrix.of_apply,ready_enc,enc_aux,Function.comp_def,enc_ref,enc_reg,enc_sys]
    simp [stage,amp,had]
    split_ifs <;> grind
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [show init q (i::l) = init q l ++ [one (hist q i) had] by simp [init],
      ev_app,ev_single,Matrix.mul_assoc,one_action]
    simp only [edit,enc_hist,ih hl,put,Equiv.symm_apply_apply]
    rw [← stage_step l i hi]
    split <;> simp [mul_add,mul_left_comm]
lemma prep_action (t : Tape n L) :
    ev (init q (List.finRange T)) * Z q t = A q w t * H0 w := by
  ext z y
  obtain ⟨x,u,b,d,rfl⟩ := cover q w z
  rw [init_at _ _ _ (List.nodup_finRange _),row,stage_end]
  simp [H0,ite_and]

def ctrl : Option (Fin T) → Fin N
  | none => aux q true
  | some j => hist q j
def perm (j : Fin (L+1)) (c : Option (Fin T)) (y : Q N) : Q N := fun i =>
  match q.symm i with
  | .inl (.inl a) => if y (ctrl q c) then y (reg q j a) else y i
  | .inl (.inr (k,a)) => if k=j ∧ y (ctrl q c) then y (sys q a) else y i
  | .inr (.inr false) => !(y i)
  | _ => y i
def wires (j : Fin (L+1)) (c : Option (Fin T)) : (Bool ⊕ (Fin n × Bool)) ↪ Fin N where
  toFun
    | .inl false => aux q false
    | .inl true => ctrl q c
    | .inr (a,false) => sys q a
    | .inr (a,true) => reg q j a
  inj' := by
    rintro ((_ | _) | ⟨a,(_|_)⟩) ((_ | _) | ⟨b,(_|_)⟩) <;> cases c <;>
      simp [ctrl,aux,hist,sys,reg,q.injective.eq_iff]
lemma inv (j : Fin (L+1)) (c : Option (Fin T)) (y : Q N) :
    perm q j c (perm q j c y) = y := by
  have hc : perm q j c y (ctrl q c) = y (ctrl q c) := by
    cases c <;> simp [perm,ctrl,aux,hist]
  funext l
  obtain ⟨z,rfl⟩ := q.surjective l
  unfold perm at hc ⊢
  rcases z with ((a|⟨k,a⟩)|(i|(_|_))) <;> simp only [hc,q.symm_apply_apply] <;>
    cases h : y (ctrl q c) <;> simp [sys,reg]
  split <;> subst_vars <;> simp
def pm {Y : Type} [DecidableEq Y] (p : Y → Y) : M Y :=
  Matrix.of fun x y => if x=p y then 1 else 0
def rot {Y : Type} [DecidableEq Y] (θ : ℝ) (S : M Y) : M Y :=
  (Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • S
def pulse (j : Fin (L+1)) (c : Option (Fin T)) (θ : ℝ) : Op N :=
  (2*n+1,rot θ (pm (perm q j c)))
lemma pm_left {Y Z : Type} [Fintype Y] [DecidableEq Y] (f : Y → Y)
    (h : Function.Involutive f) (B : Matrix Y Z ℂ) (x : Y) (y : Z) :
    (pm f * B) x y = B (f x) y := by
  have e (z) : x=f z ↔ z=f x := ⟨fun a => by rw [a,h z],fun a => by rw [a,h x]⟩
  simp [pm,Matrix.mul_apply,e]
lemma rotU {Y : Type} [Fintype Y] [DecidableEq Y] (f : Y → Y)
    (h : Function.Involutive f) (θ : ℝ) : rot θ (pm f) ∈ unitary _ := by
  have hh : (pm f)ᴴ = pm f := by
    ext x y
    have e : y=f x ↔ x=f y := ⟨fun a => by rw [a,h x],fun a => by rw [a,h y]⟩
    simp only [pm,conjTranspose_apply,of_apply,e,apply_ite star,star_one,star_zero]
  have hp : pm f * pm f = 1 := by
    ext x y
    rw [pm_left f h]
    simp [pm,h.injective.eq_iff,Matrix.one_apply]
  rw [Matrix.mem_unitaryGroup_iff',star_eq_conjTranspose]
  simp only [rot,conjTranspose_add,conjTranspose_smul,hh,add_mul,mul_add,
    smul_mul_assoc,mul_smul_comm,hp,Matrix.one_mul,Matrix.mul_one,conjTranspose_one,
    star_mul',Complex.star_def,Complex.conj_ofReal,Complex.conj_I,neg_mul]
  match_scalars <;> ring_nf
  all_goals rw [Complex.I_sq]; linear_combination Complex.cos_sq_add_sin_sq (θ : ℂ)
lemma ok_pulse (j : Fin (L+1)) (c : Option (Fin T)) (θ : ℝ) :
    ok n [pulse q j c θ] := by
  refine ⟨?_,by rw [ev_single]; exact rotU _ (inv q j c) _⟩
  intro g hg
  obtain rfl := List.mem_singleton.mp hg
  refine Or.inr ⟨rfl,θ,wires q j c,perm q j c,?_,rfl⟩
  intro y
  refine ⟨by simp [wires,perm,aux],?_,?_,?_⟩
  · cases c <;> simp [wires,perm,ctrl,hist,aux]
  · intro i b
    cases b <;> simp [wires,perm,sys,reg]
  · intro i hi
    obtain ⟨z,rfl⟩ := q.surjective i
    rcases z with ((a|⟨k,a⟩)|(i|(_|_)))
    · exact False.elim (hi ⟨.inr (a,false),rfl⟩)
    · have h : k ≠ j := by rintro rfl; exact hi ⟨.inr (a,true),rfl⟩
      simp [perm,h]
    · simp [perm]
    · exact False.elim (hi ⟨.inl false,rfl⟩)
    simp [perm]
def flip (x : D n r) : D n r := ((w.symm x.2).2,w ((w.symm x.2).1,x.1))
def move (c : Q r → Bool) (x : D n r × Q n) :=
  if c x.1.2 then ((x.2,x.1.2),x.1.1) else x
def bit (j : Fin T) (y : Q r) := (w.symm y).1 j
lemma ref_perm (i : Fin L) (j : Fin T) (x : D n r) (t : Tape n L) (b : Bool) :
    let y := move (bit w j) (x,t i)
    perm q i.succ (some j) (enc q w x t b true) =
      enc q w y.1 (Function.update t i y.2) (!b) true := by
  intro y
  funext l
  obtain ⟨z,rfl⟩ := q.surjective l
  rcases z with ((a|⟨k,a⟩)|(k|(_|_)))
  all_goals try cases k using Fin.cases
  all_goals cases h : (w.symm x.2).1 j <;>
    simp [perm,ctrl,sys,reg,hist,enc,word,y,move,bit,h,Function.update_apply,ite_apply]
  intro e; exact False.elim (Fin.succ_ne_zero i e.symm)
lemma anchor_perm (x : D n r) (t : Tape n L) (b : Bool) :
    perm q 0 none (enc q w x t b true) = enc q w (flip w x) t (!b) true := by
  funext l
  obtain ⟨z,rfl⟩ := q.surjective l
  rcases z with ((a|⟨k,a⟩)|(k|(_|_))) <;>
    simp [perm,ctrl,aux,sys,reg,enc,word,flip]
  cases k using Fin.cases <;> simp
lemma col (x : D n r) (t : Tape n L) (z : Q N) :
    A q w t z x = ∑ b, if enc q w x t b true = z then amp b else 0 := by
  obtain ⟨y,u,a,d,rfl⟩ := cover q w z
  have e (b) : enc q w x t b true = enc q w y u a d ↔
      (x.1,x.2,t,b,true) = (y.1,y.2,u,a,d) := (coord q w).injective.eq_iff (a:=(x.1,x.2,t,b,true)) (b:=(y.1,y.2,u,a,d))
  rw [entry]
  by_cases h : y=x
  · subst y
    by_cases ht : u=t
    · subst u; cases d <;> simp [e]
    simp [e,ht,Ne.symm ht]
  have ne (b) : enc q w x t b true ≠ enc q w y u a d := by
    intro hh
    obtain ⟨h1,h2,_⟩ := Prod.mk.inj ((e b).mp hh) |>.imp_right Prod.mk.inj
    exact h (Prod.ext h1.symm h2.symm)
  simp [h,ne]
lemma perm_col (j : Fin (L+1)) (c : Option (Fin T)) (t u : Tape n L) (x y : D n r)
    (h : ∀ b, perm q j c (enc q w x t b true) = enc q w y u (!b) true) (z : Q N) :
    (pm (perm q j c) * A q w t) z x = - A q w u z y := by
  have e (b) : enc q w x t b true = perm q j c z ↔ enc q w y u (!b) true = z := by
    rw [← h]
    exact ⟨fun a => by rw [a,inv],fun a => by rw [← a,inv]⟩
  rw [pm_left _ (inv q j c),col,col]
  simp only [e,Fintype.sum_bool,Bool.not_true,Bool.not_false]
  have hn : amp true = -amp false := neg_amp false
  rw [hn]
  split_ifs <;> ring
-- Lift a matrix on the system, work and a single reference to a full tape column.
def actTape (i : Fin L) (t : Tape n L) (V : M (D n r × Q n)) :=
  ∑ b : Q n, A q w (Function.update t i b) *
    V.submatrix (fun x => (x,b)) (fun x => (x,t i))
lemma eval_pm (i : Fin L) (t : Tape n L) (f : D n r × Q n → D n r × Q n)
    (z : Q N) (x : D n r) :
    actTape q w i t (pm f) z x =
      A q w (Function.update t i (f (x,t i)).2) z (f (x,t i)).1 := by
  unfold actTape
  simp [Matrix.sum_apply,Matrix.mul_apply,pm,Prod.ext_iff,ite_and,Fintype.sum_prod_type]
lemma act_rot (i : Fin L) (t : Tape n L) (S : M (D n r × Q n)) (θ : ℝ) :
    actTape q w i t (rot θ S) =
      (Real.cos θ : ℂ) • A q w t + (Complex.I * Real.sin θ) • actTape q w i t S := by
  have h : actTape q w i t 1 = A q w t := by
    have hi : (1 : M (D n r × Q n)) = pm id := by ext; simp [pm,Matrix.one_apply]
    rw [hi]
    ext; rw [eval_pm]; simp
  have aux (a b : ℂ) (C E : M (D n r × Q n)) :
      actTape q w i t (a • C + b • E) =
        a • actTape q w i t C + b • actTape q w i t E := by
    simp only [actTape,submatrix_add,submatrix_smul,Pi.add_apply,Pi.smul_apply,
      Matrix.mul_add,Matrix.mul_smul,Finset.sum_add_distrib,Finset.smul_sum]
  rw [rot,aux,h]
lemma act_post (i : Fin L) (t : Tape n L) (V : M (D n r × Q n)) (B : M (D n r))
    (G : M (Q N)) (hg : ∀ t, G * A q w t = A q w t * B) :
    actTape q w i t ((B ⊗ₖ (1 : M (Q n))) * V) = G * actTape q w i t V := by
  have h (b : Q n) : ((B ⊗ₖ (1 : M (Q n))) * V).submatrix (fun x => (x,b)) (fun x => (x,t i)) =
      B * V.submatrix (fun x => (x,b)) (fun x => (x,t i)) := by
    ext; simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
  simp only [actTape,h,Matrix.mul_sum,← Matrix.mul_assoc,hg]

lemma pulse_action (i : Fin L) (j : Fin T) (θ : ℝ) (t : Tape n L) :
    (pulse q i.succ (some j) (-θ)).2 * A q w t =
      actTape q w i t (rot θ (pm (move (n:=n) (bit w j)))) := by
  rw [act_rot]
  ext z x
  have h := perm_col q w i.succ (some j) t _ x _ (ref_perm q w i j x t) z
  simp only [pulse,rot,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,h,eval_pm,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,
    mul_neg,neg_mul,neg_neg]
lemma anchor_action (t : Tape n L) :
    (pulse q 0 none (-(Real.pi/2))).2 * A q w t =
      Complex.I • (A q w t * pm (flip w)) := by
  ext z x
  have h := perm_col q w 0 none t _ x _ (anchor_perm q w x t) z
  simp only [pulse,rot,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,h,Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,
    Real.sin_pi_div_two,Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_zero,
    zero_mul,mul_neg,neg_mul,neg_neg,mul_one,zero_add]
  simp [Matrix.mul_apply,pm]
def phase : Matrix.unitaryGroup Bool ℂ :=
  ⟨Matrix.diagonal (fun b => if b then 1 else -1),by
    rw [Matrix.mem_unitaryGroup_iff',star_eq_conjTranspose]
    ext i j
    cases i <;> cases j <;> simp [Matrix.mul_diagonal]⟩
def F (c : Q r → Bool) : M (D n r) := Matrix.diagonal fun x => if c x.2 then 1 else -1
def logical (j : Fin T) : M (D n r) := Matrix.of fun x y =>
  ∑ b, if put w x j b = y then had.val ((w.symm x.2).1 j) b else 0
lemma had_action (j : Fin T) (t : Tape n L) :
    (one (hist q j) had).2 * A q w t = A q w t * logical w j := by
  ext z y
  obtain ⟨x,u,b,d,rfl⟩ := cover q w z
  rw [row,one_action]
  simp only [enc_hist,edit,entry,logical,of_apply]
  by_cases h : u=t ∧ d=true
  · obtain ⟨rfl,rfl⟩ := h
    simp [mul_add,mul_comm]
  simp [← and_assoc,h]
lemma phase_action (j : Fin T) (t : Tape n L) :
    (one (hist q j) phase).2 * A q w t = A q w t * F (n:=n) (bit w j) := by
  ext z y
  obtain ⟨x,u,b,d,rfl⟩ := cover q w z
  rw [row,one_action]
  have hp : put w x j ((w.symm x.2).1 j) = x := by simp [put]
  simp only [enc_hist,phase,Matrix.diagonal_apply,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,edit,hp,entry,F]
  unfold bit
  cases he : (w.symm x.2).1 j
  all_goals by_cases h : u=t ∧ d=true
  all_goals try simp [← and_assoc,h]
def re (x : (Q n × Q T) × Q n) : D n r := (x.1.1,w (x.1.2,x.2))
lemma logical_eq (j : Fin T) :
    (logical w j).submatrix (re w) (re w) =
      onAncilla ((1 : M (Q n)) ⊗ₖ QAlgorithms.hadamard) j ⊗ₖ (1 : M (Q n)) := by
  ext ⟨⟨i,x⟩,a⟩ ⟨⟨k,y⟩,b⟩
  have E (c : Bool) : Function.update x j c = y ↔ (∀ l, l ≠ j → x l = y l) ∧ c=y j := by
    constructor
    · rintro rfl; simp_all
    rintro ⟨h,rfl⟩
    funext l
    by_cases e : l=j
    · simp [e]
    simp [e,h l e]
  simp only [logical,submatrix_apply,of_apply,put,re,Equiv.symm_apply_apply,Prod.mk.injEq,
    w.injective.eq_iff,E,had,onAncilla,kroneckerMap_apply,Matrix.one_apply]
  by_cases h : ∀ l, l ≠ j → x l = y l <;> by_cases hi : i=k <;> by_cases ha : a=b <;>
    simp [h,hi,ha]
  cases hy : y j <;> simp
lemma flip_eq :
    (pm (flip w)).submatrix (re w) (re w) =
      (1 : M ((Q n × Q T) × Q n)).submatrix (fun x => ((x.2,x.1.2),x.1.1)) id := by
  ext ⟨⟨i,x⟩,a⟩ ⟨⟨k,y⟩,b⟩
  simp [pm,flip,re,Matrix.one_apply,w.injective.eq_iff]
  simp [and_comm,and_left_comm]
lemma inherited (B : M (D n r)) (G : M (Q N)) (t : Tape n L)
    (hu : G ∈ unitary _) (h : G * A q w t = A q w t * B) : B ∈ unitary _ := by
  have ha : (A q w t)ᴴ * A q w t = 1 := by simp [orth]
  have hx : (G * A q w t)ᴴ * (G * A q w t) = 1 := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Gᴴ,show Gᴴ * G = 1 from hu.1,
      Matrix.one_mul,ha]
  rw [h,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (A q w t)ᴴ,ha,Matrix.one_mul] at hx
  rw [Matrix.mem_unitaryGroup_iff',star_eq_conjTranspose]
  exact hx
def sc (θ : ℝ) : Matrix.unitaryGroup Bool ℂ :=
  ⟨rot θ 1,by
    have e : pm (id : Bool → Bool) = 1 := by ext; simp [pm,Matrix.one_apply]
    rw [← e]
    exact rotU id (fun _ => rfl) _⟩
def factor (θ : ℝ) : ℂ := Real.cos θ + Complex.I * Real.sin θ
def scaleGate (θ : ℝ) := one (aux q true) (sc θ)
lemma scale_act (θ : ℝ) {Y : Type} (B : Matrix (Q N) Y ℂ) :
    (scaleGate q θ).2 * B = factor θ • B := by
  ext x y
  unfold scaleGate
  rw [one_action]
  have h : (sc θ).val = factor θ • (1 : M Bool) := by rw [factor,add_smul]; rfl
  rw [h]
  simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,
    ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,Function.update_eq_self]
-- On the minus helper the negative half-pi pulse gives i times exchange.
-- The scalar i then supplies the inactive sign required at the block boundary.
def anchor := [pulse q 0 none (-(Real.pi/2)),scaleGate q (Real.pi/2)]
lemma anchor_ok : ok n (anchor q) := ok_app (ok_pulse q 0 none _) (ok_one _ _)
lemma anchor_post (t : Tape n L) :
    ev (anchor q) * A q w t = A q w t * (pm (flip w) * F (n:=n) (fun _ => false)) := by
  have h : F (n:=n) (r:=r) (fun _ => false) = -1 := by
    ext i j; by_cases he : i=j <;> simp [F,he]
  rw [show anchor q = [pulse q 0 none (-(Real.pi/2))] ++ [scaleGate q (Real.pi/2)] from rfl]
  rw [ev_app,ev_single,ev_single,Matrix.mul_assoc,scale_act,anchor_action,smul_smul,h]
  simp [factor,← pow_two,Complex.I_sq]
abbrev Cmd (T : ℕ) := Option (Fin T × Bool)
def control : Cmd T → Q r → Bool
  | none => fun _ => false
  | some (j,_) => bit w j
def post : Cmd T → M (D n r)
  | none => pm (flip w)
  | some (j,t) => if t then logical w j else 1
def last : Cmd T → List (Op N)
  | none => anchor q
  | some (j,t) => [one (hist q j) phase] ++ if t then [one (hist q j) had] else []
def first (i : Fin L) (θ : ℝ) : Cmd T → List (Op N)
  | none => [scaleGate q θ]
  | some (j,_) => [pulse q i.succ (some j) (-θ)]
lemma first_ok (i : Fin L) (θ : ℝ) (c : Cmd T) :
    ok n (first q i θ c) ∧ (first q i θ c).length = 1 := by
  rcases c with _|⟨j,b⟩
  · exact ⟨ok_one _ _,rfl⟩
  exact ⟨ok_pulse _ _ _ _,rfl⟩
lemma last_ok (c : Cmd T) : ok n (last q c) ∧ (last q c).length ≤ 2 := by
  rcases c with _|⟨j,(_|_)⟩
  · exact ⟨anchor_ok q,le_rfl⟩
  · exact ⟨ok_one _ _,by simp [last]⟩
  exact ⟨ok_app (ok_one _ _) (ok_one _ _),le_rfl⟩
lemma last_action (c : Cmd T) (t : Tape n L) :
    ev (last q c) * A q w t = A q w t * (post w c * F (n:=n) (control w c)) := by
  rcases c with _|⟨j,(_|_)⟩
  · exact anchor_post q w t
  · simp [last,post,control,phase_action]
  simp only [last,post,control,if_true,ev_app,ev_single,Matrix.mul_assoc,phase_action]
  rw [← Matrix.mul_assoc,had_action,Matrix.mul_assoc]
lemma first_action (i : Fin L) (θ : ℝ) (c : Cmd T) (t : Tape n L) :
    ev (first q i θ c) * A q w t =
    actTape q w i t (rot θ (pm (move (n:=n) (control w c)))) := by
  rcases c with _|⟨j,b⟩
  · have h : move (n:=n) (control w none) = id := by funext x; simp [move,control]
    rw [first,ev_single,scale_act,act_rot,h,factor,add_smul]
    have he : actTape q w i t (pm id) = A q w t := by ext; rw [eval_pm]; simp
    rw [he]
  rw [first,ev_single]
  exact pulse_action q w i j θ t

lemma postU (c : Cmd T) : post w c ∈ unitary _ := by
  rcases c with _|⟨j,(_|_)⟩
  · have hi : Function.Involutive (flip w) := by intro x; simp [flip]
    rw [post,Matrix.mem_unitaryGroup_iff',star_eq_conjTranspose]
    have hh : (pm (flip w))ᴴ = pm (flip w) := by
      ext x y
      have e : y=flip w x ↔ x=flip w y := ⟨fun a => by rw [a,hi x],fun a => by rw [a,hi y]⟩
      simp only [pm,conjTranspose_apply,of_apply,e,apply_ite star,star_one,star_zero]
    rw [hh]
    ext x y
    rw [pm_left _ hi]
    simp [pm,hi.injective.eq_iff,Matrix.one_apply]
  · exact one_mem _
  let q0 := Fintype.equivFin (W n T 0)
  have hu := (ok_one (n:=n) (hist q0 j) had).2
  rw [ev_single] at hu
  exact inherited q0 w _ _ default hu (had_action q0 w j _)
def tail (c : Cmd T) (h : Bool) := if h then last q c else []
def prog (m : ℕ) (cmd : ℕ → Cmd T) (i : ℕ) : List (Op N) :=
  if hi : i<L then first q ⟨i,hi⟩ (Real.pi/m) (cmd (i/m)) ++
    tail q (cmd (i/m)) (decide (i % m + 1 = m)) else []
lemma prog_ok (m : ℕ) (cmd : ℕ → Cmd T) (i : ℕ) :
    ok n (prog q m cmd i) ∧ (prog q m cmd i).length ≤ 3 := by
  unfold prog
  split
  · rename_i hi
    obtain ⟨h1,l1⟩ := first_ok q ⟨i,hi⟩ (Real.pi/m) (cmd (i/m))
    obtain ⟨h2,l2⟩ := last_ok q (cmd (i/m))
    unfold tail
    split
    · exact ⟨ok_app h1 h2,by rw [List.length_append,l1]; omega⟩
    · simpa [l1] using h1
  exact ⟨empty,by simp⟩
def B (m : ℕ) (cmd : ℕ → Cmd T) (i : ℕ) : M (D n r) :=
  if i % m + 1 = m then post w (cmd (i/m)) * F (n:=n) (control w (cmd (i/m))) else 1
def V (m : ℕ) (cmd : ℕ → Cmd T) (i : ℕ) :=
  (B w m cmd i ⊗ₖ (1 : M (Q n))) * rot (Real.pi/m) (pm (move (n:=n) (control w (cmd (i/m)))))
lemma prog_act (m : ℕ) (cmd : ℕ → Cmd T) (i : Fin L) (t : Tape n L) :
    ev (prog q m cmd i.val) * A q w t = actTape q w i t (V w m cmd i.val) := by
  unfold prog V
  rw [dif_pos i.isLt,ev_app,Matrix.mul_assoc,first_action]
  symm
  apply act_post
  intro u
  unfold tail B
  by_cases h : i.val % m + 1 = m
  · simpa only [h,decide_true,if_true] using last_action q w (cmd (i.val/m)) u
  simp [h]

-- With no system wires the output factor is a singleton. Absorb the virtual
-- program into the encoding by the adjoint of each successive prefix.
def useList (n : ℕ) (l : List (Op N)) := if n=0 then [] else l
lemma use_ok {l : List (Op N)} (h : ok n l) : ok n (useList n l) := by
  unfold useList; split
  · exact empty
  exact h
lemma use_len (l : List (Op N)) : (useList n l).length ≤ l.length := by
  unfold useList; split <;> simp
def adj (n : ℕ) (l : List (Op N)) : M (Q N) := if n=0 then (ev l)ᴴ else 1
lemma adjU {l : List (Op N)} (h : ok n l) : adj n l ∈ unitary _ := by
  unfold adj; split
  · rw [← star_eq_conjTranspose]
    exact ⟨by rw [star_star]; exact h.2.2,by rw [star_star]; exact h.2.1⟩
  exact one_mem _
def corr (m : ℕ) (cmd : ℕ → Cmd T) : ℕ → M (Q N)
  | 0 => adj n (init q (List.finRange T))
  | i+1 => corr m cmd i * adj n (prog q m cmd i)
lemma corrU (m : ℕ) (cmd : ℕ → Cmd T) (i : ℕ) : corr q m cmd i ∈ unitary _ := by
  induction i with
  | zero => exact adjU (init_ok _ _)
  | succ i ih => exact mul_mem ih (adjU (prog_ok q m cmd i).1)
lemma corr_id (m : ℕ) (cmd : ℕ → Cmd T) (i : ℕ) (h : n ≠ 0) : corr q m cmd i = 1 := by
  induction i with
  | zero => simp [corr,adj,h]
  | succ i ih => simp [corr,adj,h,ih]
def E (m : ℕ) (cmd : ℕ → Cmd T) (i : ℕ) (t : Tape n L) := corr q m cmd i * A q w t
lemma prepE (m : ℕ) (cmd : ℕ → Cmd T) (t : Tape n L) :
    ev (useList n (init q (List.finRange T))) * Z q t = E q w m cmd 0 t * H0 w := by
  unfold E
  rw [Matrix.mul_assoc,← prep_action,← Matrix.mul_assoc]
  by_cases h : n=0
  · simp only [useList,corr,adj,h,if_true,ev_nil]
    rw [show (ev (init q (List.finRange T)))ᴴ * ev (init q (List.finRange T)) = 1 from (init_ok _ _).2.1]
  simp [useList,h,corr_id q m cmd _ h]
lemma stepE (m : ℕ) (cmd : ℕ → Cmd T) (i : Fin L) (t : Tape n L) :
    ev (useList n (prog q m cmd i.val)) * E q w m cmd i.val t =
      ∑ b, E q w m cmd (i.val+1) (Function.update t i b) *
        (V w m cmd i.val).submatrix (fun x => (x,b)) (fun x => (x,t i)) := by
  have h : ev (useList n (prog q m cmd i.val)) * corr q m cmd i.val =
      corr q m cmd (i.val+1) * ev (prog q m cmd i.val) := by
    by_cases hz : n=0
    · rw [corr]
      simp only [adj,useList,hz,if_true,ev_nil,Matrix.one_mul,Matrix.mul_assoc]
      rw [show (ev (prog q m cmd i.val))ᴴ * ev (prog q m cmd i.val) = 1 from
        (prog_ok q m cmd i.val).1.2.1,Matrix.mul_one]
    simp [useList,hz,corr_id q m cmd _ hz]
  unfold E
  rw [← Matrix.mul_assoc,h,Matrix.mul_assoc,prog_act]
  simp only [actTape,Matrix.mul_sum,Matrix.mul_assoc]
lemma orthE (m : ℕ) (cmd : ℕ → Cmd T) (t u : Tape n L) :
    (E q w m cmd L t)ᴴ * E q w m cmd L u = if t=u then 1 else 0 := by
  unfold E
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (corr q m cmd L)ᴴ,
    show (corr q m cmd L)ᴴ * corr q m cmd L = 1 from (corrU q m cmd L).1,Matrix.one_mul,orth]
def workEquiv (T n : ℕ) : Work n T (T+n) :=
  Fintype.equivOfCardEq (by simp [Q,Qubits,pow_add])
def restEquiv (n L r : ℕ) : Q (r+n*L+2) ≃ Rest n L r :=
  Fintype.equivOfCardEq (by
    simp [Q,Qubits,Rest,Tape,pow_add,pow_mul]
    ring)
variable {s : ℕ} (a : Q s ≃ Rest n L r)
def out := (Equiv.prodCongr (Equiv.refl (Q n)) a).trans (coord q w)
lemma ports_out (x : Q n) (b : Q s) (l : Fin n) : out q w a (x,b) (sys q l) = x l :=
  enc_sys q w _ _ _ _ _
lemma off_out (x y : Q n) (b c : Q s) :
    (∀ i, i ∉ Set.range (sys q) → out q w a (x,b) i = out q w a (y,c) i) ↔ b=c := by
  have same (z : Q s) (i) (hi : i ∉ Set.range (sys q)) :
      out q w a (x,z) i = out q w a (y,z) i := by
    obtain ⟨v,rfl⟩ := q.surjective i
    rcases v with ((l|p)|h)
    · exact False.elim (hi ⟨l,rfl⟩)
    · simp [out,coord,enc,word]
    cases h <;> simp [out,coord,enc,word]
  constructor
  · intro h
    have eq : out q w a (x,b) = out q w a (x,c) := by
      funext i
      by_cases hi : i ∈ Set.range (sys q)
      · obtain ⟨l,rfl⟩ := hi; rw [ports_out,ports_out]
      exact (h i hi).trans (same c i hi).symm
    exact congrArg Prod.snd ((out q w a).injective eq)
  rintro rfl; exact same _
def R (m : ℕ) (cmd : ℕ → Cmd T) (t : Tape n L) :=
  (E q w m cmd L t).submatrix (fun b => out q w a (default,b)) (fun z => (default,z))
lemma output_row (m : ℕ) (cmd : ℕ → Cmd T) (t : Tape n L) (x y : Q n) (b : Q s) (z : Q r) :
    E q w m cmd L t (out q w a (x,b)) (y,z) =
      if x=y then R q w a m cmd t b z else 0 := by
  by_cases hn : n=0
  · have hu (i : Q n) : i = default := by
      funext j; have := j.isLt; omega
    rw [hu x,hu y,if_pos rfl]
    rfl
  simp only [R,E,corr_id q m cmd _ hn,Matrix.one_mul,submatrix_apply]
  obtain ⟨u,v,i,j,h⟩ : ∃ u v i j, a b = (u,v,i,j) := by
    rcases a b with ⟨u,v,i,j⟩; exact ⟨_,_,_,_,rfl⟩
  simp [out,coord,h,entry,ite_and]
  split_ifs <;> simp_all
lemma out_final (m : ℕ) (cmd : ℕ → Cmd T) (t : Tape n L) (x : Q n) :
    (E q w m cmd L t).submatrix (fun b => out q w a (x,b)) id =
      R q w a m cmd t * (1 : M (D n r)).submatrix (fun z => (x,z)) id := by
  ext b ⟨y,z⟩
  by_cases h : x=y <;> simp [output_row,Matrix.mul_apply,Matrix.one_apply,h]
lemma out_orth (m : ℕ) (cmd : ℕ → Cmd T) (t u : Tape n L) :
    (R q w a m cmd t)ᴴ * R q w a m cmd u = if t=u then 1 else 0 := by
  ext x y
  have h := congrArg (fun B : M (D n r) => B (default,x) (default,y)) (orthE q w m cmd t u)
  simp only [Matrix.mul_apply,← (out q w a).sum_comp
    (fun i => (E q w m cmd L t)ᴴ (default,x) i * E q w m cmd L u i (default,y))] at h
  by_cases e : t=u <;> simp [e,Fintype.sum_prod_type,output_row,apply_ite (starRingEnd ℂ),
    Finset.sum_ite_irrel,Matrix.one_apply] at h <;>
    simpa [e,Matrix.mul_apply,Matrix.one_apply] using h
lemma re_inj : Function.Injective (re w) := by
  rintro ⟨⟨i,x⟩,a⟩ ⟨⟨j,y⟩,b⟩ he
  simp [re,w.injective.eq_iff] at he
  simp [he]
end Processor
open Processor
theorem solution (n T L m N : ℕ) (hm : 1 ≤ m)
    (q : ((Fin n ⊕ (Fin (L+1) × Fin n)) ⊕ (Fin T ⊕ Bool)) ≃ Fin N)
    (cmd : ℕ → Option (Fin T × Bool)) :
      let p0 : (Fin n ⊕ (Fin (L+1) × Fin n)) ↪ Fin N :=
        ⟨fun p => q (.inl p),fun _ _ h => Sum.inl.inj (q.injective h)⟩
      let Op := ℕ × Matrix (Qubits N) (Qubits N) ℂ
      ∃ (start : List Op) (steps : ℕ → List Op),
      let plan := start ++ (List.range L).flatMap steps
      (∀ g ∈ plan,
        (g.1 = 1 ∧ ∃ e : ElementaryGate N, g.2 = elementaryMatrix e) ∨
        (g.1 = 2*n+1 ∧ ∃ (θ : ℝ) (w : (Bool ⊕ (Fin n × Bool)) ↪ Fin N)
          (p : Qubits N → Qubits N),
          (∀ y, p y (w (.inl false)) = !(y (w (.inl false))) ∧
            p y (w (.inl true)) = y (w (.inl true)) ∧
            (∀ i b, p y (w (.inr (i,b))) = if y (w (.inl true)) then
              y (w (.inr (i,!b))) else y (w (.inr (i,b)))) ∧
            (∀ q, q ∉ Set.range w → p y q = y q)) ∧
          g.2 = (Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) •
            Matrix.of (fun x y => if x = p y then 1 else 0))) ∧
      start.length ≤ T+1 ∧ (∀ i < L, (steps i).length ≤ 5) ∧
      (n = 0 → plan = []) ∧
      let prep := (start.map Prod.snd).foldl (fun V g => g * V) 1
      let G := fun i => ((steps i).map Prod.snd).foldl (fun V g => g * V) 1
      ∃ r : ℕ,
      let D := Qubits n × Qubits r
      ∃ (post : ℕ → Matrix D D ℂ)
        (c : ℕ → Qubits r → Bool),
      let θ := Real.pi / m
      let F0 := fun j => Matrix.diagonal (fun x : D => if c j x.2 then (1 : ℂ) else -1)
      let Swap := fun j => Matrix.of fun x y : D × Qubits n =>
        if x = (if c j y.1.2 then ((y.2,y.1.2),y.1.1) else y) then (1 : ℂ) else 0
      let B0 := fun i : ℕ => if i % m + 1 = m then post (i/m) * F0 (i/m) else 1
      let V := fun i => (B0 i ⊗ₖ (1 : Matrix (Qubits n) (Qubits n) ℂ)) *
        ((Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • Swap (i/m))
      (∀ j, post j ∈ unitary _) ∧
      let Tape := Fin L → Qubits n
      ∃ (w : Qubits T × Qubits n ≃ Qubits r)
        (A : ℕ → Tape → Matrix (Qubits N) D ℂ)
        (s : ℕ) (e : Qubits n × Qubits s ≃ Qubits N)
        (R : Tape → Matrix (Qubits s) (Qubits r) ℂ),
      let p := fun l => p0 (.inl l)
      let Z := fun t : Tape => Matrix.of fun (x : Qubits N) (y : Qubits n × Qubits n) =>
        if (∀ i, i ∉ Set.range p0 → x i = true) ∧
          (fun (i : Fin L) (j : Fin n) => x (p0 (.inr (i.succ,j)))) = t ∧
          ((fun j => x (p j)),(fun j => x (p0 (.inr (0,j))))) = y then (1:ℂ) else 0
      let H0 := Matrix.of fun (x : D) (y : Qubits n × Qubits n) =>
        if (x.1,(w.symm x.2).2) = y then minusRegister T (w.symm x.2).1 else 0
      let f := fun x : (Qubits n × Qubits T) × Qubits n => (x.1.1,w (x.1.2,x.2))
      let flip := fun x : (Qubits n × Qubits T) × Qubits n => ((x.2,x.1.2),x.1.1)
      let Id := (1 : Matrix (Qubits n) (Qubits n) ℂ)
      (∀ j, match cmd j with
        | none => (∀ y, c j y = false) ∧
            (post j).submatrix f f = (1 : Matrix ((Qubits n × Qubits T) × Qubits n)
              ((Qubits n × Qubits T) × Qubits n) ℂ).submatrix flip id
        | some (i,t) =>
            (∀ x y, c j (w (x,y)) = x i) ∧
            (post j).submatrix f f = (if t then
              onAncilla (Id ⊗ₖ QAlgorithms.hadamard) i ⊗ₖ Id else 1)) ∧
      (∀ t, prep * Z t = A 0 t * H0) ∧
      (∀ (i : Fin L) (t : Tape), G i.val * A i.val t =
        ∑ b : Qubits n, A (i.val+1) (Function.update t i b) *
          (V i.val).submatrix (fun x => (x,b)) (fun x => (x,t i))) ∧
      (∀ x a l, e (x,a) (p l) = x l) ∧
      (∀ x y a b, (∀ q, q ∉ Set.range p → e (x,a) q = e (y,b) q) ↔ a=b) ∧
      (∀ a b, (R a)ᴴ * R b = if a = b then 1 else 0) ∧
      (∀ d x, (A L d).submatrix (fun a => e (x,a)) id =
        R d * (1 : Matrix D D ℂ).submatrix (fun b => (x,b)) id) := by
  classical
  clear hm
  intro p0 Op
  let w := workEquiv T n
  let a := restEquiv n L (T+n)
  refine ⟨useList n (init q (List.finRange T)),fun i => useList n (prog q m cmd i),?_⟩
  intro plan
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with h|h
    · exact (use_ok (init_ok q _)).1 g h
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    exact (use_ok (prog_ok q m cmd i).1).1 g hi
  · apply (use_len _).trans
    simp [init]
  · intro i _
    exact (use_len _).trans ((prog_ok q m cmd i).2.trans (by decide))
  · intro hn
    simp [plan,useList,hn]
  intro prep G
  refine ⟨T+n,?_⟩
  intro D
  refine ⟨fun j => post w (cmd j),fun j => Processor.control w (cmd j),?_⟩
  intro θ F0 Swap B0 V
  refine ⟨fun j => postU w (cmd j),?_⟩
  intro Tape
  refine ⟨w,E q w m cmd,(T+n)+n*L+2,out q w a,R q w a m cmd,?_⟩
  intro p Z H0 f flip Id
  refine ⟨?_,?_,stepE q w m cmd,ports_out q w a,off_out q w a,
    out_orth q w a m cmd,out_final q w a m cmd⟩
  · intro j
    dsimp only
    rcases cmd j with _|⟨i,t⟩
    · exact ⟨fun _ => rfl,flip_eq w⟩
    refine ⟨by simp [Processor.control,bit],?_⟩
    cases t
    · exact submatrix_one _ (re_inj w)
    exact logical_eq w i
  intro t
  have hz : Z t = Processor.Z q t := by
    ext x y
    simp only [Z,Processor.Z,of_apply,ready,p,p0,ports,Function.comp_def,sys,reg]
    split
    · rename_i h; exact (if_pos h).symm
    · rename_i h; exact (if_neg h).symm
  rw [hz]
  exact prepE q w m cmd t
