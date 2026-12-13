-- Prove2me | Definitions.hex_48.hex_0d.Def_DSubmissionAdaptiveNativePairedWalshProduct
-- name    : DSubmissionAdaptiveNativePairedWalshProduct
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T21:40:53.166917+00:00
-- url     : https://prove2.me/theorems/480dd897-36d9-5a78-bf04-db73d788a033
-- title:
--   D module Submission.AdaptiveNative.PairedWalshProduct
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_98.hex_b8.Def_DSubmissionAdaptiveNativeAdaptiveLinearCover
import Definitions.hex_9c.hex_e2.Def_DSubmissionAdaptiveNativeMiddleLayer
import Definitions.hex_a5.hex_67.Def_DSubmissionReelMachinery

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Semantics of the packed paired Walsh product

The source is the paired query construction of OpenAI and the signed
product recovery formalized in verifier PR 223. Here the two halves
can contain all the packed columns. The argument uses the existing
binary Walsh conjugation and works on arbitrary complex rows.
-/

namespace AdaptiveDFT.PairedWalshProduct
open OAI.PowerSaving.Binary Matrix Finset
noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A]

abbrev Address (A : Type*) := Space (A ⊕ A)

def left (x : Address A) : Space A := fun i => x (.inl i)
def right (x : Address A) : Space A := fun i => x (.inr i)
def halves : Address A ≃ Space A × Space A where
  toFun x := (left x,right x)
  invFun p := Sum.elim p.1 p.2
  left_inv x := by funext j; cases j <;> rfl
  right_inv p := rfl

def swap (x : Address A) : Address A := Sum.elim (right x) (left x)
def phase (x : Address A) : F := dot (left x) (right x)

omit [DecidableEq A] in
theorem whole_dot (x y : Address A) :
    dot x y = dot (left x) (left y) + dot (right x) (right y) := by
  unfold dot
  exact Fintype.sum_sum_type ..

theorem paired_sum (u v : Space A) :
    (∑ p : Space A × Space A,
      sign (dot p.1 p.2+dot u p.1+dot v p.2)) =
        (2 : ℂ)^(Fintype.card A)*sign (dot u v) := by
  classical
  rw [Fintype.sum_prod_type]
  have h (a b : Space A) :
      sign (dot a b+dot u a+dot v b) = sign (dot u a) * AdaptiveLinearCover.chi b (a+v) := by
    rw [show dot a b+dot u a+dot v b = dot u a + dot b (a+v) by
      rw [dot_add_right,dot_symm b a,dot_symm b v]; ac_rfl,sign_add]
    rfl
  simp_rw [h,←Finset.mul_sum,AdaptiveLinearCover.orthogonal]
  have he (a : Space A) : a+v=0 ↔ a=v := by
    constructor
    · intro h
      calc a = a+(v+v) := by simp
           _ = v := by rw [←add_assoc,h,zero_add]
    · rintro rfl
      exact binary_cancel _
  simp only [he,mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,ite_true]
  have hcard : Fintype.card (Space A) = 2^(Fintype.card A) := by
    simp [Space,ZMod.card]
  rw [hcard,Nat.cast_pow,Nat.cast_ofNat,mul_comm]

theorem walI_entry {X : Type*} [Fintype X] (x y : Space X) :
    walI X x y = sign (dot x y)/(2:ℂ)^Fintype.card X := by
  simp [walI,littleH',dot,OAI.PowerSaving.Binary.sign_sum,prod_div_distrib]

/-- The signed conjugate of the full pairing phase is a swapped
Walsh kernel, normalized by the size of one half. -/
theorem phase_kernel (x y : Address A) :
    wrap (sign ∘ phase) y x =
      sign (dot (left y + left x) (right y + right x))/(2:ℂ)^Fintype.card A := by
  classical
  rw [wrap,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,wal_apply,walI_entry,Function.comp_apply]
  let u := left y+left x
  let v := right y+right x
  have h (z : Address A) :
      sign (dot y z) * sign (phase z) * sign (dot z x) =
        sign (dot (halves z).1 (halves z).2 + dot u (halves z).1 + dot v (halves z).2) := by
    rw [←sign_add,←sign_add]
    apply congrArg sign
    change _ = dot (left z) (right z) + dot u (left z) + dot v (right z)
    simp only [whole_dot,phase,u,v,dot_add_left]
    rw [dot_symm (left z) (left x),dot_symm (right z) (right x)]
    ac_rfl
  simp_rw [← mul_div_assoc,h]
  rw [← Finset.sum_div]
  have hf : (∑ z : Address A, sign (dot (halves z).1 (halves z).2 + dot u (halves z).1 +
        dot v (halves z).2)) =
      ∑ p : Space A × Space A, sign (dot p.1 p.2 + dot u p.1 + dot v p.2) :=
    (halves (A:=A)).sum_comp
      (fun p : Space A × Space A => sign (dot p.1 p.2 + dot u p.1 + dot v p.2))
  rw [hf, paired_sum, Fintype.card_sum, pow_add]
  have hn : (2:ℂ)^Fintype.card A ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hn]
  rfl

/-- The masks of the real queries may overlap. In the conjugated phase
their bit exponents add exactly, so all queries commute and square to one. -/
def query (test : Address A → F) : CMat (A⊕A) := wrap (sign ∘ test)

theorem query_comm (p q : Address A → F) : Commute (query p) (query q) := wrap_comm _ _
theorem query_sq (p : Address A → F) : query p * query p=1 := by
  unfold query
  rw [wrap_mul]
  simpa only [Function.comp_apply,sign_sq] using (wrap_one (α := A⊕A))

theorem query_add (p q : Address A → F) : query p*query q = query (p+q) := by
  unfold query
  rw [wrap_mul]
  congr 1
  funext x
  simp only [Function.comp_apply,Pi.add_apply,sign_add]

theorem query_zero : query (0 : Address A → F) = 1 := by
  unfold query
  rw [show sign ∘ (0 : Address A → F) = fun _ => 1 by funext x; simp [sign]]
  exact wrap_one

section Spectators
variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Split the two halves into active coordinates and spectators, keeping
each part paired in its original left/right order. -/
def splitPaired : Address (A ⊕ B) ≃ Address A × Address B where
  toFun x := (Sum.elim (fun j => left x (.inl j)) (fun j => right x (.inl j)),
    Sum.elim (fun j => left x (.inr j)) (fun j => right x (.inr j)))
  invFun p := Sum.elim (Sum.elim (left p.1) (left p.2)) (Sum.elim (right p.1) (right p.2))
  left_inv x := by funext j; rcases j with (j|j) <;> cases j <;> rfl
  right_inv p := by ext j <;> cases j <;> rfl

omit [DecidableEq A] [DecidableEq B] in
theorem split_dot (x y : Address (A ⊕ B)) :
    dot x y = dot (splitPaired x).1 (splitPaired y).1 + dot (splitPaired x).2 (splitPaired y).2 := by
  rw [whole_dot,whole_dot (splitPaired x).1,whole_dot (splitPaired x).2]
  unfold dot
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  ac_rfl

/-- In the active pairing query every spectator bit is copied unchanged.
The active signs and normalization are precisely those of the full
pairing on the active coordinates alone. -/
theorem query_with_spectators (y x : Address (A ⊕ B)) :
    query (fun z => phase (splitPaired z).1) y x =
      query phase (splitPaired y).1 (splitPaired x).1 *
        (if (splitPaired y).2=(splitPaired x).2 then 1 else 0) := by
  classical
  have hcard : Fintype.card ((A⊕B)⊕(A⊕B)) = Fintype.card (A⊕A)+Fintype.card (B⊕B) := by
    simp only [Fintype.card_sum]
    ac_rfl
  let e := splitPaired (A:=A) (B:=B)
  let g (z : Address A) := sign (dot (e y).1 z) * sign (phase z) *
    (sign (dot z (e x).1)/(2:ℂ)^Fintype.card (A⊕A))
  let h (z : Address B) := sign (dot (e y).2 z) *
    (sign (dot z (e x).2)/(2:ℂ)^Fintype.card (B⊕B))
  have hg : (∑ z, g z) = query phase (e y).1 (e x).1 := by
    rw [query, wrap, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, wal_apply, walI_entry, Function.comp_apply, g]
  have hh : (∑ z, h z) = (if (e y).2=(e x).2 then 1 else 0) := by
    rw [←Matrix.one_apply, ←wal_right (B⊕B)]
    simp only [Matrix.mul_apply,wal_apply,walI_entry,h]
  change query (fun z => phase (e z).1) y x = _
  rw [←hg,←hh,Finset.sum_mul_sum]
  rw [query,wrap,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,wal_apply,walI_entry,Function.comp_apply]
  rw [←e.symm.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro z' _
  rw [split_dot y,split_dot (e.symm (z,z')),hcard,pow_add,sign_add,sign_add]
  change sign (dot (e y).1 (e (e.symm (z,z'))).1) * sign (dot (e y).2 (e (e.symm (z,z'))).2) *
      sign (phase (e (e.symm (z,z'))).1) *
        ((sign (dot (e (e.symm (z,z'))).1 (e x).1) * sign (dot (e (e.symm (z,z'))).2 (e x).2)) /
          ((2:ℂ)^Fintype.card (A⊕A)*(2:ℂ)^Fintype.card (B⊕B))) = g z*h z'
  simp only [Equiv.apply_symm_apply,g,h,div_eq_mul_inv]
  ring

end Spectators

/-- Permuting coordinates commutes with the binary Fourier conjugation. -/
theorem query_reindex {B : Type*} [Fintype B] [DecidableEq B]
    (e : A ≃ B) (test : Address B → F) (y x : Address A) :
    let relabel := (Equiv.sumCongr e e).arrowCongr (Equiv.refl F)
    query (test ∘ relabel) y x = query test (relabel y) (relabel x) := by
  intro relabel
  have hd (u v : Address A) : dot (relabel u) (relabel v) = dot u v :=
    (Equiv.sumCongr e e).symm.sum_comp (fun i => u i*v i)
  have hc : Fintype.card (A⊕A) = Fintype.card (B⊕B) :=
    Fintype.card_congr (Equiv.sumCongr e e)
  simp only [query,wrap]
  rw [Matrix.mul_apply,Matrix.mul_apply,←relabel.sum_comp]
  simp only [Matrix.mul_diagonal, wal_apply, walI_entry, Function.comp_apply, hd, hc]

theorem query_word {J : Type*} [DecidableEq J] (test : J → Address A → F) (s : Finset J) :
    MiddleLayer.word (query ∘ test) (fun i j => query_comm (test i) (test j)) s =
      query (∑ j ∈ s,test j) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,query_zero]
    exact Finset.noncommProd_empty (query ∘ test) _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ← query_add, ← ih]
    exact Finset.noncommProd_insert_of_notMem s i (query ∘ test) _ hi

omit [DecidableEq A] in
theorem cancellation (x y : Address A) :
    phase y + dot (left (swap y)+left x) (right (swap y)+right x)+phase x =
      dot y x := by
  rw [whole_dot]
  have hl : left (swap y) = right y := rfl
  have hr : right (swap y) = left y := rfl
  simp only [phase,hl,hr,dot_add_left,dot_add_right]
  rw [dot_symm (right y) (left y),dot_symm (left x) (left y)]
  calc
    _ = (dot (left y) (right y)+dot (left y) (right y)) +
        (dot (left x) (right x)+dot (left x) (right x)) +
        (dot (left y) (left x)+dot (right y) (right x)) := by ac_rfl
    _ = _ := by simp

/-- Chirp ingress, the full product, and swapped chirp readout give
the unnormalized Walsh transform on the packed columns. -/
theorem recover (v : Address A → ℂ) (y : Address A) :
    (2:ℂ)^Fintype.card A * (sign (phase y) *
      (query phase *ᵥ (fun x => sign (phase x)*v x)) (swap y)) =
        (wal (A⊕A)*ᵥv) y := by
  classical
  let M : ℂ := (2:ℂ)^Fintype.card A
  have hM : M≠0 := pow_ne_zero _ (by norm_num)
  unfold Matrix.mulVec dotProduct
  simp only [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [wal_apply]
  unfold query
  rw [phase_kernel]
  change M*(sign (phase y)*(sign _/M*(sign (phase x)*v x))) = _
  calc
    _ = (sign (phase y)*sign (dot (left (swap y)+left x) (right (swap y)+right x))*sign (phase x))*v x := by
      field_simp [hM]
    _ = _ := by rw [←sign_add,←sign_add,cancellation]

/-- One half of the packed address. The distinguished coordinates sit
beside the shared auxiliary coordinates in every column. -/
abbrev PackedHalf (m a f : ℕ) := Fin f × (Fin m ⊕ Fin a)

def queryTest {m a f : ℕ} (j : Fin m) (x : Address (PackedHalf m a f)) : F :=
  (∑ c : Fin f, left x (c,.inl j) * right x (c,.inl j)) +
    ∑ c : Fin f, ∑ i : Fin a, left x (c,.inr i) * right x (c,.inr i)

abbrev Active (a f : ℕ) := Fin f × (Unit ⊕ Fin a)
abbrev Spectator {m : ℕ} (j : Fin m) (f : ℕ) := Fin f × {k : Fin m // k ≠ j}

/-- Select the distinguished bit and all common auxiliary bits in each
column. The complementary coordinates are carried separately. -/
def selectAxes {m a f : ℕ} (j : Fin m) : PackedHalf m a f ≃ Active a f ⊕ Spectator j f where
  toFun x := match x.2 with
    | .inl k => if h : k=j then .inl (x.1,.inl ()) else .inr (x.1,⟨k,h⟩)
    | .inr i => .inl (x.1,.inr i)
  invFun x := match x with
    | .inl (c,.inl _) => (c,.inl j)
    | .inl (c,.inr i) => (c,.inr i)
    | .inr (c,k) => (c,.inl k.val)
  left_inv x := by
    rcases x with ⟨c,k|i⟩
    · by_cases h : k=j <;> simp [h]
    · rfl
  right_inv x := by
    rcases x with ⟨c,⟨⟩|i⟩|⟨c,k⟩
    · simp
    · rfl
    · simp [k.property]

def selectPaired {m a f : ℕ} (j : Fin m) :
    Address (PackedHalf m a f) ≃ Address (Active a f) × Address (Spectator j f) :=
  ((Equiv.sumCongr (selectAxes j) (selectAxes j)).arrowCongr (Equiv.refl F)).trans splitPaired

theorem test_active {m a f : ℕ} (j : Fin m) (x : Address (PackedHalf m a f)) :
    queryTest j x = phase (selectPaired j x).1 := by
  unfold queryTest phase dot
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type,Fintype.sum_unique,Finset.sum_add_distrib]
  rfl

/-- Entry of a real packed query, expressed in the active and spectator
coordinates that the rectangle routers use. -/
theorem real_query_entry {m a f : ℕ} (j : Fin m) (y x : Address (PackedHalf m a f)) :
    query (queryTest j) y x =
      query phase (selectPaired j y).1 (selectPaired j x).1 *
        (if (selectPaired j y).2=(selectPaired j x).2 then 1 else 0) := by
  have h : @queryTest m a f j = phase ∘ Prod.fst ∘ selectPaired j := funext (test_active j)
  rw [h]
  exact (query_reindex (selectAxes j) (fun z => phase (splitPaired z).1) y x).trans
    (query_with_spectators _ _)

theorem real_query_kernel {m a f : ℕ} (j : Fin m) (y x : Address (PackedHalf m a f)) :
    let u := (selectPaired j y).1
    let v := (selectPaired j x).1
    query (queryTest j) y x =
      sign (dot (left u+left v) (right u+right v))/(2:ℂ)^((a+1)*f) *
        (if (selectPaired j y).2=(selectPaired j x).2 then 1 else 0) := by
  dsimp only
  rw [real_query_entry]
  unfold query
  rw [phase_kernel]
  have hcard : Fintype.card (Active a f) = (a+1)*f := by
    simp [Active,add_comm,mul_comm]
  rw [hcard]

def augmentedTest {m a f : ℕ} : Fin (m+1) → Address (PackedHalf m a f) → F :=
  Fin.lastCases 0 queryTest

theorem test_sum {m a f : ℕ} (hm : Odd m) :
    (∑ j : Fin (m+1), @augmentedTest m a f j) = phase := by
  funext x
  have hOdd : (m : F)=1 := by
    obtain ⟨d,hd⟩ := hm
    rw [hd]
    push_cast
    have h2 : (2:F)=0 := by decide
    simp [h2]
  rw [Fin.sum_univ_castSucc]
  simp only [augmentedTest,Fin.lastCases_last,Fin.lastCases_castSucc,
    Pi.add_apply,Pi.zero_apply,add_zero,Finset.sum_apply]
  unfold queryTest phase dot
  rw [Fintype.sum_prod_type,Finset.sum_add_distrib,Finset.sum_comm]
  simp only [Fintype.sum_sum_type,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,hOdd,one_mul]

/-- The last query is the identity. Since the real count is odd,
the auxiliary pairing contributes once in the total phase. -/
theorem augmented_product {m a f : ℕ} (hm : Odd m) :
    MiddleLayer.word (query ∘ @augmentedTest m a f)
      (fun i j => query_comm (augmentedTest i) (augmentedTest j)) univ = query phase := by
  rw [query_word,test_sum hm]

end
end AdaptiveDFT.PairedWalshProduct


