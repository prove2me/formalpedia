-- Prove2me | solution 1 for HiddenCodeSampling.lemma_D_1
-- status  : ACCEPTED   (prove)
-- author  : @Soumik Ghosh
-- created : 2026-12-12T07:52:20.501427+00:00
-- url     : https://prove2.me/submissions/d4ddd720-74f2-4843-81e4-19c10fbcb5b4

import Definitions.hex_50.hex_c3.Def_HiddenCodeSampling_FourierFishing

namespace HiddenCodeSampling
open scoped BigOperators
noncomputable section
variable {X I : Type*} [Fintype X] [Fintype I]

/-- The square of the signed Gram kernel summed against two independent draws. -/
private theorem gram_identity (w : X → ℝ) (a : I → X → ℝ) :
    (∑ x, ∑ y, (w x * w y) * (∑ i, a i x * a i y)^2) =
    ∑ i, ∑ j, (∑ x, w x * (a i x * a j x))^2 := by
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  -- Reorder the four sums so both sides enumerate (i,j,x,y).
  conv_lhs =>
    enter [2,y]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,x]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Weight-one and weight-two spread checks are the off-diagonal entries of the
Gram matrix of the constant feature and the n single-bit signs. -/
private theorem spread_collision [DecidableEq I] (w : X → ℝ) (a : I → X → ℝ) (τ : ℝ)
    (hw : ∀ x, 0 ≤ w x) (ht : ∑ x, w x = 1) (ha : ∀ i x, a i x * a i x = 1)
    (hs : ∀ i j, i ≠ j → |∑ x, w x * (a i x * a j x)| ≤ τ)
    [Nonempty I] :
    (∑ x, w x ^ 2) ≤ (1 + ((Fintype.card I : ℝ) - 1) * τ^2) / Fintype.card I := by
  classical
  let m : ℝ := Fintype.card I
  have hm : 0 < m := by dsimp [m]; positivity
  have hdiag (i : I) : (∑ x, w x * (a i x * a i x)) = 1 := by simpa only [ha,mul_one] using ht
  have hlo : (∑ x, w x ^ 2) * m^2 ≤ ∑ x, ∑ y, (w x * w y) * (∑ i, a i x * a i y)^2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    have hl := Finset.single_le_sum (s := Finset.univ)
      (f := fun y => (w x * w y) * (∑ i, a i x * a i y)^2)
      (fun y _ => mul_nonneg (mul_nonneg (hw x) (hw y)) (sq_nonneg _)) (Finset.mem_univ x)
    simpa [m,ha,pow_two] using hl
  rw [gram_identity] at hlo
  have hle : (∑ i, ∑ j, (∑ x, w x * (a i x * a j x))^2) ≤
      ∑ i : I, ∑ j : I, ((if i=j then 1 else 0) + (if i=j then 0 else τ^2)) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases h : i=j
    · subst j; simp [hdiag]
    · simp only [h,if_false,zero_add]
      exact sq_le_sq' (abs_le.mp (hs i j h)).1 (abs_le.mp (hs i j h)).2
  have hsum (i : I) : (∑ j : I, ((if i=j then (1:ℝ) else 0) + (if i=j then 0 else τ^2))) =
      1 + (m - 1) * τ^2 := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
    congr 1
    calc
      _ = ∑ j : I, (τ^2 - (if i=j then τ^2 else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        split <;> simp_all
      _ = _ := by simp [m,Finset.sum_sub_distrib]; ring
  simp_rw [hsum] at hle
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hle
  change _ ≤ m * _ at hle
  apply (le_div_iff₀ hm).mpr
  apply le_of_mul_le_mul_right (a := m) _ hm
  nlinarith only [hlo,hle]

private def frequency {A B : Type} [Fintype A] [DecidableEq B] (samples : A → B) (b : B) : ℝ :=
  ((Finset.univ.filter fun i => samples i = b).card : ℝ) / Fintype.card A

private theorem frequency_sum {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (samples : A → B) (v : B → ℝ) :
    (∑ b, frequency samples b * v b) = (∑ i, v (samples i)) / Fintype.card A := by
  classical
  unfold frequency
  simp_rw [← Finset.sum_boole, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

private def coordinateMask {n : ℕ} (s : Finset (Fin n)) (j : Fin n) : ZMod 2 :=
  if j ∈ s then 1 else 0

private theorem mask_weight {n : ℕ} (s : Finset (Fin n)) : wt (coordinateMask s) = s.card := by
  classical
  change (Finset.univ.filter fun j => coordinateMask s j ≠ 0).card = s.card
  congr 1
  ext j
  by_cases h : j ∈ s <;> simp [h, coordinateMask]

private theorem mask_dot {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ZMod 2) :
    dot (coordinateMask s) x = ∑ j ∈ s, x j := by
  classical
  simp [dot,coordinateMask,ite_mul,← Finset.sum_filter]

private theorem chi_add_bits (a b : ZMod 2) : chi (a+b) = chi a * chi b := by
  have binary (x : ZMod 2) : x = 0 ∨ x = 1 := by
    let t : Fin 2 := x
    have ht : t.val < 2 := t.isLt
    by_cases h : t.val = 0
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by change t.val = 1; omega))
  rcases binary a with rfl | rfl <;> rcases binary b with rfl | rfl <;>
    norm_num [chi] <;> exact (show (2 : ZMod 2) = 0 by decide)

private def column {n : ℕ} : Option (Fin n) → (Fin n → ZMod 2) → ℝ
  | none, _ => 1
  | some i, x => chi (x i)

private theorem offDiagonal {n M : ℕ} (xs : Fin M → Fin n → ZMod 2) (τ : ℝ)
    (h : MeanTest12 τ xs) (i j : Option (Fin n)) (hne : i ≠ j) :
    |∑ x, frequency xs x * (column i x * column j x)| ≤ τ := by
  rw [frequency_sum]
  have one (a : Fin n) : |(∑ t, chi (xs t a)) / (M:ℝ)| ≤ τ := by
    have H := h (coordinateMask {a}) (by simp [mask_weight]) (by simp [mask_weight])
    simpa [empMean,mask_dot] using H
  cases i with
  | none =>
    cases j with
    | none => exact (hne rfl).elim
    | some b => simpa [column] using one b
  | some a =>
    cases j with
    | none => simpa [column] using one a
    | some b =>
      have ne : a ≠ b := fun he => hne (congrArg some he)
      have card : wt (coordinateMask {a,b}) = 2 := by rw [mask_weight, Finset.card_pair ne]
      have H := h (coordinateMask {a,b}) (by omega) (by omega)
      simpa [empMean,mask_dot,ne,chi_add_bits,column] using H

private theorem syndrome_fiber_size {k m : ℕ} (T : GL (Fin (k+m)) (ZMod 2)) (s : Fin m → ZMod 2) :
    (Finset.univ.filter fun x => syndOf T x = s).card ≤ 2^k := by
  classical
  calc
    _ ≤ (Finset.univ : Finset (Fin k → ZMod 2)).card := by
      apply Finset.card_le_card_of_injOn (labelOf T) (fun _ _ => Finset.mem_univ _)
      intro a ha b hb he
      have hs : syndOf T a = syndOf T b :=
        (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
      apply Matrix.mulVec_injective_of_isUnit T.isUnit
      funext i
      exact Fin.addCases (congrFun he) (congrFun hs) i
    _ = _ := by simp [Fintype.card_fun,ZMod.card]

end
end HiddenCodeSampling

open HiddenCodeSampling

/-- MeanTest bounds the collision mass of the syndrome histogram. -/
theorem solution (k m M : ℕ) (hM : 1 ≤ M) (τ : ℝ) (T : GL (Fin (k + m)) (ZMod 2))
    (xs : Fin M → RawVec k m) (hmean : MeanTest12 τ xs) :
    ∑ s : Fin m → ZMod 2,
        (((Finset.univ.filter fun i => syndOf T (xs i) = s).card : ℝ) / (M : ℝ)) ^ 2
      ≤ (2 : ℝ) ^ k * (1 + ((k + m : ℕ) : ℝ) * τ ^ 2) / (((k + m : ℕ) : ℝ) + 1) := by
  classical
  have hpos : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  let w := frequency xs
  have hw (x) : 0 ≤ w x := by dsimp [w, frequency]; positivity
  have total : ∑ x, w x = 1 := by
    simpa [w,hpos] using frequency_sum xs (fun _ => 1)
  have unitColumn (i : Option (Fin (k+m))) (x : RawVec k m) : column i x * column i x = 1 := by
    cases i with
    | none => simp [column]
    | some i => by_cases e : x i = 0 <;> simp [column,chi,e]
  have raw : (∑ x, w x ^ 2) ≤ (1 + ((k+m:ℕ):ℝ)*τ^2)/(((k+m:ℕ):ℝ)+1) := by
    simpa using spread_collision w column τ hw total unitColumn (offDiagonal xs τ hmean)
  let fiber := fun s : Fin m → ZMod 2 => Finset.univ.filter fun x => syndOf T x = s
  have marginal (s : Fin m → ZMod 2) :
      ((Finset.univ.filter fun i => syndOf T (xs i) = s).card : ℝ) / (M : ℝ) = ∑ x ∈ fiber s, w x := by
    have H := frequency_sum xs (fun x => if syndOf T x = s then 1 else 0)
    simpa [w,fiber,mul_ite,← Finset.sum_filter] using H.symm
  simp_rw [marginal]
  calc
    _ ≤ ∑ s : Fin m → ZMod 2, (2:ℝ)^k * ∑ x ∈ fiber s, w x ^ 2 := by
      apply Finset.sum_le_sum
      intro s _
      refine (sq_sum_le_card_mul_sum_sq (s:=fiber s) (f:=w)).trans ?_
      apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact_mod_cast syndrome_fiber_size T s
    _ = (2:ℝ)^k * ∑ x, w x ^ 2 := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_univ (syndOf T i)) _
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left raw (by positivity)
