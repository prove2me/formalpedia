-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.left_right_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:55:36.283987+00:00
-- url     : https://prove2.me/submissions/ad61996c-2454-44dc-ad7a-750404af0633

import Definitions.hex_32.hex_1b.Def_Formalism_HermitianCurvature_StatementQr
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_ba.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftDerivativeCurves
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_27.hex_ce.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_swap_list
import Theorems.hex_b5.hex_7b.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_good_RZ
import Theorems.hex_4c.hex_99.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_good_LZ
import Theorems.hex_8f.hex_54.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_comm_lop_rop
import Theorems.hex_7d.hex_4d.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_hpart1_conj
import Theorems.hex_98.hex_15.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_hpart2_conj
import Theorems.hex_6d.hex_c7.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_lie_conj
import Theorems.hex_db.hex_6d.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_RZ_conj
import Theorems.hex_fe.hex_63.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_unitB_conj
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_c4.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx2_good_id
import Theorems.hex_14.hex_3f.Thm_Formalism_FourierDecayAlt_P_Qx2_hpk_h
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx8_unitB_conj
import Theorems.hex_9a.hex_f8.Thm_P2M_Formalism_FourierDecayAlt_P_Qx2_hpk_sq__e1ad91698796

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix Finset Filter Topology
open scoped ContDiff
noncomputable section
namespace Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace LeftDerivativeCurves
open Qx2 (Good)
section Analysis
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
end Analysis
section Comm
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
end Comm
section Conj
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)}
private theorem inLieLev_herm_components_of_mulVec_bvec_eq_zero {k r : ℕ} {i : Fin (r + 1)} {Z : Mx k r}
    (hZ : ∀ p, ¬ Qx2.inV k r i p → Z *ᵥ bvec p = 0 ∧ (Hpk k r * Zᴴ * Hpk k r) *ᵥ bvec p = 0) :
    inLieLev k r i (hpart1 (Hpk k r) Z) ∧ inLieLev k r i (hpart2 (Hpk k r) Z) := by
  have hinv : (Hpk k r)⁻¹ = Hpk k r := Matrix.inv_eq_left_inv Qx2.hpk_sq'
  have hh : (Hpk k r)ᴴ = Hpk k r := Qx2.hpk_h
  have hsq : Hpk k r * Hpk k r = 1 := Qx2.hpk_sq'
  have hsq' : ∀ X : Mx k r, Hpk k r * (Hpk k r * X) = X := by
    intro X
    rw [← Matrix.mul_assoc, hsq, Matrix.one_mul]
  have hout : ∀ a : Fin r, a.val < i.val → ¬ Qx2.inV k r i (eI k r a) ∧ ¬ Qx2.inV k r i (esI k r a) := by
    intro a ha
    have := i.isLt
    simp only [Qx2.inV, eI, esI, Fin.val_mk]
    omega
  have h2I : (1 / (2 * Complex.I) : ℂ) = -Complex.I / 2 := by
    have h : (2 * Complex.I) * (-Complex.I / 2) = 1 := by
      linear_combination (-1 : ℂ) * Complex.I_sq
    exact (eq_one_div_of_mul_eq_one_right h).symm
  have hst1 : star (1 / 2 : ℂ) = 1 / 2 := by
    apply Complex.ext <;> simp
  have hst2 : star (1 / (2 * Complex.I) : ℂ) = -(1 / (2 * Complex.I)) := by
    rw [h2I]
    apply Complex.ext <;> simp <;> norm_num
  refine ⟨⟨?_, fun a ha => ?_⟩, ⟨?_, fun a ha => ?_⟩⟩
  · simp only [hpart1, hinv, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
      hh, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hsq, hsq',
      Matrix.mul_one, hst1]
    module
  · obtain ⟨h1, h2⟩ := hout a ha
    refine ⟨?_, ?_⟩
    · rw [hpart1, hinv, Matrix.smul_mulVec, Matrix.sub_mulVec, (hZ _ h1).1, (hZ _ h1).2, sub_zero, smul_zero]
    · rw [hpart1, hinv, Matrix.smul_mulVec, Matrix.sub_mulVec, (hZ _ h2).1, (hZ _ h2).2, sub_zero, smul_zero]
  · simp only [hpart2, hinv, conjTranspose_smul, conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose,
      hh, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hsq, hsq',
      Matrix.mul_one, hst2]
    module
  · obtain ⟨h1, h2⟩ := hout a ha
    refine ⟨?_, ?_⟩
    · rw [hpart2, hinv, Matrix.smul_mulVec, Matrix.add_mulVec, (hZ _ h1).1, (hZ _ h1).2, add_zero, smul_zero]
    · rw [hpart2, hinv, Matrix.smul_mulVec, Matrix.add_mulVec, (hZ _ h2).1, (hZ _ h2).2, add_zero, smul_zero]
private theorem unitB_mulVec_bvec_eq_zero_of_not_inV {k r m : ℕ} {i : Fin (r + 1)} (Bs : Fin m → Fin (2 * r + k + 1) → ℂ)
    (hB : ∀ a, inWb k r (Bs a)) (a b : Fin m) (p : Fin (2 * r + k + 1)) (hp : ¬ Qx2.inV k r i p) :
    unitB (Hpk k r) Bs a b *ᵥ bvec p = 0 ∧
      (Hpk k r * (unitB (Hpk k r) Bs a b)ᴴ * Hpk k r) *ᵥ bvec p = 0 := by
  have hi := i.isLt
  have hcol : ∀ (M : Mx k r) (x y : Fin (2 * r + k + 1)), (M *ᵥ bvec x) y = M y x := by
    intro M x y
    simp [bvec, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hz : ∀ x y : Fin (2 * r + k + 1), (r ≤ x.val ∧ x.val ≤ r + k) → ¬ Qx2.inV k r i y → Hpk k r x y = 0 := by
    intro x y hx hy
    simp only [Qx2.inV] at hy
    have hne : x ≠ y := by
      rintro rfl
      omega
    simp only [Hpk, hne, and_false, ↓reduceIte]
    rw [if_neg (by omega), if_neg (by omega)]
  have hherm : herm (Hpk k r) (bvec p) (Bs b) = 0 := by
    unfold herm
    simp only [dotProduct, hcol]
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy : y.val < r ∨ r + k < y.val
    · simp [hB b y hy]
    · rw [hz y p (by omega) hp, mul_zero]
  refine ⟨?_, ?_⟩
  · ext q
    rw [hcol]
    simp [unitB, hherm]
  · ext q
    rw [hcol, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy : y.val < r ∨ r + k < y.val
    · rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
      intro x _
      simp [unitB, Matrix.conjTranspose_apply, hB a y hy]
    · rw [hz y p (by omega) hp, mul_zero]
private theorem swap_lemma_4 {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)}
    {D : Set (Mx k r)} (hD : IsOpen D) {g₀ : Mx k r} (hg₀ : g₀ ∈ Glev k r i ∩ D) (n : ℕ)
    (ps : Fin n → Prop) [∀ l, Decidable (ps l)] (cs : Fin n → ℂ) (Zs Ws : Fin n → Mx k r)
    (hW : ∀ l, inLieLev k r i (hpart1 (Hpk k r) (Ws l)) ∧ inLieLev k r i (hpart2 (Hpk k r) (Ws l)))
    (hconj : ∀ l, Zs l = g₀⁻¹ * Ws l * g₀) (f : Mx k r → E) (hf : SmoothLev k r i D f) :
    (List.ofFn fun l => fun y : Mx k r → E => (if ps l then cs l • y else 0) + RZ (Hpk k r) (Zs l) y).foldr
        (fun T h => T h) f g₀ =
      (List.ofFn fun l => fun y : Mx k r → E => (if ps l then cs l • y else 0) + LZ (Hpk k r) (Ws l) y).foldl
        (fun h T => T h) f g₀ := by
  have hgU : g₀ ∈ UH (Hpk k r) := hg₀.1.1
  have hZ : ∀ l, inLieLev k r i (hpart1 (Hpk k r) (Zs l)) ∧ inLieLev k r i (hpart2 (Hpk k r) (Zs l)) := by
    intro l
    rw [hconj l, LeftDerivativeCurves.hpart1_conj hgU, LeftDerivativeCurves.hpart2_conj hgU]
    exact ⟨LeftDerivativeCurves.lie_conj hg₀.1 (hW l).1, LeftDerivativeCurves.lie_conj hg₀.1 (hW l).2⟩
  let A : Fin n → (Mx k r → E) → Mx k r → E := fun l y => (if ps l then cs l • y else 0) + RZ (Hpk k r) (Zs l) y
  let B : Fin n → (Mx k r → E) → Mx k r → E := fun l y => (if ps l then cs l • y else 0) + LZ (Hpk k r) (Ws l) y
  have hAg : ∀ l, Qx2.Good k r i D (A l) := by
    intro l
    by_cases h : ps l
    · simp only [A, h, ↓reduceIte]
      exact (Qx2.good_id.smul (cs l)).add (LeftDerivativeCurves.good_RZ hD (hZ l).1 (hZ l).2)
    · simp only [A, h, ↓reduceIte, zero_add]
      exact LeftDerivativeCurves.good_RZ hD (hZ l).1 (hZ l).2
  have hBg : ∀ l, Qx2.Good k r i D (B l) := by
    intro l
    by_cases h : ps l
    · simp only [B, h, ↓reduceIte]
      exact (Qx2.good_id.smul (cs l)).add (LeftDerivativeCurves.good_LZ hD (hW l).1 (hW l).2)
    · simp only [B, h, ↓reduceIte, zero_add]
      exact LeftDerivativeCurves.good_LZ hD (hW l).1 (hW l).2
  have hcong : ∀ {T T' S S' : (Mx k r → E) → Mx k r → E}, LeftDerivativeCurves.Comm k r i D T S → (∀ f x, T f x = T' f x) →
      (∀ f x, S f x = S' f x) → LeftDerivativeCurves.Comm k r i D T' S' := by
    intro T T' S S' h e1 e2
    have h1 : T' = T := funext fun f => funext fun x => (e1 f x).symm
    have h2 : S' = S := funext fun f => funext fun x => (e2 f x).symm
    subst h1 h2
    exact h
  have hcomm : ∀ l l', LeftDerivativeCurves.Comm k r i D (B l') (A l) := by
    intro l l'
    refine hcong (LeftDerivativeCurves.comm_lop_rop hD (hW l').1 (hW l').2 (hZ l).1 (hZ l).2 (if ps l' then cs l' else 0)
      (if ps l then cs l else 0)) (fun f x => ?_) (fun f x => ?_)
    · by_cases h : ps l' <;> simp [LeftDerivativeCurves.lop, B, h, add_comm]
    · by_cases h : ps l <;> simp [LeftDerivativeCurves.rop, A, h, add_comm]
  have hpt : ∀ l, ∀ f, A l f g₀ = B l f g₀ := by
    intro l f
    simp only [A, B, Pi.add_apply, hconj l, LeftDerivativeCurves.RZ_conj hgU]
  have h := LeftDerivativeCurves.swap_list hg₀ (List.ofFn fun l => (A l, B l))
    (fun p hp => by obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hp; exact hAg l)
    (fun p hp => by obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hp; exact hBg l)
    (fun p hp => by obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hp; exact hpt l)
    (fun p hp q hq => by
      obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hp
      obtain ⟨l', rfl⟩ := List.mem_ofFn.1 hq
      exact hcomm l l') f hf
  rw [List.map_ofFn, List.map_ofFn] at h
  exact h
end Conj
end LeftDerivativeCurves
end Formalism.FourierDecayAlt.P
end
end

set_option autoImplicit false
open Matrix Finset Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open LeftDerivativeCurves
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.Qr.LeftRightSwap := by
  intro E _ _ k r m i D hD Bs hB w F hF g₀ hg₀
  have hgU : g₀ ∈ UH (Hpk k r) := hg₀.1.1
  have hL : ∀ a b, inLieLev k r i (hpart1 (Hpk k r) (unitB (Hpk k r) Bs a b)) ∧
      inLieLev k r i (hpart2 (Hpk k r) (unitB (Hpk k r) Bs a b)) :=
    fun a b => LeftDerivativeCurves.inLieLev_herm_components_of_mulVec_bvec_eq_zero (LeftDerivativeCurves.unitB_mulVec_bvec_eq_zero_of_not_inV Bs hB a b)
  simp only [capR, capLft, qmF, qmFrev, Finset.sum_apply, Pi.smul_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  exact LeftDerivativeCurves.swap_lemma_4 hD hg₀ m _ _ (fun l => unitB (Hpk k r) (fun a => g₀⁻¹ *ᵥ Bs a) (id (σ l)) (id l))
    (fun l => unitB (Hpk k r) Bs (id (σ l)) (id l)) (fun l => hL _ _) (fun l => unitB_conj hgU Bs _ _) F hF
end Formalism.FourierDecayAlt.P
