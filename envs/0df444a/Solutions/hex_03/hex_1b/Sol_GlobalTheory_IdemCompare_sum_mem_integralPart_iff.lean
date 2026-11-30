-- Prove2me | solution 1 for GlobalTheory.IdemCompare.sum_mem_integralPart_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:18:58.897702+00:00
-- url     : https://prove2.me/submissions/3f83b3a1-1345-4869-b141-65603becb978

import Mathlib
import Definitions.hex_61.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_IdemDen
import Definitions.hex_46.hex_cc.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_IntegralPartDecomposition
import Definitions.hex_1a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IdemEvalAndDualDiffIff
import Theorems.hex_da.hex_c4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IntegralPartDecomposition_integralMap_tmul
import Theorems.hex_9f.hex_39.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IntegralPartDecomposition_ratBasis_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField nonZeroDivisors
open Module UniqueFactorizationMonoid IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.TB GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition
noncomputable section
open GlobalTheory GlobalTheory.IdemCompare
variable {E : Type} [Field E] [NumberField E] {C : Type} [Field C] [CharZero C]
namespace GlobalTheory.IdemCompare
theorem _root_.solution {ι : Type} [Fintype ι] (b : Basis ι ℤ (𝓞 E)) (R : Subring C)
    (x : ι → C) :
    ∑ i, ((b i : 𝓞 E) : E) ⊗ₜ[ℚ] x i ∈ integralPart E R ↔ ∀ i, x i ∈ R := by
  classical
  constructor
  · rintro ⟨t, ht⟩ i
    have key : ∀ t : (𝓞 E) ⊗[ℤ] R, ∃ y : ι → C, (∀ i, y i ∈ R) ∧
        integralMap E R t = ∑ i, ((b i : 𝓞 E) : E) ⊗ₜ[ℚ] y i := by
      intro t
      induction t with
      | zero => exact ⟨0, fun _ => R.zero_mem, by simp⟩
      | tmul a r =>
        refine ⟨fun i => (b.repr a i : C) * r, fun i => R.mul_mem (intCast_mem R _) r.2, ?_⟩
        rw [integralMap_tmul]
        have ha : (a : E) = ∑ i, ((b.repr a i : ℤ) : ℚ) • ((b i : 𝓞 E) : E) := by
          conv_lhs => rw [← b.sum_repr a]
          simp [Int.cast_smul_eq_zsmul]
        rw [ha, TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [TensorProduct.smul_tmul, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
      | add s t hs ht =>
        obtain ⟨y, hy, hy'⟩ := hs
        obtain ⟨z, hz, hz'⟩ := ht
        refine ⟨y + z, fun i => R.add_mem (hy i) (hz i), ?_⟩
        rw [map_add, hy', hz', ← Finset.sum_add_distrib]
        simp [TensorProduct.tmul_add]
    obtain ⟨y, hy, hy'⟩ := key t
    have ht' : ∑ i, ratBasis b i ⊗ₜ[ℚ] y i = ∑ i, ratBasis b i ⊗ₜ[ℚ] x i := by
      simp only [ratBasis_apply]
      rw [← hy']; exact ht
    have h2 := congrArg (fun z => TensorProduct.lid ℚ C
      (TensorProduct.map ((ratBasis b).coord i) LinearMap.id z)) ht'
    simp [Finsupp.single_apply, map_sum, ite_smul] at h2
    rw [← h2]; exact hy i
  · intro h
    refine Subring.sum_mem _ fun i _ => ⟨b i ⊗ₜ[ℤ] ⟨x i, h i⟩, ?_⟩
    exact integralMap_tmul R (b i) ⟨x i, h i⟩
end GlobalTheory.IdemCompare
