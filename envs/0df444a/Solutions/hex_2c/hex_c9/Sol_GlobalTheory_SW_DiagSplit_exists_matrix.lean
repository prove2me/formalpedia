-- Prove2me | solution 1 for GlobalTheory.SW.DiagSplit.exists_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:14:34.897201+00:00
-- url     : https://prove2.me/submissions/b1fe5618-fe4a-4df3-85d0-782be4d0d36b

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_d1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledLatticeSplit
import Theorems.hex_79.hex_31.Thm_GlobalTheory_SW_DiagSplit_baer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DiagSplit
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
namespace GlobalTheory.SW.DiagSplit
theorem _root_.solution {r : ℕ} (M : Submodule R (Fin r → K)) (f : M →ₗ[R] (Fin r → K)) :
    ∃ A : Matrix (Fin r) (Fin r) K, ∀ d : M, (d : Fin r → K) ᵥ* A = f d := by
  obtain ⟨F, hF⟩ := (baer (R := R) (K := K) (Fin r → K)).extension_property M.subtype
    Subtype.val_injective f
  have hK : ∀ (c : K) (v : Fin r → K), F (c • v) = c • F v := by
    intro c v
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) c
    have hs' : algebraMap R K s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
    have hmul : algebraMap R K s * (algebraMap R K a / algebraMap R K s) = algebraMap R K a := by
      field_simp
    have h1 : s • F ((algebraMap R K a / algebraMap R K s) • v) = a • F v := by
      conv_lhs => rw [← F.map_smul]
      rw [← algebraMap_smul K s ((algebraMap R K a / algebraMap R K s) • v), smul_smul, hmul,
        algebraMap_smul, F.map_smul]
    calc F ((algebraMap R K a / algebraMap R K s) • v)
        = (algebraMap R K s)⁻¹ • (s • F ((algebraMap R K a / algebraMap R K s) • v)) := by
          rw [← algebraMap_smul K s (F _), smul_smul, inv_mul_cancel₀ hs', one_smul]
      _ = (algebraMap R K a / algebraMap R K s) • F v := by
          rw [h1, ← algebraMap_smul K a (F v), smul_smul, div_eq_mul_inv, mul_comm]
  let Fk : (Fin r → K) →ₗ[K] (Fin r → K) :=
    { toFun := F, map_add' := F.map_add, map_smul' := hK }
  refine ⟨(LinearMap.toMatrix' Fk)ᵀ, fun d => ?_⟩
  rw [Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]
  exact LinearMap.congr_fun hF d
end GlobalTheory.SW.DiagSplit
