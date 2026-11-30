-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.exists_common_denom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:27:27.975305+00:00
-- url     : https://prove2.me/submissions/76278b57-3c95-4da0-90a7-ee52bbe1d546

import Mathlib
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_b2.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_SemilocalProjection_HidaSetting
import Definitions.hex_8c.hex_b9.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ExistsIntSmulIsAdicIntegralInTensorBasis
import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Theorems.hex_71.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_exists_denom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
variable {L : Type} [Field L] [NumberField L]
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
theorem _root_.solution (v : FinitePlace L) {y : Fin n → L} (hy : ∀ i, v (y i) ≤ 1) :
    ∃ (t : 𝓞 L) (z : Fin n → 𝓞 L), t ∉ v.maximalIdeal.asIdeal ∧ ∀ i, (t : L) * y i = z i := by
  choose s r hs hr using fun i => exists_denom v (hy i)
  classical
  haveI := v.maximalIdeal.isPrime
  refine ⟨∏ j, s j, fun i => (∏ j ∈ Finset.univ.erase i, s j) * r i, ?_, fun i => ?_⟩
  · intro hmem
    obtain ⟨j, -, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
    exact hs j hj
  · push_cast
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc, hr i]
end GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
