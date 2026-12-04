-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisRk1Bound.summable_latticeWeight_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:24:02.162536+00:00
-- url     : https://prove2.me/submissions/0f77d1b3-75fd-4f0a-9a6a-b44ed6bd9839

import Mathlib
import Definitions.hex_9c.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_RankOneEisenstein_Theta2Integral
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_8f.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatUniformSummableMajorant
import Theorems.hex_37.hex_1d.Thm_GlobalTheory_CompanionTheory_EisRk1Bound_latticeWeight_nonneg
import Theorems.hex_dd.hex_3e.Thm_GroundTheory_Global_summable_inv_one_add_norm_pow_idealLattice
import Theorems.hex_6d.hex_49.Thm_GroundTheory_Global_summable_ite_mem_of_summable_idealLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisRk1Bound
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.EisRk1Bound
theorem _root_.solution (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Summable fun ξ : Fin 2 → K ↦
      latticeWeight J (Module.finrank ℤ (idealLattice K J) + 1) (ξ 0) *
        latticeWeight J (Module.finrank ℤ (idealLattice K J) + 1) (ξ 1) := by
  have hs : Summable (latticeWeight J (Module.finrank ℤ (idealLattice K J) + 1)) := by
    have := summable_ite_mem_of_summable_idealLattice J
      (h := fun z => ((1 + ‖z‖) ^ (Module.finrank ℤ (idealLattice K J) + 1))⁻¹)
      (summable_inv_one_add_norm_pow_idealLattice J)
    unfold latticeWeight
    exact this
  have h2 := Summable.mul_of_nonneg hs hs (fun x => latticeWeight_nonneg J _ x)
    (fun x => latticeWeight_nonneg J _ x)
  exact (finTwoArrowEquiv K).summable_iff.mpr h2
end GlobalTheory.CompanionTheory.EisRk1Bound
