-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OrbitCount.cj_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:19:41.696319+00:00
-- url     : https://prove2.me/submissions/1b2bfadc-81df-453c-b877-a879780785ea

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_f7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiagonalDoubleCosets
import Theorems.hex_9e.hex_d4.Thm_GlobalTheory_CompanionTheory_OrbitCount_mem_cj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT PositivityTheory.Rg.BcB.G8.Fin
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbitCount
variable {H : Type} [Group H]
namespace GlobalTheory.CompanionTheory.OrbitCount
theorem _root_.solution {L : Subgroup H} {l : H} (hl : l ∈ L) (x : H) : cj L (x * l) = cj L x := by
  ext g
  rw [mem_cj, mem_cj]
  have e : (x * l)⁻¹ * g * (x * l) = l⁻¹ * (x⁻¹ * g * x) * l := by group
  rw [e]
  constructor
  · intro h
    have := L.mul_mem (L.mul_mem hl h) (L.inv_mem hl)
    have e2 : l * (l⁻¹ * (x⁻¹ * g * x) * l) * l⁻¹ = x⁻¹ * g * x := by group
    rwa [e2] at this
  · intro h
    exact L.mul_mem (L.mul_mem (L.inv_mem hl) h) hl
end GlobalTheory.CompanionTheory.OrbitCount
