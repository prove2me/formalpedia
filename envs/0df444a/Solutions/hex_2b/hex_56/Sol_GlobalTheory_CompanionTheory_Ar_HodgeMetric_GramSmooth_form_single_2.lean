-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth.form_single
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:35:28.189802+00:00
-- url     : https://prove2.me/submissions/e3d98929-2965-4fc5-807e-98cea183bbcd

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_d5.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CasChainA
import Definitions.hex_8f.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodGramSmoothPunctured
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeMetric GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth
open Matrix Filter Topology GroundTheory.Heights₂.Heights.Regular
open scoped ContDiff
variable {g : ℕ}
theorem solution (H : Matrix (Fin g) (Fin g) ℂ) (c : ℂ) (k l : Fin g) :
    (Pi.single k c : Fin g → ℂ) ⬝ᵥ H *ᵥ star (Pi.single l 1 : Fin g → ℂ) = c * H k l := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
