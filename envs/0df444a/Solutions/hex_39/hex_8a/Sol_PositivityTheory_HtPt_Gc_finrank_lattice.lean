-- Prove2me | solution 1 for PositivityTheory.HtPt.Gc.finrank_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:57:19.586585+00:00
-- url     : https://prove2.me/submissions/ab4b88cc-8249-4551-a6aa-681cf7ac2494

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_e1.hex_b0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GcBase
import Theorems.hex_d0.hex_ef.Thm_PositivityTheory_HtPt_Gc_isLocalizedModule_subtype

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gc
namespace PositivityTheory.HtPt.Gc
theorem _root_.solution {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] {Ω : Type} [AddCommGroup Ω] [Module K Ω] [Module A Ω]
    [IsScalarTower A K Ω] (M : Submodule A Ω) (hM : Submodule.span K (M : Set Ω) = ⊤) :
    finrank K Ω = finrank A M := by
  haveI := isLocalizedModule_subtype M hM
  rw [IsFractionRing.finrank_right_eq A K Ω]
  exact IsLocalizedModule.finrank_eq (nonZeroDivisors A) M.subtype le_rfl
end PositivityTheory.HtPt.Gc
