-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.WhitLin.continuous_line
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:50:57.947853+00:00
-- url     : https://prove2.me/submissions/5b8cd4d0-b984-4fc8-b8ad-40ca215e7983

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2 GodementSectionLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitLin
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
theorem solution : Continuous fun p : Fˣ × F => (![(p.1 : F), (p.1 : F) * p.2] : Fin 2 → F) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
