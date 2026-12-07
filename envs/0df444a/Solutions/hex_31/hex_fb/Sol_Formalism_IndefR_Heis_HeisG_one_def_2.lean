-- Prove2me | solution 2 for Formalism.IndefR.Heis.HeisG.one_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:52:01.726902+00:00
-- url     : https://prove2.me/submissions/80308e95-b9bf-4965-b3c5-3ded44db0796

import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_9b.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_IsWeilDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open Formalism Formalism.IndefR Formalism.IndefR.Heis
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
open Formalism.IndefR.Heis.HeisG
variable {B : M →ₗ[R] M →ₗ[R] R} [Invertible (2 : R)]
theorem solution : (1 : HeisG B) = ⟨0, 0⟩ := by 
  rfl
