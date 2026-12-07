-- Prove2me | solution 2 for Formalism.IndefR.Heis.HeisG.inv_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:32:18.050173+00:00
-- url     : https://prove2.me/submissions/ce9386f6-9a60-471b-b599-4550e629580e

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
theorem solution (x : HeisG B) : x⁻¹ = ⟨-x.w, -x.t⟩ := by 
  rfl
