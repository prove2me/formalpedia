-- Prove2me | solution 1 for Formalism.IndefR.Heis.HeisG.inv_def
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:35:31.259998+00:00
-- url     : https://prove2.me/submissions/f37132a4-16e6-456d-afb4-6820f7624203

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
namespace Formalism.IndefR.Heis.HeisG
theorem _root_.solution (x : HeisG B) : x⁻¹ = ⟨-x.w, -x.t⟩ := rfl
end Formalism.IndefR.Heis.HeisG
