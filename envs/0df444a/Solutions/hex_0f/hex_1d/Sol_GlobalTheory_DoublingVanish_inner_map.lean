-- Prove2me | solution 1 for GlobalTheory.DoublingVanish.inner_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:01:02.009173+00:00
-- url     : https://prove2.me/submissions/fb6c3261-39de-4743-9b36-fe0e72a65462

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOneOfSmulHaarEq
import Definitions.hex_e0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoublingCoefficientsVanishOfOneVanishes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible MeasureTheory
open GlobalTheory GlobalTheory.DoublingVanish
variable {p q : ℕ} {T : GrpData p q}
namespace GlobalTheory.DoublingVanish
theorem _root_.solution (σ : URep T) (k : T.G) (a b : σ.H) : inner ℂ (σ.π k a) (σ.π k b) = inner ℂ a b := by
  let L : σ.H →ₗᵢ[ℂ] σ.H := { toLinearMap := (σ.π k).toLinearMap, norm_map' := σ.isom k }
  exact L.inner_map_map a b
end GlobalTheory.DoublingVanish
