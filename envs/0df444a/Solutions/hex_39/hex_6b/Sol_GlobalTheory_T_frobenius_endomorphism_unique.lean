-- Prove2me | solution 1 for GlobalTheory.T.frobenius_endomorphism_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:52:43.582111+00:00
-- url     : https://prove2.me/submissions/8430666c-107d-4a41-9b8f-6c80c631a9f7

import Mathlib
import Definitions.hex_dc.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusEndomorphismUnique
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_b8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusEndomorphismUniqueStatement
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_aa.hex_56.Thm_GlobalTheory_AV_AbVar_frob_isFrob_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [Fintype K] (A : AbVar K), IsFrob (frob A) ∧ ∀ π : End A, IsFrob π → π = frob A := by
  first | exact @GlobalTheory.AV.AbVar.frob_isFrob_unique | exact GlobalTheory.AV.AbVar.frob_isFrob_unique | (intros; apply GlobalTheory.AV.AbVar.frob_isFrob_unique <;> assumption)
end _root_.GlobalTheory.T
