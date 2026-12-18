-- Prove2me | solution 1 for GlobalTheory.T.exists_monic_rat_charPoly_abelianVariety
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T22:07:31.406082+00:00
-- url     : https://prove2.me/submissions/3ac75fa9-519e-4a27-9386-175b7cf0a4a7

import Mathlib
import Definitions.hex_ae.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonicRatCharPolyAbelianVariety
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_d8.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonicRatCharPolyAbelianVarietyStatement
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_97.hex_19.Thm_GlobalTheory_charPolyRat
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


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
theorem _root_.solution : ∀ (K : Type) [Field K] (A : AbVar K) (f : End A), ∃ P : Polynomial ℚ, P.Monic ∧ P.natDegree = 2 * A.dim ∧ ∀ n : ℤ, P.eval (n : ℚ) = (deg (A := A) (B := A) ((n : End A) - f) : ℚ) := by
  first | (exact @GlobalTheory.charPolyRat) | (exact GlobalTheory.charPolyRat) | (intros; apply GlobalTheory.charPolyRat  <;> assumption)
end _root_.GlobalTheory.T
