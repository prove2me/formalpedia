-- Prove2me | solution 1 for P2M_GroundTheory_Global_isGenPt_liftPt__8daffd77064e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:07:35.792677+00:00
-- url     : https://prove2.me/submissions/d6460c65-803f-49b7-b101-0b6359a8a84c

import Mathlib
import Definitions.hex_08.hex_cc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionEval
import Definitions.hex_d2.hex_9d.Def_GroundTheory_GlobalFields_ComplexMultiplication_RespectsAddUniversal
import Definitions.hex_9d.hex_27.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChange
import Definitions.hex_ff.hex_a9.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionRespectsAdd
import Theorems.hex_00.hex_19.Thm_P2M_GroundTheory_Global_transOver_liftPt__864775c9be68

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped Polynomial.Bivariate
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
variable [DecidableEq (ResidueField (gaussRing (gaussCurve W W)))]
variable [W.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution : IsGenPt (W.baseChange K) (liftPt₂ K W) := (transOver_liftPt₂ K W).isGenPt
end GroundTheory.Global
