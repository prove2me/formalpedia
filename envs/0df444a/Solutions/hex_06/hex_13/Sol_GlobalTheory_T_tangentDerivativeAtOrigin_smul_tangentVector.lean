-- Prove2me | solution 1 for GlobalTheory.T.tangentDerivativeAtOrigin_smul_tangentVector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:59:20.530239+00:00
-- url     : https://prove2.me/submissions/a53260cc-754d-44b2-9290-8d9eb69ebc6c

import Mathlib
import Definitions.hex_b1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentDerivativeAtOriginSmulTangentVector
import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_fe.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalRingDualNumber
import Definitions.hex_2a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentDerivativeAtOriginSmulTangentVectorStatement
import Theorems.hex_f5.hex_00.Thm_GlobalTheory_CoordsOrigin_tanDer_smul
import Theorems.hex_c1.hex_72.Thm_GlobalTheory_ThetaFn_IsPullConst_origin
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.Heat GlobalTheory.FormalOrigin
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CoordsOrigin
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsLocalRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (r : R) (v : TanM (𝟙 (Sp R)) G) (f : G.left.presheaf.stalk (origin G)), tanDer G (r • v) f = r * tanDer G v f := by
  first | exact @GlobalTheory.CoordsOrigin.tanDer_smul | exact GlobalTheory.CoordsOrigin.tanDer_smul | (intros; apply GlobalTheory.CoordsOrigin.tanDer_smul <;> assumption)
end _root_.GlobalTheory.T
