-- Prove2me | Definitions.hex_66.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstOrderDeformationFormLiftValuesSub
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstOrderDeformationFormLiftValuesSub
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T19:02:38.289757+00:00
-- url     : https://prove2.me/theorems/664337f8-d040-54d9-8709-006d0d594b4d
-- title:
--   First Order Deformation Form Lift Values Sub
-- statement:
--   Definitions and structural lemmas for First Order Deformation Form Lift Values Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstOrderDeformationFormLiftValuesSub.lean

import Mathlib
import Definitions.hex_75.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapCompDualMap
import Definitions.hex_fd.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFormAbelianVarietyTranslateValueStatement
import Definitions.hex_fa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCrystallineFormLiftDifferenceEqSumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CechKS.LiftDiff
variable {K : Type} [Field K] {A : Over (Sp K)} [GrpObj A] {A' : Over (Sp (DualNumber K))} [GrpObj A']
  {i : A.left ⟶ A'.left}
end GlobalTheory.CechKS.LiftDiff


