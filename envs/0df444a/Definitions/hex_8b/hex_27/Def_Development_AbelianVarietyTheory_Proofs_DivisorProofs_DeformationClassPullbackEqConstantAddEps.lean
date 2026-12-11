-- Prove2me | Definitions.hex_8b.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeformationClassPullbackEqConstantAddEps
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeformationClassPullbackEqConstantAddEps
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T22:00:29.295837+00:00
-- url     : https://prove2.me/theorems/8b27b676-a399-5f35-a3d9-81cc5fac0bda
-- title:
--   Deformation Class Pullback Eq Constant Add Eps
-- statement:
--   Definitions and structural lemmas for Deformation Class Pullback Eq Constant Add Eps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeformationClassPullbackEqConstantAddEps.lean

import Definitions.hex_75.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapCompDualMap
import Definitions.hex_92.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerMatrixUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CechKS
open GlobalTheory.Published GlobalTheory.Published.AbelianDeRham
end GlobalTheory.CechKS


