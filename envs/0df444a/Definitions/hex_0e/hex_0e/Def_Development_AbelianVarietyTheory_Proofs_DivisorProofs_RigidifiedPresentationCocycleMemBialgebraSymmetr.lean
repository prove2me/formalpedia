-- Prove2me | Definitions.hex_0e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedPresentationCocycleMemBialgebraSymmetr
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedPresentationCocycleMemBialgebraSymmetr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T15:59:06.593591+00:00
-- url     : https://prove2.me/theorems/0e0e34a7-1a43-5907-9694-910fa89653a9
-- title:
--   Rigidified Presentation Cocycle Mem Bialgebra Symmetr
-- statement:
--   Definitions and structural lemmas for Rigidified Presentation Cocycle Mem Bialgebra Symmetr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidifiedPresentationCocycleMemBialgebraSymmetr.lean

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_c2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleTensorLiftApplyEqTwoPointValueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PtExt
end GlobalTheory.PtExt


