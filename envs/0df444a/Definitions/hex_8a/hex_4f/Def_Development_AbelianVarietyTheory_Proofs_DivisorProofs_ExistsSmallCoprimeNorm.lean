-- Prove2me | Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmallCoprimeNorm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmallCoprimeNorm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:47:12.443018+00:00
-- url     : https://prove2.me/theorems/8a4f74d0-52db-57e5-87cb-45f82255d691
-- title:
--   Exists Small Coprime Norm
-- statement:
--   Definitions and structural lemmas for Exists Small Coprime Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmallCoprimeNorm.lean

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_d0.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ExistsSmallMemIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SmallNorm
open Module
end GlobalTheory.SmallNorm


