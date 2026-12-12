-- Prove2me | Definitions.hex_73.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertDiagonalReal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertDiagonalReal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:02:17.127946+00:00
-- url     : https://prove2.me/theorems/73deee29-5ac2-5c39-baf3-42d2841b241d
-- title:
--   Appell Humbert Diagonal Real
-- statement:
--   Definitions and structural lemmas for Appell Humbert Diagonal Real, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppellHumbertDiagonalReal.lean

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_37.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertRealMultiplication
import Definitions.hex_85.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductAbelianUniformization
import Definitions.hex_fc.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAppellHumbertLineBundle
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.TorusRM
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.RiemInt
open GlobalTheory.RosatiAH GlobalTheory.AppellHumbertTrivial
variable {g : ℕ}
end GlobalTheory.RiemInt


