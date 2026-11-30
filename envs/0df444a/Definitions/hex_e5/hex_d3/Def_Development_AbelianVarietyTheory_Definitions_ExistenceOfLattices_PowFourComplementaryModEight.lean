-- Prove2me | Definitions.hex_e5.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PowFourComplementaryModEight
-- name    : Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PowFourComplementaryModEight
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T09:36:33.713372+00:00
-- url     : https://prove2.me/theorems/e5d354e3-1165-426e-8153-00ff33ee10d8
-- title:
--   Pow Four Complementary Mod Eight
-- statement:
--   Definitions and structural lemmas for Pow Four Complementary Mod Eight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ExistenceOfLattices/PowFourComplementaryModEight.lean

import Mathlib
import Definitions.hex_eb.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_NormConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FrameUnif.Tests
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
end GlobalTheory.FrameUnif.Tests


