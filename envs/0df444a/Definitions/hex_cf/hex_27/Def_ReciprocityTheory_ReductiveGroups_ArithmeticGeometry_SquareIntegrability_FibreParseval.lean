-- Prove2me | Definitions.hex_cf.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FibreParseval
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FibreParseval
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T12:15:08.388815+00:00
-- url     : https://prove2.me/theorems/cf27b440-69e7-5392-b976-2b1ab672ddef
-- title:
--   Fibre Parseval
-- statement:
--   Definitions and structural lemmas for Fibre Parseval, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/FibreParseval.lean

import Definitions.hex_e8.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModePointwiseBound
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.ChartRestriction.G.I2
open NumberField MeasureTheory Col
noncomputable section
variable {E : Type} [Field E] [NumberField E]
namespace ZM
variable [IsCMField E] {X : PT E} {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)}
end ZM
end
end ReciprocityTheory.ChartRestriction.G.I2


