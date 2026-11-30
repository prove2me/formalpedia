-- Prove2me | Definitions.hex_d0.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HFrame
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HFrame
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:39:04.881529+00:00
-- url     : https://prove2.me/theorems/d073065f-59ca-5bec-891c-a732dd2ce042
-- title:
--   HFrame
-- statement:
--   Definitions and structural lemmas for HFrame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/HFrame.lean

import Definitions.hex_f7.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PIW.MassDataColumns
open Matrix Formalism.FourierDecayAlt.S3
variable {A : Type} [CommRing A] {r k : ℕ}
def IsW (s : Idx r k) : Prop := ∃ i : Fin k, s = Sum.inr (Sum.inl (Sum.inl i))
abbrev wI (i : Fin k) : Idx r k := Sum.inr (Sum.inl (Sum.inl i))
section Field
variable {K : Type} [Field K] {r k : ℕ}
end Field
end PIW.MassDataColumns


