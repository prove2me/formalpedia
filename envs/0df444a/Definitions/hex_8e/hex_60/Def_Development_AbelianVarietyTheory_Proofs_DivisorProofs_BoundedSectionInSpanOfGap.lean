-- Prove2me | Definitions.hex_8e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedSectionInSpanOfGap
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedSectionInSpanOfGap
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T16:03:11.389925+00:00
-- url     : https://prove2.me/theorems/8e609514-7367-5028-b6e3-060d8de4e1d0
-- title:
--   Bounded Section In Span Of Gap
-- statement:
--   Definitions and structural lemmas for Bounded Section In Span Of Gap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedSectionInSpanOfGap.lean

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_ff.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_CuspStatementPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.GramDeterminantReal ReciprocityTheory.ChartRestriction.G.FD.PositiveMinorUnits
  ReciprocityTheory.ChartRestriction.G.FD.MajorantFamilyNorms ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.FactorialDivisibilityBounds
noncomputable section
namespace GlobalTheory.SepCusp
variable {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] {r : ℕ} (X : Data E r)
end GlobalTheory.SepCusp


