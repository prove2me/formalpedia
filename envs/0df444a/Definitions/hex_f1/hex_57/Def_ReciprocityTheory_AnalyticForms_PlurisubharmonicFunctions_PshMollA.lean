-- Prove2me | Definitions.hex_f1.hex_57.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMollA
-- name    : ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMollA
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:18:24.0518+00:00
-- url     : https://prove2.me/theorems/f1578eee-e638-460a-b07d-e2ecbd0da0cf
-- title:
--   Psh Moll A
-- statement:
--   Definitions and structural lemmas for Psh Moll A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PlurisubharmonicFunctions/PshMollA.lean

import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.AnForm.A
open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Convolution
noncomputable section
variable {D : ℕ}
section Scaled
variable (ρ : Mollifier D)
end Scaled
end
end ReciprocityTheory.AnForm.A


