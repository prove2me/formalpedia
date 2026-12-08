-- Prove2me | Definitions.hex_50.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCuspImageOfSplitInvariant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCuspImageOfSplitInvariant
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T00:16:50.200873+00:00
-- url     : https://prove2.me/theorems/50fd57d4-6d37-5a04-bd2c-26fe99cefda8
-- title:
--   Has Cusp Image Of Split Invariant
-- statement:
--   Definitions and structural lemmas for Has Cusp Image Of Split Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasCuspImageOfSplitInvariant.lean

import Mathlib
import Definitions.hex_26.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChiDetSplitCentre
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.L2.Host
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open scoped InnerProductSpace
namespace GlobalTheory.CuspQuot
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable {μ : Measure (GA E a)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
end GlobalTheory.CuspQuot
end


