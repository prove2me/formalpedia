-- Prove2me | Definitions.hex_b0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasCompactSupportDescend
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasCompactSupportDescend
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T05:28:58.395441+00:00
-- url     : https://prove2.me/theorems/b09f5df3-2190-5be9-b0a7-c768eb72ec12
-- title:
--   Has Compact Support Descend
-- statement:
--   Definitions and structural lemmas for Has Compact Support Descend, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasCompactSupportDescend.lean

import Mathlib
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_ec.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientInvariantMeasureExistsUniqueUnimodular
import Definitions.hex_8f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarIsMulRightInvariant
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Topology
open scoped Pointwise
namespace GlobalTheory.LocLanglands.InvInt
section General
variable {G : Type} [Group G] (H : Subgroup G)
def descend : (G → ℂ) →ₗ[ℂ] (G ⧸ H → ℂ) where
  toFun f q := f (q.out)⁻¹
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
variable {H}
variable [TopologicalSpace G] [IsTopologicalGroup G]
end General
open GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
end GlobalTheory.LocLanglands.InvInt


