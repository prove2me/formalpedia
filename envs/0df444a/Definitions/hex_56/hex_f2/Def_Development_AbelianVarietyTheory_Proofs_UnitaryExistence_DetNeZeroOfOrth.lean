-- Prove2me | Definitions.hex_56.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetNeZeroOfOrth
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetNeZeroOfOrth
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:44:47.159559+00:00
-- url     : https://prove2.me/theorems/56f2a524-2319-4f59-9487-b804190ba22c
-- title:
--   Det Ne Zero Of Orth
-- statement:
--   Definitions and structural lemmas for Det Ne Zero Of Orth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/DetNeZeroOfOrth.lean

import Mathlib
import Definitions.hex_aa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProbabilityMeasureAutQuotientNormalized
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_77.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OrthoStatementPf
import Definitions.hex_8a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LintegralUnfoldArithmeticQuotientDoubleCosetsStatement
import Definitions.hex_d5.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitFrameRealUnitaryOrbitGramRigidStatement
import Definitions.hex_0b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDiscreteArithGroupImageRealUnitaryStatement
import Definitions.hex_87.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMeasurePreservingFrameChangeProportionalHeStatement
import Theorems.hex_02.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_inv
import Theorems.hex_8d.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_mul
import Theorems.hex_d3.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_one
import Theorems.hex_49.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_rmul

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
namespace GlobalTheory.PeterssonCompare
open MeasureTheory Topology Matrix NumberField ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume
open ReciprocityTheory.ChartRestriction.G.AR.Up.FundSetPf (lact_mul lact_one lact_rmul lact_inv)
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
section Rel
variable {Comp : Type} (X : Comp → Data E r)
def SameOrb (p q : Σ k, Frame (X k).Ψ r) : Prop := ∃ γ ∈ (X p.1).Γ, q = ⟨p.1, lact γ p.2⟩
end Rel
end GlobalTheory.PeterssonCompare


