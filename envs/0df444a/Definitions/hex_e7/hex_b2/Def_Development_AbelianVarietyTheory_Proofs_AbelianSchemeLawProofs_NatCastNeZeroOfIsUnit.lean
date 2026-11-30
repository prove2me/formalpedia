-- Prove2me | Definitions.hex_e7.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NatCastNeZeroOfIsUnit
-- name    : Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NatCastNeZeroOfIsUnit
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T12:16:07.834036+00:00
-- url     : https://prove2.me/theorems/e7b2a500-5abf-4860-9912-ceb8e314d99c
-- title:
--   Nat Cast Ne Zero Of Is Unit
-- statement:
--   Definitions and structural lemmas for Nat Cast Ne Zero Of Is Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/NatCastNeZeroOfIsUnit.lean

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c4.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_AbelianSchemeLaw_MultiplicationEtaleTorsion
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.MulLawsCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationEtaleTorsion
def DualRefines {Y : Scheme.{0}} (M' M : LB Y) : Prop :=
  ∃ (e : M'.ι → M.ι) (hU : ∀ i, M'.U i ≤ M.U (e i)),
    ∀ i j, M'.g i j = (res (inf_le_inf (hU i) (hU j)) (M.g (e i) (e j)))⁻¹
variable {S : Scheme.{0}}
end GlobalTheory.MulLawsCompare


