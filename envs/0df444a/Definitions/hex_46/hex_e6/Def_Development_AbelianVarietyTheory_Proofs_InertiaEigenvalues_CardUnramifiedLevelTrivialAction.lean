-- Prove2me | Definitions.hex_46.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardUnramifiedLevelTrivialAction
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardUnramifiedLevelTrivialAction
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T12:02:41.566979+00:00
-- url     : https://prove2.me/theorems/46e6af3f-afa1-4184-bfc5-479da91ad704
-- title:
--   Card Unramified Level Trivial Action
-- statement:
--   Definitions and structural lemmas for Card Unramified Level Trivial Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardUnramifiedLevelTrivialAction.lean

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_a5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteCardTorsionLevelFractionRingQuot
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_1b.hex_cd.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnramA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
noncomputable section
namespace GlobalTheory.ShapeNeg
def LCHomLev {O : Type} [CommRing O] {G : Type} [Group G] [TopologicalSpace G] (M : Type)
    [AddCommGroup M] [Module O M] (c : O) (I : Subgroup G) : Type :=
  {f : G → Lev M c // IsLocallyConstant f ∧ (∀ a b, f (a * b) = f a + f b) ∧ ∀ g ∈ I, f g = 0}
section Triv
variable {O : Type} [CommRing O] {G : Type} [Group G] {M : Type} [AddCommGroup M] [Module O M]
variable [TopologicalSpace G]
end Triv
section H1Triv
variable {R : Type} [CommRing R] {Γ : Type} [Group Γ] [TopologicalSpace Γ] {N : Type}
  [AddCommGroup N] [Module R N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [ContinuousConstSMul R N]
end H1Triv
end GlobalTheory.ShapeNeg


