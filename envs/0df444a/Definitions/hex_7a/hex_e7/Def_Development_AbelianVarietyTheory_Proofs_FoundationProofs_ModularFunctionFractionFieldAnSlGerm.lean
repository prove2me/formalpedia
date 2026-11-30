-- Prove2me | Definitions.hex_7a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionFractionFieldAnSlGerm
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionFractionFieldAnSlGerm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T16:20:05.915302+00:00
-- url     : https://prove2.me/theorems/7ae7259c-312a-56b8-aff2-e589c8bad3e5
-- title:
--   Modular Function Fraction Field An Sl Germ
-- statement:
--   Definitions and structural lemmas for Modular Function Fraction Field An Sl Germ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModularFunctionFractionFieldAnSlGerm.lean

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_77.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmpPropsStatement
import Definitions.hex_00.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneGermRingHomAndRestrictStatement
import Definitions.hex_24.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoMobCodiscreteWithinStatement
import Definitions.hex_fb.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FractionFieldExtClosureInjectiveStatement
import Theorems.hex_d5.hex_16.Thm_GlobalTheory_T_tendsto_mob_codiscreteWithin_codiscreteWithin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
noncomputable section
namespace GlobalTheory.FN
def germCompMob (g : GQ) : Mero →+* Mero where
  toFun F := F.compTendsto (mob g) (GlobalTheory.T.tendsto_mob_codiscreteWithin_codiscreteWithin g)
  map_one' := rfl
  map_mul' F G := by
    induction F using Filter.Germ.inductionOn
    induction G using Filter.Germ.inductionOn
    rfl
  map_zero' := rfl
  map_add' F G := by
    induction F using Filter.Germ.inductionOn
    induction G using Filter.Germ.inductionOn
    rfl
end GlobalTheory.FN


