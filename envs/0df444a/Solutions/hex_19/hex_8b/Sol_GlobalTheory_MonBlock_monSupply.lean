-- Prove2me | solution 1 for GlobalTheory.MonBlock.monSupply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:49:28.898815+00:00
-- url     : https://prove2.me/submissions/d6032830-36ab-47e3-99b5-e5cf809c6206

import Mathlib
import Definitions.hex_b8.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_ContentLargeFromSupplies
import Definitions.hex_9e.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_ContentZeroAt
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_08.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ProdFactorialDiag
import Definitions.hex_c4.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CharacterBlocksAttainBound
import Definitions.hex_53.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MonomialBlockSupplyBothTypings
import Theorems.hex_c5.hex_6c.Thm_GlobalTheory_MonBlock_core
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_0a.hex_ab.Thm_GlobalTheory_CharBlock_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open GlobalTheory GlobalTheory.MonBlock
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds MvPowerSeries GlobalTheory.MinorGerm
variable {C : Type} [Field C]
variable {V : VF C} {d : ℕ}
variable {I J : Fin 2 → Type} [∀ g, Fintype (I g)] [∀ g, Fintype (J g)]
variable [NeZero d]
namespace GlobalTheory.MonBlock
theorem _root_.solution : MONSupply ∧ RF.MONSupply := by
  constructor
  · intro C _ V d _ I J _ _ X F g e N
    obtain ⟨S, t, ht, gr, hgr, h1, h2⟩ :=
      core X g (X.rk g) (F.en g) (F.en_inj g) (F.en_ty g) e N
    exact ⟨⟨S, t, ht, gr, hgr, h1⟩, fun h => ⟨S, t, ht, gr, hgr, h2 h⟩⟩
  · intro C _ V d _ I J _ _ X F g e N
    obtain ⟨S, t, ht, gr, hgr, h1, h2⟩ :=
      core X g (X.rkF g) (F.en g) (F.en_inj g) (F.en_ty g) e N
    exact ⟨⟨S, t, ht, gr, hgr, h1⟩, fun h => ⟨S, t, ht, gr, hgr, h2 h⟩⟩
end GlobalTheory.MonBlock
