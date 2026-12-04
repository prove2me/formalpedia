-- Prove2me | solution 1 for GlobalTheory.GoodPartLevelForms.lvlE_lvlPr_vE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:14:58.677939+00:00
-- url     : https://prove2.me/submissions/29299723-0acb-4374-8116-7ba075e46b36

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_9d.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelIdempotentMulLevelProjMulGoodPartEq
import Theorems.hex_e8.hex_9b.Thm_Formalism_L2_DIV_BlockDat_lf_lvl_vE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.GoodPartLevelForms
namespace GlobalTheory.GoodPartLevelForms
theorem _root_.solution : ∀ {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type} (B : BlockDat K G Pl0) (ℓ : Lvl K G) (v0 : InfinitePlace K) (s : ℕ), BlockHyp B ℓ v0 s → B.S.lvlE B.r ℓ.P ℓ.ψ * B.S.lvlPr B.r ℓ.P ℓ.ψ * B.vE ℓ = B.vE ℓ := by
  intro K _ _ _ G _ _ Pl0 B ℓ v0 s h
  exact Formalism.L2.DIV.BlockDat.lf_lvl_vE h
end GlobalTheory.GoodPartLevelForms
