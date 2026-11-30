-- Prove2me | Definitions.hex_b0.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InertPrimeValueLePlanBlocks
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_InertPrimeValueLePlanBlocks
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:08:33.11676+00:00
-- url     : https://prove2.me/theorems/b0b3c537-f8c5-47dd-9d45-f94ecf0b14f4
-- title:
--   Inert Prime Value Le Plan Blocks
-- statement:
--   Definitions and structural lemmas for Inert Prime Value Le Plan Blocks, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/InertPrimeValueLePlanBlocks.lean

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_ba.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LevelsUsedBalancedValueOrbitSumsStatement
import Definitions.hex_c4.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CharacterBlocksAttainBoundStatement
import Definitions.hex_53.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MonomialBlockSupplyBothTypings
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.DIV Formalism.L2.Pj Formalism.BasicNotions GlobalTheory.GoodDepth NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators
namespace GlobalTheory.PlanValue
variable {C : Type} [Field C] {V : VF C} {d : ℕ} [NeZero d] {I J : Fin 2 → Type}
  [∀ g, Fintype (I g)] [∀ g, Fintype (J g)]
def rst (n : ℕ) (ga : Fin 2 → ZMod d → ℕ → ℕ) (g : Fin 2) (a : ZMod d) (k : ℕ) : ℕ :=
  if g = RF.bg a ∧ k = n then 0 else ga g a k
noncomputable def supp {l : ℕ} {W : ZMod d → ℕ} (p : Plan l d W) : Finset (ZMod d × ℕ) :=
  (Finset.univ ×ˢ oddLevels d).filter fun x => p.y x.1 x.2 ≠ 0
noncomputable def blocks {W : ZMod d → ℕ} (X : RowData C V d I J) (p : Plan V.l d W) (ga : Fin 2 → ZMod d → ℕ → ℕ)
    (K : ℕ) : List (RF.GlobalTheory d × ℝ) :=
  (RF.GlobalTheory.mon 0 (rst X.n ga 0) K, (RF.monDegAll X 0 (rst X.n ga 0) K : ℝ) / ((V.l : ℝ) - 1)) ::
  (RF.GlobalTheory.mon 1 (rst X.n ga 1) K, (RF.monDegAll X 1 (rst X.n ga 1) K : ℝ) / ((V.l : ℝ) - 1)) ::
  (((Finset.univ : Finset (ZMod d)).toList.map fun a =>
      (RF.GlobalTheory.ch (RF.bg a) a (p.u a), RF.chBd V.l X.n X.m (p.u a))) ++
    ((supp p).toList.map fun x =>
      (RF.GlobalTheory.bi (RF.bg x.1) x.1 x.2 (p.y x.1 x.2), RF.blockBd V.l X.n X.m x.2 (p.y x.1 x.2))))
end GlobalTheory.PlanValue


