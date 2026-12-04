-- Prove2me | Definitions.hex_2d.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_KatzMessingTheorem_PullDSchMapId
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_KatzMessingTheorem_PullDSchMapId
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:09:42.631197+00:00
-- url     : https://prove2.me/theorems/2de9d4f0-b790-5bdb-8dcd-88c68edcd0fc
-- title:
--   Pull DSch Map Id
-- statement:
--   Definitions and structural lemmas for Pull DSch Map Id, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/KatzMessingTheorem/PullDSchMapId.lean

import Definitions.hex_3a.hex_3a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_KatzMessingTheorem_QFrobEqSchMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison GlobalTheory.LogCris DividedPowers
namespace CompanionTheory.KM.Cris
section General
variable (l : ℕ) [Fact l.Prime] {k : Type} [Field k] [CharP k l] [PerfectRing k l] {O : Type} [CommRing O] (ρ : O →+* k)
def mapId (F : B.Fn O) : B.Fn.Map F F := ⟨𝟙 _, fun h => h⟩
def mapComp {F F' F'' : B.Fn O} (u : B.Fn.Map F F') (v : B.Fn.Map F' F'') : B.Fn.Map F F'' where
  u := u.u ≫ v.u
  ov h := v.ov (u.ov h)
end General
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
end CompanionTheory.KM.Cris


