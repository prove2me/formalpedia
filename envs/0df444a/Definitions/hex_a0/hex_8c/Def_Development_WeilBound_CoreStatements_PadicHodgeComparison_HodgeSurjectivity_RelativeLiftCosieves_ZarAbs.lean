-- Prove2me | Definitions.hex_a0.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarAbs
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarAbs
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:50:10.975806+00:00
-- url     : https://prove2.me/theorems/a08c6cb4-b384-561e-b4f3-cb3e55888497
-- title:
--   Zar Abs
-- statement:
--   Definitions and structural lemmas for Zar Abs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/ZarAbs.lean

import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris
namespace CrystallineSemistableComparison.Onto
open Pb HT
section General
universe w u v
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R)
end General
variable {K : Type} [CommRing K] {Z : Scheme.{0}}
abbrev StT (q : Z ⟶ Spec (CommRingCat.of K)) (s : ℕ) (𝒱 : Set Z.Opens) : ObjectProperty (Thick (smFun Z q)) :=
  St (γ := dividedPowersBot K) (p := 0) (q := q) (κ := Ideal.Quotient.mk ⊥) (TF 1 s) 𝒱
abbrev StA (q : Z ⟶ Spec (CommRingCat.of K)) (𝒱 : Set Z.Opens) : ObjectProperty (Thick (smFun Z q)) :=
  St (γ := dividedPowersBot K) (p := 0) (q := q) (κ := Ideal.Quotient.mk ⊥) ⊤ 𝒱
theorem stT_le_stA (q : Z ⟶ Spec (CommRingCat.of K)) (s : ℕ) (𝒱 : Set Z.Opens) : StT q s 𝒱 ≤ StA q 𝒱 :=
  fun _ hT => ⟨trivial, hT.2⟩
end CrystallineSemistableComparison.Onto
end


