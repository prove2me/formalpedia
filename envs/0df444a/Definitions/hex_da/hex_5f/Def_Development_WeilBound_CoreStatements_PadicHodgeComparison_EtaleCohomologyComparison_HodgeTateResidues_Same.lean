-- Prove2me | Definitions.hex_da.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_Same
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_Same
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:09:39.237335+00:00
-- url     : https://prove2.me/theorems/da5fa33e-fc7e-5b26-83bd-54567067abbc
-- title:
--   Same
-- statement:
--   Definitions and structural lemmas for Same, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/Same.lean

import Mathlib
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
open Module
namespace CrystallineSemistableComparison.HT.H2
variable {K B B' E : Type} [Field K] [CommRing B] [CommRing B'] [CommRing E] [Algebra K B] [Algebra K B']
  {V V' V'' : ℕ → Type 1} [∀ a, AddCommGroup (V a)] [∀ a, Module K (V a)] [∀ a, AddCommGroup (V' a)] [∀ a, Module K (V' a)]
  [∀ a, AddCommGroup (V'' a)] [∀ a, Module K (V'' a)]
  {W : Type 1} [AddCommGroup W] [Module B W]
structure ACo (θ : B →+* E) (μ : ∀ a, V a →ₛₗ[algebraMap K B] W) (r : ℕ) (co : W →+ ∀ a, Dual K (V a) →+ E) : Prop where
  smul : ∀ (b : B) w a φ, co (b • w) a φ = θ b * co w a φ
  same : ∀ a ≤ r, ∀ y φ, co (μ a y) a φ = θ (algebraMap K B (φ y))
  diff : ∀ a a', a ≠ a' → ∀ y, co (μ a' y) a = 0
  span : Submodule.span B {w : W | ∃ a ≤ r, ∃ y, w = μ a y} = ⊤
end CrystallineSemistableComparison.HT.H2


