-- Prove2me | Definitions.hex_a7.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsWeightedEquationsPresentingKer
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsWeightedEquationsPresentingKer
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T13:24:58.757912+00:00
-- url     : https://prove2.me/theorems/a7ef74f4-1ecf-5006-a779-20b7f1eae654
-- title:
--   Exists Weighted Equations Presenting Ker
-- statement:
--   Definitions and structural lemmas for Exists Weighted Equations Presenting Ker, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/ExistsWeightedEquationsPresentingKer.lean

import Definitions.hex_3c.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_AbsDefs
import Definitions.hex_2c.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_HomogSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia.Abs
noncomputable def pad {O σ : Type} [CommRing O] [Fintype σ] {wt : σ → ℤ} {j : ℤ} {b : ℕ}
    (f : Fin b → MvPowerSeries σ O) (hf : ∀ i, f i ∈ wtPart O wt j) (n : ℕ) (k : Fin n) : FA O wt :=
  if h : k.val < b then mkF (f ⟨k.val, h⟩) (hf _) else 0


