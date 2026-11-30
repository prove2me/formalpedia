-- Prove2me | Definitions.hex_f4.hex_5c.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_ModelPt
-- name    : CompanionTheory_AutomorphicTheory_NumberFieldModels_ModelPt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:40:01.617919+00:00
-- url     : https://prove2.me/theorems/f45c5810-2943-5dd0-a1bb-144c29bbb114
-- title:
--   Model Pt
-- statement:
--   Definitions and structural lemmas for Model Pt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/NumberFieldModels/ModelPt.lean

import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.MainStatements.NFTie
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants
noncomputable section
def NFModelPt : Prop :=
  ∀ (P : M.Par) (L : R.LevelData (MA.A P (MA.DQ P)) P.r), P.OK → MA.IsModelLevel P (MA.DQ P) L →
    ∀ l0 : ℕ, 1 ≤ l0 → l0 ≤ P.k → ∀ w : List C.Letter, KB.CutWord P l0 w → ∀ (a : Wd.Ix (Fin w.length)) (s : ℕ),
      ∃ (m : ℕ) (b : Fin m → MA.A P (MA.DQ P)) (u : Fin m → List (MA.A P (MA.DQ P))) (C : ℝ), 0 ≤ C ∧
        (∀ j, b j ∈ Submonoid.closure (MA.bddSet P L)) ∧
        (∀ j, (u j).length = w.length ∧ ∀ x ∈ u j, x ∈ MA.hatSet P L) ∧
        ∀ f g : M.Ty P → MA.SmQ P.r P.TT,
          (∀ ρ q, MA.evQ P (g ρ) q = ((MA.Gq P q ^ s : ℝ) : ℂ) * MA.evQ P (f ρ) q) → ∀ q : MA.Qp P.r P.TT,
          ∑ ρ, ‖MA.evQ P (MA.actA P (Formalism.FourierDecayAlt.P.NormalFormRelations.gM P l0 L (D.positionted w) a) g ρ) q‖ ^ 2 ≤
            C * MA.Gq P q ^ (2 * s) * (Complex.normSq ((∏ l, q.1.1 l) * q.1.2))⁻¹ ^ w.length *
              ∑ j, ∑ ρ, ‖MA.evQ P (MA.actA P (b j * (u j).prod) f ρ) q‖ ^ 2
end
end Formalism.MainStatements.NFTie


