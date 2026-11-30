-- Prove2me | Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
-- name    : CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:45:43.498412+00:00
-- url     : https://prove2.me/theorems/70fcc08b-b6af-4cc8-8665-f3d1e0592f9b
-- title:
--   NFModel
-- statement:
--   Definitions and structural lemmas for NFModel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFModel.lean

import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
section Gshift
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
end Gshift
section model
variable {P : M.Par} {L : LevelData (MA.A P (MA.DQ P)) P.r}
def BB (P : M.Par) (L : LevelData (MA.A P (MA.DQ P)) P.r) : Subalgebra ℂ (MA.A P (MA.DQ P)) :=
  Algebra.adjoin ℂ (MA.bddSet P L)
def MulBy (a : MA.A P (MA.DQ P)) (φ : MA.Qp P.r P.TT → ℂ) : Prop :=
  ∀ f ρ q, MA.evQ P (MA.actA P a f ρ) q = φ q * MA.evQ P (f ρ) q
end model
end
end Formalism.FourierDecayAlt.P.NormalFormRelations


