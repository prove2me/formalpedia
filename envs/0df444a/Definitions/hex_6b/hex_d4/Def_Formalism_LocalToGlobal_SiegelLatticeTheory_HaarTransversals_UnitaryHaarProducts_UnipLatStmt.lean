-- Prove2me | Definitions.hex_6b.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatStmt
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatStmt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T14:25:05.379222+00:00
-- url     : https://prove2.me/theorems/6bd43fb8-05fd-5e39-9d85-39ac4b7bfa17
-- title:
--   Unip Lat Stmt
-- statement:
--   Definitions and structural lemmas for Unip Lat Stmt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipLatStmt.lean

import Mathlib
import Definitions.hex_09.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting
namespace Formalism.L2.SG.Pf.UnipB
open Formalism.L2.SG.Pf.Unip
def LatStepP {D : D7} (X : HidaSetting D) : Prop :=
  ∀ tY : ℕ, 0 < tY → ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ (k : ℕ), 1 ≤ k → ∀ (P : InfinitePlace X.B.I.F → Matrix (Kap X) (Kap X) ℂ),
    (∀ v, InPat (lvk X) k (P v)) → (∀ v, (P v)ᴴ * JBv X v = -(JBv X v * P v)) →
    ∃ Y : Matrix (Kap X) (Kap X) X.B.I.E, InPat (lvk X) k Y ∧ Yᴴ * JB X = -(JB X * Y) ∧ IntDiv tY Y ∧
      ∀ v i j, ‖(P v - Y.map (X.B.I.φ v)) i j‖ ≤ ρ
def LatStepC : Prop := ∀ (D : D7) (X : HidaSetting D), LatStepP X
end Formalism.L2.SG.Pf.UnipB


