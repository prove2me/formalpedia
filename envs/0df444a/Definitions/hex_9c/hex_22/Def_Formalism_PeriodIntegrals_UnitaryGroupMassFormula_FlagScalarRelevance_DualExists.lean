-- Prove2me | Definitions.hex_9c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExists
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExists
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T18:14:01.613564+00:00
-- url     : https://prove2.me/theorems/9c22efb4-9b31-45ff-97da-0e66bd59e967
-- title:
--   Dual Exists
-- statement:
--   Definitions and structural lemmas for Dual Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/DualExists.lean

import Mathlib
import Definitions.hex_0a.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_IdCell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.FRS
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.IdCell
def DualExists : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (S : HSpace E) (m : ℕ) (u : Fin m → S.V),
    LinearIndependent E u → ∀ t : Fin m → E, ∃ v : S.V, ∀ k : Fin m, S.hT (u k) v = t k
def CoefAdd : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (S : HSpace E) (r : ℕ) (T : E)
    (F : FlagG S r T) (x y : S.V) (k : Fin r), x ∈ F.X → y ∈ F.X →
    F.coefX (x + y) k = F.coefX x k + F.coefX y k
def CoefSmul : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (S : HSpace E) (r : ℕ) (T : E)
    (F : FlagG S r T) (a : E) (x : S.V) (k : Fin r), x ∈ F.X →
    F.coefX (a • x) k = a * F.coefX x k
def CoefE : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (S : HSpace E) (r : ℕ) (T : E)
    (F : FlagG S r T) (j k : Fin r), F.coefX (F.e j) k = if j = k then 1 else 0
def CoefLow : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (S : HSpace E) (r : ℕ) (T : E)
    (F : FlagG S r T) (a : ℕ) (x : S.V) (k : Fin r), x ∈ F.Xa a → a ≤ k.val → F.coefX x k = 0
end PI.FRS


