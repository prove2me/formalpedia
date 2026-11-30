-- Prove2me | Definitions.hex_5d.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_ModelLoc
-- name    : CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_ModelLoc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T06:05:18.649592+00:00
-- url     : https://prove2.me/theorems/5dfccf65-0977-576a-b331-0974f38858bc
-- title:
--   Model Loc
-- statement:
--   Definitions and structural lemmas for Model Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/ModelLoc.lean

import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Theorems.hex_3b.hex_92.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_actA_add
import Theorems.hex_ab.hex_fc.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_actA_mul
import Theorems.hex_40.hex_2d.Thm_Formalism_FourierDecayAlt_P_CutMP_jdh_actA_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
variable {P : M.Par}
def Loc (a : MA.A P (MA.DQ P)) : Prop :=
  ∀ (U : Set (MA.E P.r)), IsOpen U → ∀ f : M.Ty P → MA.SmQ P.r P.TT,
    (∀ ρ (q : MA.Qp P.r P.TT), q.1 ∈ U → MA.evQ P (f ρ) q = 0) →
    ∀ ρ (q : MA.Qp P.r P.TT), q.1 ∈ U → MA.evQ P (MA.actA P a f ρ) q = 0
def locAlg (P : M.Par) : Subalgebra ℂ (MA.A P (MA.DQ P)) where
  carrier := {a | Loc a}
  mul_mem' {a b} ha hb U hU f hf := by
    rw [Gauge.actA_mul]; exact ha U hU _ (hb U hU f hf)
  add_mem' {a b} ha hb U hU f hf ρ q hq := by
    rw [Gauge.actA_add]
    show MA.evQ P (MA.actA P a f ρ) q + MA.evQ P (MA.actA P b f ρ) q = 0
    rw [ha U hU f hf ρ q hq, hb U hU f hf ρ q hq, add_zero]
  algebraMap_mem' c U _ f hf ρ q hq := by
    rw [Algebra.algebraMap_eq_smul_one, act_smul, jdh_actA_one]
    show c * MA.evQ P (f ρ) q = 0
    rw [hf ρ q hq, mul_zero]
def evA (q : MA.Qp P.r P.TT) : MA.SmQ P.r P.TT →+ ℂ where
  toFun f := MA.evQ P f q
  map_zero' := rfl
  map_add' _ _ := rfl
variable {L : LevelData (MA.A P (MA.DQ P)) P.r}
end
end Formalism.FourierDecayAlt.P.NormalFormRelations


