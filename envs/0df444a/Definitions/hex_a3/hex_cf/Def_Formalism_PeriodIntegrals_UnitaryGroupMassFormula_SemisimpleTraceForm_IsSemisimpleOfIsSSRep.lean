-- Prove2me | Definitions.hex_a3.hex_cf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_IsSemisimpleOfIsSSRep
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_IsSemisimpleOfIsSSRep
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T17:31:26.594067+00:00
-- url     : https://prove2.me/theorems/a3cf5b2c-55fd-4936-b713-0ac1a0633abf
-- title:
--   Is Semisimple Of Is SSRep
-- statement:
--   Definitions and structural lemmas for Is Semisimple Of Is SSRep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemisimpleTraceForm/IsSemisimpleOfIsSSRep.lean

import Mathlib
import Definitions.hex_8c.hex_80.Def_Formalism_PeriodIntegrals_SSAscent
import Definitions.hex_96.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_TraceNilStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PI.SSAscent.UnitaryGroupMassFormula
open PI.SSAscent
open Matrix
section Bridge
variable {k : Type} [Field k] {a : ℕ}
def stabAlg (W : Submodule k (Fin a → k)) : Subalgebra k (Matrix (Fin a) (Fin a) k) where
  carrier := {x | ∀ v ∈ W, x *ᵥ v ∈ W}
  mul_mem' := by
    intro x y hx hy v hv
    rw [← Matrix.mulVec_mulVec]
    exact hx _ (hy v hv)
  add_mem' := by
    intro x y hx hy v hv
    rw [Matrix.add_mulVec]
    exact W.add_mem (hx v hv) (hy v hv)
  algebraMap_mem' := by
    intro c v hv
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact W.smul_mem c hv
instance towerSub (A : Subalgebra k (Matrix (Fin a) (Fin a) k)) :
    IsScalarTower k A (Fin a → k) where
  smul_assoc c x v := by
    change ((c • x : A) : Matrix (Fin a) (Fin a) k) *ᵥ v = c • ((x : Matrix (Fin a) (Fin a) k) *ᵥ v)
    rw [Subalgebra.coe_smul, Matrix.smul_mulVec]
theorem smul_sub_def (A : Subalgebra k (Matrix (Fin a) (Fin a) k)) (x : A) (v : Fin a → k) :
    x • v = (x : Matrix (Fin a) (Fin a) k) *ᵥ v := rfl
def liftSub (A : Subalgebra k (Matrix (Fin a) (Fin a) k)) (W : Submodule k (Fin a → k))
    (h : A ≤ stabAlg W) : Submodule A (Fin a → k) where
  carrier := W
  add_mem' := W.add_mem
  zero_mem' := W.zero_mem
  smul_mem' x v hv := by
    rw [smul_sub_def]
    exact h x.2 v hv
end Bridge
end PI.SSAscent.UnitaryGroupMassFormula


