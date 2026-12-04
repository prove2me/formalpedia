-- Prove2me | Definitions.hex_ae.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmFnAndKilledFnOfHolFn
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmFnAndKilledFnOfHolFn
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T13:36:05.78639+00:00
-- url     : https://prove2.me/theorems/ae51dd9c-c1f7-5b88-9255-94c5751164a2
-- title:
--   Sm Fn And Killed Fn Of Hol Fn
-- statement:
--   Definitions and structural lemmas for Sm Fn And Killed Fn Of Hol Fn, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmFnAndKilledFnOfHolFn.lean

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolDict.HolTo
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
def SmE {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → ι → Mt n) : Prop :=
  ∀ σ a b, ContDiff ℝ ∞ fun t => F t σ a b
def tang (τ : ι) (u x : ι → Mt n) : Mt n →ₗ[ℂ] (ι → Fin n → Fin n → ℂ) where
  toFun X := fun σ => (u σ * (Pi.single τ X : ι → Mt n) σ * x σ : Mt n)
  map_add' X Y := by
    funext σ
    change (_ : Mt n) = (_ : Mt n) + (_ : Mt n)
    rw [Pi.single_add, Pi.add_apply, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    funext σ
    change (_ : Mt n) = c • (_ : Mt n)
    rw [Pi.single_smul', Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul]
end GlobalTheory.HolDict.HolTo


