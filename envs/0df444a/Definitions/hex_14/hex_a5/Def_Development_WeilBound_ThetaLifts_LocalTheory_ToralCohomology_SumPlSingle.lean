-- Prove2me | Definitions.hex_14.hex_a5.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_SumPlSingle
-- name    : Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_SumPlSingle
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T21:19:59.298604+00:00
-- url     : https://prove2.me/theorems/14a5ddfb-936f-5439-a549-437ef09bb12d
-- title:
--   Sum Pl Single
-- statement:
--   Definitions and structural lemmas for Sum Pl Single, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/SumPlSingle.lean

import Definitions.hex_40.hex_1c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ShiftLow
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open FockH1Action PositivityTheory.KReal Polynomial
open scoped TensorProduct
namespace PositivityTheory.ThKG.CayleyTransformDarboux
variable {r s : ℕ}
def hD : Ix r s → ℝ
  | .inl i => -(i : ℝ)
  | .inr i => -(i : ℝ)
def one {M : Type} [AddCommGroup M] [Module ℂ M] (act : Mat r s →ₗ[ℂ] Module.End ℂ M) :
    (Unit → Mat r s) →ₗ[ℂ] Module.End ℂ M := act ∘ₗ LinearMap.proj ()
structure HWMod {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module ℂ M]
    (act : (ι → Mat r s) →ₗ[ℂ] Module.End ℂ M) (Λ : ι → Ix r s → ℂ) (f : M) : Prop where
  lie : Lie act
  wt : ∀ w a, act (un w a a) f = Λ w a • f
  pos : ∀ w a b, posC a b → act (un w a b) f = 0
  gen : ∀ W : Submodule ℂ M, f ∈ W → St act ⊤ W → W = ⊤
  one : ∀ u, (∀ w a, act (un w a a) u = Λ w a • u) → (∀ w a b, posC a b → act (un w a b) u = 0) → ∃ c : ℂ, u = c • f
end PositivityTheory.ThKG.CayleyTransformDarboux
end


