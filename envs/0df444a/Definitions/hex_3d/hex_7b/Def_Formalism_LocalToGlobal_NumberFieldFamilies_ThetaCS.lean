-- Prove2me | Definitions.hex_3d.hex_7b.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCS
-- name    : Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCS
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T15:04:01.295944+00:00
-- url     : https://prove2.me/theorems/3d7b7721-157d-5262-9201-aacb8178a956
-- title:
--   Theta CS
-- statement:
--   Definitions and structural lemmas for Theta CS, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCS.lean

import Definitions.hex_b0.hex_65.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCI
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
namespace Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (θ : InfF D) (V : HSp D)
def Smo (φ : GA D V → ℂ) : Prop :=
  ∀ (k : ℕ) (τs : Fin k → D.what₂.Tau) (Xs : Fin k → Matrix (Fin V.rank) (Fin V.rank) ℂ),
    (∀ i, Xs i ∈ lieAt V (τs i)) → ∀ g,
      ContDiff ℝ ∞ fun t : Fin k → ℝ => φ (g * (List.ofFn fun i => oneP θ V (τs i) (Xs i) (t i)).prod)
variable {θ V}
theorem Smo.add {φ φ' : GA D V → ℂ} (h : Smo θ V φ) (h' : Smo θ V φ') : Smo θ V (φ + φ') :=
  fun k τs Xs hX g => (h k τs Xs hX g).add (h' k τs Xs hX g)
theorem Smo.smul {φ : GA D V → ℂ} (h : Smo θ V φ) (c : ℂ) : Smo θ V (c • φ) :=
  fun k τs Xs hX g => (h k τs Xs hX g).const_smul c
variable (θ V) in

def smoSub : Submodule ℂ (GA D V → ℂ) where
  carrier := {φ | Smo θ V φ}
  zero_mem' := fun _ _ _ _ _ => contDiff_const
  add_mem' := Smo.add
  smul_mem' := fun c _ h => h.smul c
end Formalism.L2.Fam.ThC
end


