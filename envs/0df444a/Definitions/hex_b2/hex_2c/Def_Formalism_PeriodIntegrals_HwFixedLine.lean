-- Prove2me | Definitions.hex_b2.hex_2c.Def_Formalism_PeriodIntegrals_HwFixedLine
-- name    : Formalism_PeriodIntegrals_HwFixedLine
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T03:24:25.783292+00:00
-- url     : https://prove2.me/theorems/b22c0fdf-9fc1-453d-947e-6b4eb12ddfd8
-- title:
--   Hw Fixed Line
-- statement:
--   Definitions and structural lemmas for Hw Fixed Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/HwFixedLine.lean

import Mathlib
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_34.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinBranching_ExtremalFactsProofA
import Theorems.hex_94.hex_08.Thm_Formalism_GradedWeylDivisibility_hwMem
import Theorems.hex_a8.hex_07.Thm_PI_WGB_natW_anti_A

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.HwFix
open Formalism.BasicNotions Formalism.L2.DIV MvPolynomial
open scoped Matrix
section Stab
variable {n : ℕ} {ι : Type} [Fintype ι]
def MtwStable (lam : ι → DomWeight n) (S : Submodule ℂ (VV ℂ lam)) : Prop :=
  ∀ g : ι → GL (Fin n) ℂ, ∀ x ∈ S, rhoK lam g x ∈ S
def mtwHw (lam : ι → DomWeight n) : VV ℂ lam :=
  ⟨ten fun τ => extremal ℂ n (lam τ), Submodule.subset_span ⟨fun τ => extremal ℂ n (lam τ),
    fun τ => Formalism.GradedWeylDivisibility.hwMem ℂ n n le_rfl _ (PI.WGB.natW_anti_A (lam τ)), rfl⟩⟩
end Stab
def MtwUni {n : ℕ} {ι : Type} (g : ι → GL (Fin n) ℂ) : Prop :=
  ∀ τ, (∀ i j, j < i → ((g τ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j = 0) ∧
    ∀ i, ((g τ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i i = 1
def HwFixedEx : Prop :=
  ∀ (ι : Type) [Fintype ι] (n : ℕ) (lam : ι → DomWeight n) (S : Submodule ℂ (VV ℂ lam)), S ≠ ⊥ → MtwStable lam S →
    ∃ v ∈ S, v ≠ 0 ∧ ∀ g : ι → GL (Fin n) ℂ, MtwUni g → rhoK lam g v = v
def HwFixedLine : Prop :=
  ∀ (ι : Type) [Fintype ι] (n : ℕ) (lam : ι → DomWeight n) (v : VV ℂ lam),
    (∀ g : ι → GL (Fin n) ℂ, MtwUni g → rhoK lam g v = v) → ∃ c : ℂ, v = c • mtwHw lam
end PI.HwFix


