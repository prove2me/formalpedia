-- Prove2me | Definitions.hex_6f.hex_64.Def_Formalism_PieriBlockIdeals_StatementLPR
-- name    : Formalism_PieriBlockIdeals_StatementLPR
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T18:28:30.339071+00:00
-- url     : https://prove2.me/theorems/6f648e93-066a-5809-8733-b250c6816fba
-- title:
--   Statement LPR
-- statement:
--   Definitions and structural lemmas for Statement LPR, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/StatementLPR.lean

import Definitions.hex_44.hex_46.Def_Formalism_PieriBlockIdeals_StatementLP
import Definitions.hex_d1.hex_83.Def_Formalism_PieriBlockIdeals_StatementLR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
namespace Formalism.CohomologicalDescent.LPR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample Formalism.CohomologicalDescent.LP Formalism.CohomologicalDescent.LR
def DiagTransfer : Prop :=
  ∀ (K M A : Type) [Field K] [AddCommGroup M] [Module K M] [AddCommGroup A] [Module K A] (i : M →ₗ[K] A)
    (g : Module.End K M) (f : Module.End K A), Function.Injective i → (∀ x, i (g x) = f (i x)) →
    (⨆ μ : K, Module.End.eigenspace f μ) = ⊤ → (⨆ μ : K, Module.End.eigenspace g μ) = ⊤
def IrredGen : Prop :=
  ∀ (K N : Type) (q : ℕ) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    (T : Fin q → Fin q → Module.End K N) (B : LinearMap.BilinForm K N), FormMod T B → ∀ h : N, h ≠ 0 →
    (∀ Z : Submodule K N, Stab T Z → Z ≠ ⊥ → h ∈ Z) → ∀ S : Submodule K N, Stab T S → h ∈ S → S = ⊤
def EulerDiag : Prop :=
  ∀ (r n : ℕ) (a : Fin r), (⨆ μ : ℚ, Module.End.eigenspace (der r n a a : Module.End ℚ (MvPolynomial (Fin r × Fin n) ℚ)) μ) = ⊤
def RealFinite : Prop :=
  ∀ (r n : ℕ) (ν : Fin n → ℕ), FiniteDimensional ℚ ↥(dualWeyl ℚ r n ν)
def RealFormMod : Prop :=
  ∀ (p q w : ℕ) (lam2 : Fin q → ℕ),
    FormMod (rationalBlockModuleSetting p q w lam2).EW ((formB p q w lam2).restrict (rationalBlockModuleSetting p q w lam2).W)
def RealHW : Prop :=
  ∀ (p q w : ℕ) (lam2 : Fin q → ℕ), Antitone lam2 → (∀ b, lam2 b ≤ w) → ∀ h : (rationalBlockModuleSetting p q w lam2).W,
    ((h : VQ p q w lam2) : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) = hw ℚ le_rfl (LD.blockWt p q w lam2) →
    h ≠ 0 ∧ IsHW (rationalBlockModuleSetting p q w lam2).EW (fun b => (lam2 b : ℚ)) h
def RealGen : Prop :=
  ∀ (p q w : ℕ) (lam2 : Fin q → ℕ), Antitone lam2 → (∀ b, lam2 b ≤ w) →
    ∀ S : Submodule ℚ (rationalBlockModuleSetting p q w lam2).W, Stab (rationalBlockModuleSetting p q w lam2).EW S →
      (∀ v, IsHW (rationalBlockModuleSetting p q w lam2).EW (fun b => (lam2 b : ℚ)) v → v ∈ S) → S = ⊤
end Formalism.CohomologicalDescent.LPR


