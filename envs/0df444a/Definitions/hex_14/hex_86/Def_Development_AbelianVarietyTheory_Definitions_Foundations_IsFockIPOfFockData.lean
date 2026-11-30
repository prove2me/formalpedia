-- Prove2me | Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T13:50:58.401038+00:00
-- url     : https://prove2.me/theorems/1486a851-6b96-5c10-a323-4cba60051016
-- title:
--   Is Fock IPOf Fock Data
-- statement:
--   Definitions and structural lemmas for Is Fock IPOf Fock Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsFockIPOfFockData.lean

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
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
namespace GlobalTheory.FockAlg
open Formalism.BasicNotions.TH
def IsFockIP {σ : Type} [DecidableEq σ] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ι : MvPolynomial σ ℂ →ₗ[ℂ] H) : Prop :=
  ∀ α β : σ →₀ ℕ, inner ℂ (ι (MvPolynomial.monomial α 1)) (ι (MvPolynomial.monomial β 1)) =
    if α = β then α.prod (fun _ k => (k.factorial : ℂ)) else 0
def harm1 (p q r s : ℕ) : Set (Pol p q r s) :=
  {P | ∀ Z : Mat r s, IsPC Z → minusPart (fockAct2 p q r s Z) P = 0}
def harm2 (p q r s : ℕ) : Set (Pol p q r s) :=
  {P | ∀ Z : Mat p q, IsPC Z → minusPart (fockAct1 p q r s Z) P = 0}
def jointHarm (p q r s : ℕ) : Set (Pol p q r s) := harm2 p q r s ∩ harm1 p q r s
def Intw {p q r s : ℕ} (M1 : GKMod p q) (M2 : GKMod r s)
    (f : Pol p q r s →ₗ[ℂ] TensorProduct ℂ M1.V M2.V) : Prop :=
  (∀ X, f ∘ₗ fockAct1 p q r s X = TensorProduct.map (M1.act X) LinearMap.id ∘ₗ f) ∧
  (∀ Y, f ∘ₗ fockAct2 p q r s Y = TensorProduct.map LinearMap.id (M2.act Y) ∘ₗ f)
def genSub {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (act : Mat p q →ₗ[ℂ] Module.End ℂ V)
    (S : Set V) : Submodule ℂ V :=
  sInf {N | S ⊆ N ∧ ∀ Z, ∀ y ∈ N, act Z y ∈ N}
def ConeTypes {p q : ℕ} (M : GKMod p q) (lam : Ix p q → ℚ) : Prop :=
  ∀ (μ : Ix p q → ℚ) v, IsHW M.act μ v →
    ∃ m : Ix p q → Ix p q → ℕ, (∀ a b, m a b ≠ 0 → lam b < lam a) ∧
      μ = fun c => blattner lam c +
        ∑ a, ∑ b, (m a b : ℚ) * ((if c = a then 1 else 0) - (if c = b then 1 else 0))
end GlobalTheory.FockAlg


