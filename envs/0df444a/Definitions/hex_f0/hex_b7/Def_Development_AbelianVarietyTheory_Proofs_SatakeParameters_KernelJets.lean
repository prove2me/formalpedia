-- Prove2me | Definitions.hex_f0.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelJets
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelJets
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T10:57:20.067457+00:00
-- url     : https://prove2.me/theorems/f0b79554-920f-5faa-b1ae-0d119688c441
-- title:
--   Kernel Jets
-- statement:
--   Definitions and structural lemmas for Kernel Jets, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelJets.lean

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_2d.hex_1f.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_KernelAwayPrimes
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LiftTypePrime
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta GlobalTheory.IndefiniteRowSideFullHecke.IntegralityWeylConditions
def StdAt (D : D7) (g : ℕ) {N : ℕ} (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) : Prop :=
  ∃ L₀ : Submodule (𝓞 D.host.E) (Fin N → D.host.E), (∀ x, x ∈ L₀ ↔ ∀ k, IsIntegral ℤ (x k)) ∧ EqAt D g L L₀
open Classical in

def typeWt (D : D7) (N N' : ℕ) : Idx D N N' → (D.what₂.Tau → ℕ) := fun k => Pi.single k.1 1
def inLetters (D : D7) {N N' : ℕ} (s : D.what₂.Tau → ℂ) :
    MvPolynomial (Idx D N N') ℂ →ₐ[ℂ] MvPolynomial (Idx D N N') ℂ :=
  MvPolynomial.aeval fun k => MvPolynomial.C (s k.1) * MvPolynomial.X k
def KernelJets (D : D7) (X : ErrX D) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (e : FamE D) : Prop :=
  InducedCMType D → HostFieldConditions D →
  ∀ (ig : Fin 2), FamTie D ig cc δ e →
  ∀ (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]), p = D.host.g ig →
  ∀ (S : Finset ℕ), D.host.g ig ∉ S →
  ∀ (N N' : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)),
    admitted D N N' L L' → StdAt D (D.host.g ig) L → StdAt D (D.host.g ig) L' →
  ∀ (s : D.what₂.Tau → ℂ), Formalism.L2.Ker.IsDgen D s →
  ∀ (Θ : VC D N N' → ℂ), IsKerG X ig cc δ e S L L' Θ →
  ∀ (P : MvPolynomial (Idx D N N') ℂ) (dg : D.what₂.Tau → ℕ), (∀ m, IntAt lam (P.coeff m)) →
    P.IsWeightedHomogeneous (typeWt D N N') dg → (∑ τ, dg τ) + 1 < D.host.g ig →
    IntAt lam ((D.host.g ig : ℂ) ^ (D.R.f * N * N') *
      (∏ τ, embT D τ (D.host.conj ((X.piG ig : 𝓞 D.host.E) : D.host.E)) ^ dg τ) *
      applyAt0 D (inLetters D s P) Θ)
end GlobalTheory.LiftTypePrime
end


