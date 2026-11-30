-- Prove2me | Definitions.hex_9d.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagChainUnitLogIntegral
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagChainUnitLogIntegral
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:55:42.184558+00:00
-- url     : https://prove2.me/theorems/9d4bad6d-164d-5a76-96fc-d2de8171552d
-- title:
--   Flag Chain Unit Log Integral
-- statement:
--   Definitions and structural lemmas for Flag Chain Unit Log Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FlagChainUnitLogIntegral.lean

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_07.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PGrassFibreDegree
import Definitions.hex_fd.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PConsequences
import Definitions.hex_4e.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHFlProdLinear
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Top.FlDeg.Base
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
section Proj
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
def blockEquiv (k₀ : K) (hk : ∀ a : K, a = k₀) : Unit ≃ K :=
  Equiv.ofBijective (fun _ => k₀) ⟨fun _ _ _ => rfl, fun a => ⟨(), (hk a).symm⟩⟩
def coordEquiv (k₀ : K) (hk : ∀ a : K, a = k₀) {n : ℕ} (σ : ι k₀ ≃ Fin (n + 1)) :
    (Σ _ : Unit, Fin (n + 1)) ≃ (Σ k, ι k) :=
  Equiv.ofBijective (fun p => ⟨k₀, σ.symm p.2⟩) (by
    constructor
    · rintro ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩ h
      have h2 : σ.symm a = σ.symm b := by simpa using h
      rw [σ.symm.injective h2]
    · rintro ⟨k, i⟩
      obtain rfl := hk k
      exact ⟨⟨(), σ i⟩, by simp⟩)
variable (p : ℕ) [Fact p.Prime]
end Proj
section First
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ} {K : Type} [Fintype K] [DecidableEq K]
def incrOne (N : ℕ) : PlueckerData.Incr 1 N ≃ Fin N where
  toFun A := A.1 0
  invFun i := ⟨fun _ => i, Subsingleton.strictMono _⟩
  left_inv A := Subtype.ext (funext fun x => by rw [Subsingleton.elim x 0])
  right_inv _ := rfl
end First
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg.Base


