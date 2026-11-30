-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin.xP_eq_minor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:14:26.611217+00:00
-- url     : https://prove2.me/submissions/f0483967-6e72-4921-9701-a9efd33338be

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_2c.hex_52.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsBlockMapDrop
import Definitions.hex_37.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_AlgebraicIndependentLinearForms
import Definitions.hex_25.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenericFibreLinearEquations

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Top.FlDeg
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (K : Type)
variable {Ψ N K}
omit [Fintype Ψ]
namespace GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
theorem _root_.solution (j : K → FlBlock Ψ N) (k : K) (τ : Ψ) (r : ℕ) (hr : r ≤ N) (h1 : (j k).1 = τ)
    (h2 : ((j k).2 : ℕ) + 1 = r) (B : Fin r → Fin N) (hB : StrictMono B) :
    ∃ B' : PIdx j k, xP j ⟨k, B'⟩ = thF Ψ N K (minorPolynomial Ψ N τ r hr B) * tF Ψ N k := by
  have key : ∀ q : FlBlock Ψ N, q.1 = τ → (q.2 : ℕ) + 1 = r → ∃ B' : FlIdx Ψ N q,
      minorPolynomial Ψ N q.1 (q.2 + 1) (step_le _) B'.1 = minorPolynomial Ψ N τ r hr B := by
    rintro ⟨τ', i⟩ h1 h2
    subst h1 h2
    exact ⟨⟨B, hB⟩, rfl⟩
  obtain ⟨B', h⟩ := key (j k) h1 h2
  exact ⟨B', by simp only [xP]; rw [h]⟩
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
