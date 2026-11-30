-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TyFin.ColRecProof.wh_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:08:47.132624+00:00
-- url     : https://prove2.me/submissions/8af8ccd6-2148-4ec8-9a1c-f331e7226d88

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_9c.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PatternGroupStatementStatement
import Definitions.hex_95.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSymmetryStatement
import Definitions.hex_a3.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExchangeStatement
import Definitions.hex_17.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnRecursion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Ty.Fin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFin
open GlobalTheory.CompanionTheory.TyFin.ColRecProof
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
namespace GlobalTheory.CompanionTheory.TyFin.ColRecProof
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (Φ : ι → ι → Prop) (E E' : ι → ι → K)
    (ψ₀ : AddChar K ℂ) (χ : GL ι K → ℂ) (hχ : ∀ x g, χ (x * g * x⁻¹) = χ g) (x : GL ι K)
    (hmem : ∀ u, x * u * x⁻¹ ∈ patSet K Φ ↔ u ∈ patSet K Φ)
    (hE : ∀ u ∈ patSet K Φ, patChar E' ψ₀ (x * u * x⁻¹) = patChar E ψ₀ u) :
    wh Φ E ψ₀ χ = wh Φ E' ψ₀ χ := by
  classical
  unfold wh
  congr 1
  rw [← Equiv.sum_comp (MulAut.conj x).toEquiv
    (fun u => if u ∈ patSet K Φ then (patChar E' ψ₀ u)⁻¹ * χ u else 0)]
  refine Finset.sum_congr rfl fun u _ => ?_
  have e : (MulAut.conj x).toEquiv u = x * u * x⁻¹ := rfl
  rw [e]
  by_cases hu : u ∈ patSet K Φ
  · rw [if_pos hu, if_pos ((hmem u).2 hu), hE u hu, hχ]
  · rw [if_neg hu, if_neg fun h => hu ((hmem u).1 h)]
end GlobalTheory.CompanionTheory.TyFin.ColRecProof
