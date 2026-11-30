-- Prove2me | solution 1 for GlobalTheory.T.family_exponential_conjugate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:33:33.459236+00:00
-- url     : https://prove2.me/submissions/d6479888-6ace-430d-9a28-044606bddda4

import Mathlib
import Definitions.hex_62.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyExponentialConjugate
import Mathlib
import Definitions.hex_b0.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DifferentiableOnStarStar
import Definitions.hex_4e.hex_71.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyExponentialConjugateStatement
import Theorems.hex_82.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ConjExp_exists_famExp_of_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] (g n : ℕ) (M : LieModel G (𝟙 (Sp R)) (Fin g → R)) (ρ : ℝ) (ψ : (Fin n → ℂ) → (R →+* ℂ)) (e' : Flat.FamExp G M (Metric.ball 0 ρ) (Flat.Conj.conjPts ψ)), ∃ e : Flat.FamExp G M (Metric.ball 0 ρ) ψ, ∀ b p, p ∈ e.per b ↔ star p ∈ e'.per (star b) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Flat.ConjExp.exists_famExp_of_conj | exact GlobalTheory.CompanionTheory.Ar.Flat.ConjExp.exists_famExp_of_conj | (intros; apply GlobalTheory.CompanionTheory.Ar.Flat.ConjExp.exists_famExp_of_conj <;> assumption)
end _root_.GlobalTheory.T
