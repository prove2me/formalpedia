-- Prove2me | solution 1 for GlobalTheory.T.lattice_patch_at_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:23:56.854792+00:00
-- url     : https://prove2.me/submissions/e6216292-41f5-4a24-871f-26d0fdf9bac1

import Mathlib
import Definitions.hex_51.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticePatchAtPrimes
import Mathlib
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_bf.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticePatchAtPrimesStatement
import Theorems.hex_8b.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_Lat_patch_values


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
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (E : Type) [AddCommGroup E] [Module Ω E] (S : Finset ℕ) (L₀ : Lat ξ E) (Lp : ℕ → Lat ξ E) (q : Cpt ξ), (∀ p ∈ S, p.Prime) → ((∀ p ∈ S, ¬ InFibre ξ p q) → Lat.patch S L₀ Lp q = L₀ q) ∧ ∀ p ∈ S, InFibre ξ p q → Lat.patch S L₀ Lp q = Lp p q := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Lat.patch_values | exact GlobalTheory.CompanionTheory.Ar.Lat.patch_values | (intros; apply GlobalTheory.CompanionTheory.Ar.Lat.patch_values <;> assumption)
end _root_.GlobalTheory.T
