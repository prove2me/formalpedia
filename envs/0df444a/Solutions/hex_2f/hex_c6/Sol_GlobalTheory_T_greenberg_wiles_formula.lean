-- Prove2me | solution 1 for GlobalTheory.T.greenberg_wiles_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T21:11:06.133797+00:00
-- url     : https://prove2.me/submissions/83cd7fac-5da9-42d1-9cc1-64abc6c548f2

import Mathlib
import Definitions.hex_86.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GreenbergWilesFormula
import Definitions.hex_d5.hex_43.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PairSums_SumPair
import Definitions.hex_c5.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GreenbergWilesFormulaStatement
import Theorems.hex_41.hex_b1.Thm_GlobalTheory_CompanionTheory_GaloisCoh_global_finite_of_poitouTate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Representation Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.Published GlobalTheory.Published.PoitouTate PositivityTheory.S2pt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (r : ℕ) (M : Type) [AddCommGroup M] [Module (ZMod (l ^ r)) M] [Finite M] [TopologicalSpace M] [DiscreteTopology M] (S : Finset (HeightOneSpectrum (𝓞 F))) (Av : S → ValuationSubring Ω) (μ : GS Ω (S : Set (HeightOneSpectrum (𝓞 F))) →* (ZMod (l ^ r))ˣ) (ρ : Representation (ZMod (l ^ r)) (GS Ω (S : Set (HeightOneSpectrum (𝓞 F)))) M) (hρ : ContAction ρ), ∀ (j : ∀ v : S, H2 ((charRep μ).comp (locFam S Av v)) →ₗ[ZMod (l ^ r)] ZMod (l ^ r)), μ.comp (toGS Ω _) = cycMod F Ω l r → Finite (TDual (ZMod (l ^ r)) M) → LocalFiniteness → 0 < r → (∀ v : S, IsPlaceOver (Av v) v.1) → NineTermExact S Av μ j ρ hρ → ShaDual S Av μ ρ → Finite (H0 ρ) ∧ Finite (H1 ρ) ∧ Finite (H2 ρ) ∧ Finite (H0 (twDual μ ρ)) ∧ Finite (H1 (twDual μ ρ)) := by
  first | exact @GlobalTheory.CompanionTheory.GaloisCoh.global_finite_of_poitouTate | exact GlobalTheory.CompanionTheory.GaloisCoh.global_finite_of_poitouTate | (intros; apply GlobalTheory.CompanionTheory.GaloisCoh.global_finite_of_poitouTate <;> assumption)
end _root_.GlobalTheory.T
