-- Prove2me | solution 1 for GlobalTheory.T.finite_H1_unramified_outside
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:22:27.006977+00:00
-- url     : https://prove2.me/submissions/9209a135-2dae-45e3-9ebe-635a9e998ea2

import Mathlib
import Definitions.hex_2a.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteH1UnramifiedOutside
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
import Definitions.hex_d5.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteH1UnramifiedOutsideStatement
import Theorems.hex_53.hex_6a.Thm_GlobalTheory_CompanionTheory_GSFin_finite_cohomology_one
import Theorems.hex_f5.hex_ec.Thm_P2M_UpperTheory_Reformulated_B_DYdc5_main__7c2f5d5b8d5c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain CategoryTheory GroundTheory.ProfCoh ReciprocityTheory.Gal Formalism.ConjugateSelfDual
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (r : ℕ) (S : Finset (HeightOneSpectrum (𝓞 F))), ContainsAbove S l → ∀ (A : Rep.{0} (ULift.{0} ℤ) (galUnramifiedOutside F Ω (S : Set (HeightOneSpectrum (𝓞 F))))) [IsDiscreteRep A], Finite A.V → (∀ a : A.V, (l ^ r) • a = 0) → Finite (cohomology A 1) := by
  first | exact @GlobalTheory.CompanionTheory.GSFin.finite_cohomology_one | exact GlobalTheory.CompanionTheory.GSFin.finite_cohomology_one | (intros; apply GlobalTheory.CompanionTheory.GSFin.finite_cohomology_one <;> assumption)
end _root_.GlobalTheory.T
