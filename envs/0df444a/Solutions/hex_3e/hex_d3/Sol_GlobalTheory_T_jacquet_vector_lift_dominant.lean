-- Prove2me | solution 1 for GlobalTheory.T.jacquet_vector_lift_dominant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:12:01.323263+00:00
-- url     : https://prove2.me/submissions/0f32da55-8040-4b45-9955-fd00dab61207

import Mathlib
import Definitions.hex_17.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetVectorLiftDominant
import Definitions.hex_f3.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_IsJointGenEig
import Definitions.hex_f8.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetVectorLiftDominantStatement
import Theorems.hex_22.hex_50.Thm_GlobalTheory_CompanionTheory_CassPush_exists_fixed_proj_eq_piN_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep PositivityTheory.SphericalProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (D : PositivityTheory.SphericalProduct.CassData G), ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V), IsSmooth π → ∀ t : D.T, D.IsStrDom t → ∀ w ∈ fixed (D.piN π) D.JT, ∃ j : ℕ, ∃ v : fixed π D.J, D.proj π (v : V) = D.piN π (t ^ j) w := by
  first | exact @GlobalTheory.CompanionTheory.CassPush.exists_fixed_proj_eq_piN_pow | exact GlobalTheory.CompanionTheory.CassPush.exists_fixed_proj_eq_piN_pow | (intros; apply GlobalTheory.CompanionTheory.CassPush.exists_fixed_proj_eq_piN_pow <;> assumption)
end _root_.GlobalTheory.T
