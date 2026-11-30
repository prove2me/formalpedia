-- Prove2me | solution 1 for GlobalTheory.T.jacquet_projection_surjective_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:49:44.916585+00:00
-- url     : https://prove2.me/submissions/e9c0bf63-7836-4e88-ab85-3cb25e7f5e80

import Mathlib
import Definitions.hex_e2.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetProjectionSurjectiveHolds
import Definitions.hex_f3.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_IsJointGenEig
import Definitions.hex_d7.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetProjectionSurjectiveHoldsStatement
import Theorems.hex_14.hex_73.Thm_GlobalTheory_CompanionTheory_Cass_jacquet_projection_surjective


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
theorem _root_.solution : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (D : PositivityTheory.SphericalProduct.CassData G), ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V), IsAdmissible π → ∀ t : D.T, D.IsStrDom t → ∀ U : Module.End ℂ (fixed π D.J), PositivityTheory.Lbc.IsHeckeOpG π D.J (t : G) U → ∀ w ∈ fixed (D.piN π) D.JT, ∃ v : fixed π D.J, D.proj π (v : V) = w := by
  first | exact @GlobalTheory.CompanionTheory.Cass.jacquet_projection_surjective | exact GlobalTheory.CompanionTheory.Cass.jacquet_projection_surjective | (intros; apply GlobalTheory.CompanionTheory.Cass.jacquet_projection_surjective <;> assumption)
end _root_.GlobalTheory.T
