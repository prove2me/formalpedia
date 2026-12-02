-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Crv.ConjEq.hodge_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T09:39:34.653273+00:00
-- url     : https://prove2.me/submissions/156c5a9a-7b03-441c-8de7-222fb2959c72

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_96.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactFirstTermBundle
import Definitions.hex_da.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LinearIndependentMapVec
import Definitions.hex_29.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSplitInjectiveAndExists
import Definitions.hex_a1.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactEigenSubDegreeStatement
import Definitions.hex_05.hex_64.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenspaceFrobeniusTwistStatement
import Definitions.hex_5f.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualEigenSubDegreeTransposeStatement
import Definitions.hex_e6.hex_22.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ConjugateEigenSubDegreeEq
import Theorems.hex_4a.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_Crv_ConjEq_eig_star
import Theorems.hex_75.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_Crv_ConjEq_lie_hom
import Theorems.hex_41.hex_06.Thm_GlobalTheory_T_dual_eigen_sub_degree_transpose
import Theorems.hex_df.hex_c9.Thm_GlobalTheory_T_short_exact_eigen_sub_degree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.ConjEq
variable {K : Type} [Field K]
variable (C : ACurve K) {p : ℕ} {O : Type} [CommRing O] [StarRing O] {d : ℕ}
  (D : ConjData C p O d)
variable {k S : Type} [Field k] [Algebra k K] [Fintype S] (χ : S → (O →+* k))
namespace GlobalTheory.CompanionTheory.Ar.Crv.ConjEq
theorem _root_.solution (hχ : IsSplit χ) (hk : ∀ i (c : k), C.v i (algebraMap k K c) ≤ 1) (s t : S)
    (hst : ∀ a, χ t a = χ s (star a)) :
    subDeg C D.H (eig (fun a => D.ρH a) (fun a => algebraMap k K (χ s a))) =
      subDeg C D.lie (eig (fun a => Matrix.toLin' (D.ρ a)) (fun a => algebraMap k K (χ s a))) -
      subDeg C D.lie (eig (fun a => Matrix.toLin' (D.ρ a)) (fun a => algebraMap k K (χ t a))) := by
  classical
  have h1 := GlobalTheory.T.short_exact_eigen_sub_degree K C _ _ _ (dotDual C D.lie) D.H D.lie (LinearMap.inr K _ _)
    (LinearMap.fst K _ _) O k S χ hχ hk (fun a => Matrix.toLin' (D.ρ (star a)).transpose) D.ρH
    (fun a => Matrix.toLin' (D.ρ a)) D.H_bun D.ρH_hom D.hodge
    (fun a x => by simpa using (D.ρH_inr a x).symm) (fun a y => by simpa using D.ρH_fst a y) s
  have h2 := eig_star (K := K) (fun a => Matrix.toLin' (D.ρ a).transpose)
    (fun a => algebraMap k K (χ s a)) (fun a => algebraMap k K (χ t a))
    (fun a => by rw [hst])
  have h3 := GlobalTheory.T.dual_eigen_sub_degree_transpose K C d D.lie O k S χ hχ hk D.ρ D.lie_bun (lie_hom C D) t
  rw [h1, h2, h3]
  ring
end GlobalTheory.CompanionTheory.Ar.Crv.ConjEq
