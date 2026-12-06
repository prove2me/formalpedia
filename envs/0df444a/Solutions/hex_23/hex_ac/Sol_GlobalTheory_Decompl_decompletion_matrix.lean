-- Prove2me | solution 1 for GlobalTheory.Decompl.decompletion_matrix
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:54:22.931554+00:00
-- url     : https://prove2.me/submissions/9db38efa-b3d6-44e3-b3f0-e48dfe0b94f5

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_fe.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleEmbeddingFrobeniusGaloisCompatStatement
import Definitions.hex_8d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisFixedSubringTensorWittSaturatedCompleteStatement
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusConstantsPiAdicFiltrationModEllStatement
import Definitions.hex_45.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleRingImageSaturatedAdicClosedStatement
import Definitions.hex_22.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTowerFixesEpsilonRootsResGammaTrivialStatement
import Definitions.hex_ed.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisFixedTensorWittCompletePiAdicModEllStatement
import Definitions.hex_32.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleRingImageAddEllPiAdicClosedStatement
import Definitions.hex_08.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisFixedTensorWittApproxFrobeniusPerfectionStatement
import Definitions.hex_06.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixFrobeniusSubOneBijectiveModSubringStatement
import Definitions.hex_9e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecWOfMatrixStatement
import Definitions.hex_af.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompletionPhiSubOneBijective
import Theorems.hex_f6.hex_95.Thm_GlobalTheory_Decompl_mem_fixSub
import Theorems.hex_c2.hex_cf.Thm_GlobalTheory_T_cyclotomicTower_fixes_epsilonRoots_resGamma_trivial
import Theorems.hex_80.hex_8a.Thm_GlobalTheory_T_etaleEmbedding_frobenius_galois_compat
import Theorems.hex_86.hex_31.Thm_GlobalTheory_T_etaleRing_image_add_ell_pi_adic_closed
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_T_etaleRing_image_saturated_adicClosed
import Theorems.hex_a5.hex_56.Thm_GlobalTheory_T_frobenius_constants_piAdic_filtration_modEll
import Theorems.hex_92.hex_85.Thm_GlobalTheory_T_galoisFixedSubringTensorWitt_saturated_complete
import Theorems.hex_42.hex_b1.Thm_GlobalTheory_T_galoisFixedTensorWitt_approx_frobeniusPerfection
import Theorems.hex_e7.hex_48.Thm_GlobalTheory_T_galoisFixedTensorWitt_complete_piAdic_modEll
import Theorems.hex_57.hex_a8.Thm_GlobalTheory_T_matrix_frobenius_sub_one_bijective_mod_subring
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 2000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Decompl
open scoped TensorProduct
open GlobalTheory GlobalTheory.Decompl
set_option maxHeartbeats 2000000
theorem solution (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P)
    (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL) (W : Wach P K LL)
    (E : EtSit P AI K s LL h W) (H : Set (GQ l))
    (hH : ∀ g, g ∈ H ↔ ∃ hg : g ∈ GK K, W.resΓ ⟨g, hg⟩ = 1)
    (d : ℕ) (Pm : Matrix (Fin d) (Fin d) W.EE) :
    (∀ y : Fin d → RW LL, (∀ i, y i ∈ fixSub AI LL H) → ∃ z : Fin d → RW LL,
      (∀ i, z i ∈ fixSub AI LL H) ∧
        ∀ i, ∃ e, y i - (∑ k, E.tie.ioE (Pm i k) * φRW LL (z k) - z i) = E.tie.ioE e) ∧
    (∀ z : Fin d → RW LL, (∀ i, z i ∈ fixSub AI LL H) →
      (∀ i, ∃ e, ∑ k, E.tie.ioE (Pm i k) * φRW LL (z k) - z i = E.tie.ioE e) →
        ∀ i, ∃ e, z i = E.tie.ioE e) := by
  obtain ⟨c1, c2, c3, c4⟩ := GlobalTheory.T.etaleEmbedding_frobenius_galois_compat l P AI K s LL h W E
  obtain ⟨f1, f2, f3⟩ := GlobalTheory.T.galoisFixedSubringTensorWitt_saturated_complete l P AI LL H
  obtain ⟨p1, p2, -, -⟩ := GlobalTheory.T.frobenius_constants_piAdic_filtration_modEll l P AI LL s
  obtain ⟨s1, s2⟩ := GlobalTheory.T.etaleRing_image_saturated_adicClosed l P AI K s LL h W E
  have hE : ∀ e, E.tie.ioE e ∈ fixSub AI LL H := fun e => mem_fixSub.2 fun g hg => by
    obtain ⟨hg, hg1⟩ := (hH g).1 hg
    exact c2 ⟨g, hg⟩ hg1 e
  have hsub : ∀ y ∈ fixSub AI LL H, y ∈ fixSub AI LL (Hinf K : Set (GQ l)) := fun y hy =>
    mem_fixSub.2 fun g hg => mem_fixSub.1 hy g
      ((hH g).2 ((GlobalTheory.T.cyclotomicTower_fixes_epsilonRoots_resGamma_trivial l P AI K).2 s LL h W g hg))
  have hπ : piR AI LL s ∈ fixSub AI LL H := by rw [← c3]; exact hE _
  have q1 := GlobalTheory.T.galoisFixedTensorWitt_complete_piAdic_modEll l P AI LL s H hπ
  have q2 := GlobalTheory.T.etaleRing_image_add_ell_pi_adic_closed l P AI K s LL h W E
  have q3 := fun y hy => GlobalTheory.T.galoisFixedTensorWitt_approx_frobeniusPerfection l P AI K s LL h W E y (hsub y hy)
  have q4 := GlobalTheory.T.matrix_frobenius_sub_one_bijective_mod_subring (RW LL) W.EE (RA LL) (E.tie.ioE : W.EE →+* RW LL) (inclR LL : RA LL →+* RW LL)
    (φRW LL : RW LL →+* RW LL) (fixSub AI LL H) l (piR AI LL s)
    ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] piW AI s) rfl
  simp only [RingHom.coe_coe] at q4
  have q5 := q4 hE f2 (fun e => ⟨W.φE e, (c1 e).symm⟩) p1 p2 c4 f1 s1
  have q6 := q5 q1 q2 q3
  exact q6 f3 s2 d Pm
