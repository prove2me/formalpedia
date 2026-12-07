-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Shuffle2.of_eq_of_jac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:15:04.499583+00:00
-- url     : https://prove2.me/submissions/8a02322f-4d1d-4176-8195-3232ab3e6655

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_ed.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityCuspidalProductStatement
import Definitions.hex_18.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicitySubquotientLe
import Definitions.hex_43.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SocleOfMultiplicityOne
import Definitions.hex_8e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeometricLemma
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_a9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientOfEquiv
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
import Definitions.hex_8f.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeCuspidalPairLength
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_e8.hex_2c.Thm_GlobalTheory_CuspRep_ParLaws_isSubquotient_comp
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_d5.hex_4c.Thm_GlobalTheory_GLp_Supp_InInd_irr
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_3c.hex_b6.Thm_GlobalTheory_JacStages_isSubquotient_of_equiv
import Theorems.hex_da.hex_6a.Thm_GlobalTheory_LocGL_SupportUnique_isSubquotient_comp
import Theorems.hex_a7.hex_2e.Thm_GlobalTheory_LocGL_SupportUnique_isSubquotient_factor
import Theorems.hex_12.hex_67.Thm_GlobalTheory_LocGL_SupportUnique_nonempty_equiv_of_isSubquotient
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_OneFunctional_Iso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_4a.hex_cc.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_isSubquotient_comp_mulSingle_5905a5d11ccd
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Shuffle2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {r c N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.Shuffle2
theorem _root_.solution (D₁ D₂ : Fin r → ℕ) (hD : D₁ = D₂) (h₁ : ∑ i, D₁ i = N) (h₂ : ∑ i, D₂ i = N)
    (π : Representation ℂ (GL (Fin N) k) V) (σ₁ : ∀ i, IrrRep (GL (Fin (D₁ i)) k))
    (σ₂ : ∀ i, IrrRep (GL (Fin (D₂ i)) k))
    (hsub : IsSubquotient (piTensor fun i => (σ₁ i).ρ) (jac (stdBlocks D₁ h₁) π))
    (φ : (jac (stdBlocks D₂ h₂) π).Equiv (piTensor fun i => (σ₂ i).ρ)) (i : Fin r) :
    IrrGL.of (σ₁ i).ρ (σ₁ i).smooth (σ₁ i).irr = IrrGL.of (σ₂ i).ρ (σ₂ i).smooth (σ₂ i).irr := by
  subst hD
  have hsq : GlobalTheory.SmGL.IsSubquotient (piTensor fun i => (σ₁ i).ρ) (piTensor fun i => (σ₂ i).ρ) :=
    hsub.trans (GlobalTheory.JacStages.isSubquotient_of_equiv φ)
  have h1 := GlobalTheory.CompanionTheory.Hypotheses₂.TD.isSubquotient_comp_mulSingle (fun i => (σ₁ i).ρ) (fun i => (σ₁ i).irr) i
  have h2 := GlobalTheory.LocGL.SupportUnique.isSubquotient_comp hsq (MonoidHom.mulSingle (fun i => GL (Fin (D₁ i)) k) i)
  have h3 := GlobalTheory.LocGL.SupportUnique.isSubquotient_factor (fun i => (σ₂ i).ρ) i (σ₁ i).irr (h1.trans h2)
  obtain ⟨e⟩ := GlobalTheory.LocGL.SupportUnique.nonempty_equiv_of_isSubquotient (σ₁ i).irr (σ₂ i).irr h3
  unfold GlobalTheory.LocGL.IrrGL.of
  exact congrArg (Sigma.mk (D₁ i)) (Quotient.sound (s := GlobalTheory.SmGL.IrrRep.setoid _)
    ((GlobalTheory.SmGL.IrrRep.setoid _).iseqv.symm ⟨e⟩))
end GlobalTheory.CompanionTheory.Shuffle2
