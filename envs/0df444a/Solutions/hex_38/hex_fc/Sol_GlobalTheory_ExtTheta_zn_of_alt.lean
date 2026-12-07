-- Prove2me | solution 1 for GlobalTheory.ExtTheta.zn_of_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:09:02.730557+00:00
-- url     : https://prove2.me/submissions/b8b26279-1ec9-4d5f-8e51-c71ab421ae2b

import Definitions.hex_10.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideEigenConductor
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_fe.hex_7e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_HeckeOpen
import Definitions.hex_80.hex_ce.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ForcedByAutomorphicSemisimpleData
import Definitions.hex_06.hex_0e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SplitOutOf
import Theorems.hex_1f.hex_90.Thm_GlobalTheory_ExtTheta_transport_alt
import Theorems.hex_57.hex_19.Thm_GlobalTheory_ExtTheta_mu_c_eq_of_mu_eq_of_j_eq
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d5.hex_4c.Thm_GlobalTheory_GLp_Supp_InInd_irr
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_50.hex_30.Thm_PI_PrimeLogOverPWork_l3
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial GlobalTheory.CoefDuty
open GlobalTheory GlobalTheory.ExtTheta
variable {D : D7}
variable {cf : CharFrame D} {jE : D.host.E →+* Qb} {A : _root_.GlobalTheory.HeightCounting.CharFrameHostEmbedding D cf jE} {M : MtFam D} {C : NChoice D}
  {tup : D.what₂.Tup → Fin D.R.m → HChar D.host.E}
set_option maxHeartbeats 1000000
namespace GlobalTheory.ExtTheta
theorem _root_.solution {X₀ X₁ : LocNd (lay0 D)} {iq₀ : ∀ i : X₀.nd.Loc, FractionRing (X₀.nd.O i) →+* Qbar (X₀.nd.l i)}
    {iq₁ : ∀ i : X₁.nd.Loc, FractionRing (X₁.nd.O i) →+* Qbar (X₁.nd.l i)} {Y₀ : LocAut X₀} {Y₁ : LocAut X₁}
    {C₀ : LocBC Y₀} {C₁ : LocBC Y₁} (U₀ : _root_.GlobalTheory.HeightCounting.AutomorphicSpecialisation A M tup iq₀ Y₀ C₀) (U₁ : _root_.GlobalTheory.HeightCounting.AutomorphicSpecialisation A M tup iq₁ Y₁ C₁)
    (i₀ : X₀.nd.Loc) (i₁ : X₁.nd.Loc) (hw : X₀.nd.w i₀ = X₁.nd.w i₁) (hj : X₀.nd.j i₀ = X₁.nd.j i₁)
    (hs : ∀ v, SplitOut X₀.nd i₀ v → SplitOut X₁.nd i₁ v) (x₀ : X₀.nd.X i₀) (x₁ : X₁.nd.X i₁)
    (he : ∀ v k, SplitOut X₀.nd i₀ v → 1 ≤ k → k ≤ D.R.nV →
      iotaO X₁.nd Y₁.naut i₁ ((X₁.nd.hT i₁ v k : X₁.nd.X i₁ → X₁.nd.O i₁) x₁) =
        iotaO X₀.nd Y₀.naut i₀ ((X₀.nd.hT i₀ v k : X₀.nd.X i₀ → X₀.nd.O i₀) x₀))
    (h : x₁ ∈ ZN X₁.nd Y₁.naut i₁) : x₀ ∈ ZN X₀.nd Y₀.naut i₀ := by
  have hμ : X₀.nd.mu i₀ = X₁.nd.mu i₁ := by rw [X₀.nd.mu_w, X₁.nd.mu_w, hw]
  have hm := _root_.GlobalTheory.ExtTheta.mu_c_eq_of_mu_eq_of_j_eq U₀ U₁ i₀ i₁ hμ hj
  obtain ⟨P₁, hP₁, Pa, ⟨c1, c2, c3, c4, c5, c6⟩, hmem⟩ := h
  have ne := Y₁.naut.typeV_ne i₁ P₁
  rw [U₁.typeV] at ne
  obtain ⟨P₀, t1, t2, t3, t4⟩ := _root_.GlobalTheory.ExtTheta.transport_alt A.au M hμ hj (X₀.nd.j_range i₀).1 (X₀.nd.j_range i₀).2 (X₁.nd.j_range i₁).1
    (X₁.nd.j_range i₁).2 (U₀.S i₀) (U₀.irr i₀) (U₀.surj i₀) (U₁.S i₁ P₁) (U₁.irr i₁ P₁) ne
  have l1 : ∀ w, (Y₀.naut.locV i₀ P₀ w : D.naut.LP w) = Y₁.naut.locV i₁ P₁ w := fun w => by
    rw [C₀.embAV_loc, C₁.embAV_loc, U₀.emb, U₁.emb]; exact t2 w
  have l2 : ∀ w, Y₀.naut.satV i₀ P₀ w = Y₁.naut.satV i₁ P₁ w := fun w => by
    rw [C₀.embAV_sat, C₁.embAV_sat, U₀.emb, U₁.emb]; exact t3 w
  have l3 : Y₀.naut.infWt i₀ = Y₁.naut.infWt i₁ := by
    rw [C₀.embAV_inf i₀ P₀, C₁.embAV_inf i₁ P₁, U₀.emb, U₁.emb]; exact t4
  refine ⟨P₀, (U₀.ptV i₀ P₀ x₀).2 fun w k s ϖ h1 h2 h3 h4 h5 => ?_, Pa, ⟨c1, c2, c3, fun w hw => ?_, fun w hw => ?_, fun τ => ?_⟩, ?_⟩
  · have h6 := (U₁.ptV i₁ P₁ x₁).1 hP₁ w k s ϖ (hs w h1) h2 h3 h4 h5
    rw [U₁.typeV, he w k h1 h4 h5] at h6
    rw [U₀.typeV]
    exact t1 s ϖ k _ h6
  · exact (c4 w hw).trans (l1 w).symm
  · rw [l2]; exact c5 w hw
  · rw [l3]; exact c6 τ
  · have : (Y₀.naut.muC i₀ : D.naut.CG 1) = Y₁.naut.muC i₁ := hm
    rw [this]; exact hmem
end GlobalTheory.ExtTheta
