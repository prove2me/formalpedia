-- Prove2me | Definitions.hex_96.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_DiscreteSeriesTopClasses_StTopClass
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_DiscreteSeriesTopClasses_StTopClass
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T03:14:07.22732+00:00
-- url     : https://prove2.me/theorems/962440e5-b3ed-5e13-8db2-9ab0de6d3a77
-- title:
--   St Top Class
-- statement:
--   Definitions and structural lemmas for St Top Class, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/DiscreteSeriesTopClasses/StTopClass.lean

import Definitions.hex_9c.hex_48.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_DiscreteSeriesTopClasses_IsInvOne
import Definitions.hex_1a.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_StandardBasisDerivatives_ArchimedeanBasisDerivatives_StBasDeriv
import Definitions.hex_f4.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ContinuousOfMemCcSmooth
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_fc.hex_a2.Thm_PositivityTheory_RgTw_th_one
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Matrix GlobalTheory.Orb GlobalTheory.OpTrace GlobalTheory.AutomorphicL2Unitary
open PositivityTheory.Rg.Pc1 (IsProfile)
namespace PositivityTheory.RgTw
variable {n : ℕ}
def KU (n : ℕ) : Subgroup (G n) where
  carrier := {k | th k = k}
  one_mem' := th_one
  mul_mem' := fun {x y} hx hy => by
    simp only [Set.mem_ofPred_eq, th, star_mul, _root_.mul_inv_rev] at *
    rw [hx, hy]
  inv_mem' := fun {x} hx => by
    simp only [Set.mem_ofPred_eq, th, star_inv] at *
    rw [hx]
def RegN (d : G n) : Prop := IsRegSS (d * th d : G n).val
section
variable (n) [MeasurableSpace (G n)] [BorelSpace (G n)]
def HasTO (μ : Measure (G n)) (d : G n) (dt : Measure (twCent d)) (f : G n → ℂ) (c : ℂ) : Prop :=
  HasQuotInt (twCent d) dt μ (fun x => f (tw x d)) c
def IsThetaOp {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] (π : G n →* (U →L[ℂ] U)) (A : U →L[ℂ] U) : Prop :=
  (∀ v, ‖A v‖ = ‖v‖) ∧ Function.Surjective A ∧ ∀ x, A ∘L π x = π (th x) ∘L A
def TwLefAt (μ : Measure (G n)) (κ : Measure (KU n)) (τ : Poly n) (f : G n → ℂ) (c : ℂ) : Prop :=
  (∃ m, f ∈ Shape n m) ∧ Continuous f ∧ HasCompactSupport f ∧ IsBiFinite (KU n) f ∧
  (∀ d : G n, RegN d → ∀ (dt : Measure (twCent d)) [dt.IsHaarMeasure] [dt.IsMulRightInvariant],
    ((∃ x, tw x d ∈ KU n) → HasTO n μ d dt f (c * ev d.val τ / dt.real Set.univ)) ∧
    ((∀ x, tw x d ∉ KU n) → HasTO n μ d dt f 0)) ∧
  ∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U] (π : G n →* (U →L[ℂ] U)) (A : U →L[ℂ] U),
    IsUnitaryRep π → IsTopIrreducible π → IsThetaOp n π A → ∃ (B : U →L[ℂ] U) (b : ℂ),
      (∀ v, B v = ∫ k : KU n, (ev (k : G n).val (topP n * τ) / (-4) ^ (n * n)) • π k v ∂κ) ∧
      HasTrace (B ∘L A) b ∧ HasTrace (repOp π μ f ∘L A) (c * b)
end
def TwLef : Prop :=
  ∀ (n : ℕ) [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] (κ : Measure (KU n))
    [κ.IsHaarMeasure] [IsProbabilityMeasure κ], ∃ c : ℂ, c ≠ 0 ∧ ∀ τ : Poly n, IsInv τ → ∃ f, TwLefAt n μ κ τ f c
def StShape : Prop :=
  ∀ (n m : ℕ) (φ : G n → ℂ), φ ∈ Shape n m → Continuous φ ∧ HasCompactSupport φ ∧ IsBiFinite (KU n) φ
def StFam : Prop :=
  ∀ (n : ℕ) (F : ℝ → ℝ) (τ : Poly n) (P : ℕ → Poly n), IsProfile (n * n) F →
    ∃ m, ∀ t : ℝ, 0 < t → fam F τ P t ∈ Shape n m ∧ ∀ d : G n, 1 < t ^ 2 * uM d.val → fam F τ P t d = 0
def StOrbAd : Prop :=
  ∀ (n : ℕ) [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] (d : G n), RegN d →
    ∀ (dt : Measure (twCent d)) [dt.IsHaarMeasure] [dt.IsMulRightInvariant] (φ : G n → ℂ), φ ∈ AdSpan n → HasTO n μ d dt φ 0
def StOrbCpt : Prop :=
  ∀ (n : ℕ) [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] (d : G n), RegN d →
    (∃ x, tw x d ∈ KU n) → ∃ (y : G n) (z : Fin n → ℂ), (tw y d).val = diagonal z ∧ (∀ a, ‖z a‖ = 1) ∧
      (Function.Injective fun a => z a ^ 2) ∧ ∀ (dt : Measure (twCent d)) [dt.IsHaarMeasure] [dt.IsMulRightInvariant]
        (f : G n → ℂ), Continuous f → HasCompactSupport f →
          HasTO n μ d dt f ((∫ x, f (tw x (tw y d)) ∂μ) / dt.real Set.univ)
def StNonEll : Prop :=
  ∀ (n : ℕ) (d : G n), RegN d → (∀ x, tw x d ∉ KU n) → ∃ η : ℝ, 0 < η ∧ ∀ x, η ≤ uM (tw x d).val
def StTr : Prop :=
  ∀ (n : ℕ) [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] (κ : Measure (KU n))
    [κ.IsHaarMeasure] (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    (π : G n →* (U →L[ℂ] U)) (A : U →L[ℂ] U), IsUnitaryRep π → IsTopIrreducible π → IsThetaOp n π A → ∀ m : ℕ,
      ∃ w : G n → ℂ, Continuous w ∧ (∀ φ ∈ Shape n m, HasTrace (repOp π μ φ ∘L A) (∫ g, φ g * w g ∂μ)) ∧
        ∀ P : Poly n, P.totalDegree ≤ m → ∃ B : U →L[ℂ] U, (∀ v, B v = ∫ k : KU n, ev (k : G n).val P • π k v ∂κ) ∧
          HasTrace (B ∘L A) (∫ k : KU n, ev (k : G n).val P * w k ∂κ)
def StTrAd : Prop :=
  ∀ (n : ℕ) [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] (U : Type)
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U] (π : G n →* (U →L[ℂ] U)) (A : U →L[ℂ] U),
    IsUnitaryRep π → IsTopIrreducible π → IsThetaOp n π A → ∀ φ ∈ AdSpan n, HasTrace (repOp π μ φ ∘L A) 0
def StLim : Prop :=
  ∀ (n : ℕ) [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] (κ : Measure (KU n))
    [κ.IsHaarMeasure] [IsProbabilityMeasure κ] (F : ℝ → ℝ), IsProfile (n * n) F → ∃ c : ℂ, c ≠ 0 ∧
      ∀ (τ : Poly n) (P : ℕ → Poly n),
      (∀ w : G n → ℂ, Continuous w → Tendsto (fun t : ℝ => ∫ g, fam F τ P t g * w g ∂μ) atTop
        (𝓝 (c * ∫ k : KU n, ev (k : G n).val (τ * P (n * n)) * w k ∂κ))) ∧
      ∀ (s : G n) (z : Fin n → ℂ), s.val = diagonal z → (∀ a, ‖z a‖ = 1) → (Function.Injective fun a => z a ^ 2) →
        (∀ k ∈ KU n, ev (tw k s).val (τ * P (n * n)) = ev s.val (τ * P (n * n))) →
        Tendsto (fun t : ℝ => ∫ x, fam F τ P t (tw x s) ∂μ) atTop
          (𝓝 (c * ev s.val (τ * P (n * n)) / ∏ a, ∏ b, (1 + z a / z b)))
def StTopClass : Prop := ∀ (n : ℕ), ∀ k ∈ KU n, ∀ s ∈ KU n, ev (tw k s).val (topP n) = ev s.val (topP n)
def StAsm : Prop :=
  MQAlg → StInst → StTopVal → StTopClass → StHomot → PositivityTheory.Rg.Pc1.StProfile → StShape → StFam → StOrbAd → StOrbCpt → StNonEll →
    StTr → StTrAd → StLim → TwLef
end PositivityTheory.RgTw


