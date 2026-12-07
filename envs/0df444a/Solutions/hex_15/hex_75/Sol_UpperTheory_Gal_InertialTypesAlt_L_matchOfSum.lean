-- Prove2me | solution 1 for UpperTheory.Gal.InertialTypesAlt.L.matchOfSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:54:42.863693+00:00
-- url     : https://prove2.me/submissions/33d67387-42a3-41ea-9c3e-c95e916bdae5

import Mathlib
import Definitions.hex_3a.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_LiftFactorization
import Definitions.hex_65.hex_ca.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_OrbSum
import Definitions.hex_86.hex_39.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_CptCpt
import Definitions.hex_88.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_CptConj
import Definitions.hex_09.hex_60.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_MemTwCentConj
import Definitions.hex_fe.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_QuotFubiniHolds
import Definitions.hex_da.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_BrMain
import Definitions.hex_29.hex_8c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_OrbProper
import Definitions.hex_07.hex_99.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_MatchOfSum
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ec.hex_83.Thm_Formalism_L2_NC_HC_At_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_1e.hex_cc.Thm_GlobalTheory_ClassParam_Intw_mul
import Theorems.hex_5b.hex_f1.Thm_GlobalTheory_ClassParam_Iso_mul
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_cb.hex_15.Thm_GlobalTheory_LocGL_SupportRing_Pos_mul
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_e2.hex_fc.Thm_GlobalTheory_WeylGL_IntM_mul
import Theorems.hex_c7.hex_ab.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_mul
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_84.hex_2a.Thm_PositivityTheory_Rg_Tf_Loc_mem_twCent
import Theorems.hex_1d.hex_16.Thm_PositivityTheory_Rg_Tf_Loc_sigmaGL_one
import Theorems.hex_10.hex_e7.Thm_PositivityTheory_Rg_Tf_Loc_sigmaGL_pow
import Theorems.hex_ae.hex_86.Thm_PositivityTheory_Rg_Tf_Loc_twCent_commute_twNorm
import Theorems.hex_04.hex_3e.Thm_UpperTheory_Gal_InertialTypesAlt_L_cptConj
import Theorems.hex_31.hex_83.Thm_UpperTheory_Gal_InertialTypesAlt_L_cptCpt
import Theorems.hex_fb.hex_b3.Thm_UpperTheory_Gal_InertialTypesAlt_L_dict
import Theorems.hex_d1.hex_8b.Thm_UpperTheory_Gal_InertialTypesAlt_L_orbSum
import Theorems.hex_b1.hex_e2.Thm_UpperTheory_V_Z_Tf_Orb_centComm_holds
import Theorems.hex_56.hex_f0.Thm_UpperTheory_V_Z_Tf_Orb_extCont_holds
import Theorems.hex_35.hex_8d.Thm_UpperTheory_V_Z_Tf_Orb_gLTop_holds
import Theorems.hex_0f.hex_06.Thm_UpperTheory_V_Z_Tf_Orb_inclClosed_holds
import Theorems.hex_d3.hex_6c.Thm_UpperTheory_V_Z_Tf_Orb_orbProper_holds
import Theorems.hex_bf.hex_49.Thm_UpperTheory_V_Z_Tf_Orb_twCent
import Theorems.hex_ff.hex_77.Thm_UpperTheory_V_Z_Tf_Orb_twCent_holds
import Theorems.hex_68.hex_4d.Thm_UpperTheory_V_Z_Tf_Orb_unitSB_holds
import Theorems.hex_ab.hex_a1.Thm_UpperTheory_V_Z_Tf_Orb_untwist_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul


section
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets
open scoped Classical ENNReal
namespace UpperTheory.Gal.InertialTypesAlt.L
open PositivityTheory.Rg.Tf.Loc UpperTheory.V.Z.Tf.Orb
private theorem kSide (k : Type) [Field k] [CharZero k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n : ℕ) [MeasurableSpace (GL (Fin n) k)] [BorelSpace (GL (Fin n) k)]
    (μk : Measure (GL (Fin n) k)) (hμ : μk.IsHaarMeasure)
    (hk1 : μk (unitGL (n := Fin n) k : Set (GL (Fin n) k)) = 1)
    (U : Subgroup (GL (Fin n) k)) (f : GL (Fin n) k → ℂ)
    (hL : GlobalTheory.BCT.IsLevel (MonoidHom.id _) (unitGL k) U) (hH : GlobalTheory.BCT.IsHecke U f)
    (γ : GL (Fin n) k) (hγ : IsRegSemisimple γ) (μγ : Measure (Subgroup.centralizer {γ}))
    (hh : μγ.IsHaarMeasure) :
    IsCompact (GlobalTheory.BCT.cptPart (Subgroup.centralizer {γ}) : Set (GL (Fin n) k)) ∧
    ((μγ.real {t : Subgroup.centralizer {γ} |
        (t : GL (Fin n) k) ∈ GlobalTheory.BCT.cptPart (Subgroup.centralizer {γ})} : ℝ) ≠ 0) ∧
    orbIntegralC μk γ μγ f =
      ((μγ.real {t : Subgroup.centralizer {γ} |
        (t : GL (Fin n) k) ∈ GlobalTheory.BCT.cptPart (Subgroup.centralizer {γ})} : ℝ) : ℂ)⁻¹ *
        GlobalTheory.BCT.twOrb (MonoidHom.id _) (unitGL k) γ f := by
  obtain ⟨hLC, hSC, hT2, -, -⟩ := gLTop_holds k n
  haveI := hLC
  haveI := hSC
  haveI := hT2
  obtain ⟨hKo, hKc, -⟩ := unitSB_holds k n
  haveI : ValuativeExtension k k := ⟨fun _ _ => Iff.rfl⟩
  obtain ⟨hgen, hσ1, hTw, -⟩ := untwist_holds k n μk γ
  have hT : Subgroup.centralizer {γ} = GlobalTheory.BCT.twCent (MonoidHom.id (GL (Fin n) k)) γ := by
    ext g
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact Iff.rfl
  have hTcl : IsClosed (Subgroup.centralizer {γ} : Set (GL (Fin n) k)) := by
    rw [hT]
    show IsClosed {g : GL (Fin n) k | g * γ = γ * (MonoidHom.id (GL (Fin n) k)) g}
    exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  have hcommA : ∀ t ∈ Subgroup.centralizer {γ}, Commute t γ :=
    fun t ht => Subgroup.mem_centralizer_singleton_iff.1 ht
  have hcomm : ∀ a ∈ Subgroup.centralizer {γ}, ∀ b ∈ Subgroup.centralizer {γ}, Commute a b := by
    intro a ha b hb
    have hm : ∀ t ∈ Subgroup.centralizer {γ},
        Commute (t : Matrix (Fin n) (Fin n) k) (γ : Matrix (Fin n) (Fin n) k) := by
      intro t ht
      have h := Subgroup.mem_centralizer_singleton_iff.1 ht
      show (t : Matrix (Fin n) (Fin n) k) * γ = γ * t
      rw [← Units.val_mul, ← Units.val_mul, h]
    have h := centComm_holds k n (γ : Matrix (Fin n) (Fin n) k) a b hγ (hm a ha) (hm b hb)
    show a * b = b * a
    exact Units.ext (by rw [Units.val_mul, Units.val_mul]; exact h.eq)
  have hC := cptCpt k n γ _ hγ hTcl hcommA
  have hcm : CptMod (Subgroup.centralizer {γ})
      (fun x => f (x⁻¹ * γ * (MonoidHom.id (GL (Fin n) k)) x)) := by
    obtain ⟨D, hD, hDp⟩ := orbProper_holds k k 1 hgen n γ (hTw hγ) (tsupport f) hH.1
    refine ⟨D, hD, fun g hg => ?_⟩
    have hg' : twConj (sigmaGL (1 : Gal(k/k))) g γ ∈ tsupport f := by
      have he : twConj (sigmaGL (1 : Gal(k/k))) g γ = g⁻¹ * γ * g := by
        show g⁻¹ * γ * (sigmaGL (1 : Gal(k/k))) g = g⁻¹ * γ * g
        rw [hσ1 g]
      rw [he]
      exact subset_tsupport f hg
    obtain ⟨t, ht, d, hd, rfl⟩ := hDp g hg'
    refine ⟨t, ?_, d, hd, rfl⟩
    have h1 := (mem_twCent _ _ _).1 ht
    rw [hσ1 t] at h1
    rw [Subgroup.mem_centralizer_singleton_iff]
    calc t * γ = t * (t⁻¹ * γ * t) := by rw [h1]
      _ = γ * t := by group
  obtain ⟨hne, heq⟩ := orbSum (GL (Fin n) k) μk hμ (unitGL k) hKo hKc hk1 (MonoidHom.id _)
    continuous_id γ (Subgroup.centralizer {γ}) hT hcomm hC μγ hh U f hL hH hcm
  exact ⟨hC, hne, heq⟩
end UpperTheory.Gal.InertialTypesAlt.L
end

set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets
open scoped Classical ENNReal
open UpperTheory UpperTheory.Gal UpperTheory.Gal.InertialTypesAlt UpperTheory.Gal.InertialTypesAlt.L
open PositivityTheory.Rg.Tf.Loc UpperTheory.V.Z.Tf.Orb
namespace UpperTheory.Gal.InertialTypesAlt.L
theorem _root_.solution : MatchOfSum := by
  unfold MatchOfSum
  intro k E _ _ _ _ _ _ _ _ _ _ _ _ _ σ hgen n _ _ _ _ μE μk hμE hμk hE1 hk1 UE Uk φ f hLE hLk hHE hHk
    hmatch hsurj
  obtain ⟨hgal, hnorm, htw, -, hpair, hnormOf⟩ := dict k E σ hgen n
  obtain ⟨hLCE, hSCE, hT2E, -, -⟩ := gLTop_holds E n
  haveI := hLCE
  haveI := hSCE
  haveI := hT2E
  obtain ⟨hLCk, hSCk, hT2k, -, -⟩ := gLTop_holds k n
  haveI := hLCk
  haveI := hSCk
  haveI := hT2k
  obtain ⟨hKo, hKc, -⟩ := unitSB_holds E n
  obtain ⟨-, -, hcontE⟩ := extCont_holds k E
  have hgalg : ∀ g : GL (Fin n) E, (GlobalTheory.LBC.galAct σ n) g = (sigmaGL σ) g :=
    fun g => DFunLike.congr_fun hgal g
  have hθc : Continuous (GlobalTheory.LBC.galAct σ n) := by
    have h := (hcontE n).2 σ
    have he : (⇑(GlobalTheory.LBC.galAct σ n)) = ⇑(sigmaGL (n := Fin n) σ) := funext hgalg
    rw [he]
    exact h
  have hpow : (sigmaGL (n := Fin n) σ) ^ Module.finrank k E = 1 := by
    rw [← sigmaGL_pow, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one', sigmaGL_one]
  refine ⟨?_, ?_⟩
  · intro δ γ h μδ μγ hTw hnh hδ hγh hmap
    obtain ⟨hγ, hchar, hmem⟩ := hpair δ h γ hTw hnh
    obtain ⟨hCk, -, heqk⟩ := kSide k n μk hμk hk1 Uk f hLk hHk γ hγ μγ hγh
    obtain ⟨hTcl, hcomm⟩ := twCent_holds k E σ hgen n δ hTw
    have hT : PositivityTheory.Rg.Tf.Loc.twCent (sigmaGL σ) δ = GlobalTheory.BCT.twCent (GlobalTheory.LBC.galAct σ n) δ := by
      rw [hgal]
      exact htw δ
    have hCE : IsCompact (GlobalTheory.BCT.cptPart (PositivityTheory.Rg.Tf.Loc.twCent (sigmaGL σ) δ) : Set (GL (Fin n) E)) :=
      cptCpt E n (normGL σ δ) _ hTw hTcl (fun t ht => twCent_commute_twNorm (sigmaGL σ) hpow δ ht)
    have hcm : CptMod (PositivityTheory.Rg.Tf.Loc.twCent (sigmaGL σ) δ)
        (fun x => φ (x⁻¹ * δ * (GlobalTheory.LBC.galAct σ n) x)) := by
      obtain ⟨D, hD, hDp⟩ := orbProper_holds k E σ hgen n δ hTw (tsupport φ) hHE.1
      refine ⟨D, hD, fun g hg => ?_⟩
      have hg2 : φ (g⁻¹ * δ * (sigmaGL σ) g) ≠ 0 := by
        rw [← hgalg]
        exact hg
      exact hDp g (subset_tsupport φ hg2)
    obtain ⟨-, heqE⟩ := orbSum (GL (Fin n) E) μE hμE (unitGL E) hKo hKc hE1 (GlobalTheory.LBC.galAct σ n) hθc δ _
      hT hcomm hCE μδ hδ UE φ hLE hHE hcm
    have hvol := cptConj (GL (Fin n) E) (GL (Fin n) k) incl (inclClosed_holds k E n)
      (PositivityTheory.Rg.Tf.Loc.twCent (sigmaGL σ) δ) (Subgroup.centralizer {γ}) h hmem hCk μδ μγ hmap
    have hO : GlobalTheory.BCT.twOrb (GlobalTheory.LBC.galAct σ n) (unitGL E) δ φ =
        GlobalTheory.BCT.twOrb (MonoidHom.id (GL (Fin n) k)) (unitGL k) γ f :=
      hmatch δ (by rw [hnorm]; exact hTw) γ (by rw [hnorm]; exact hchar)
    have hL : twOrbIntegralC (sigmaGL σ) μE δ μδ φ = quotIntegral μE _ μδ
        (fun x => φ (x⁻¹ * δ * (GlobalTheory.LBC.galAct σ n) x)) := by
      refine congrArg (quotIntegral μE _ μδ) (funext fun x => ?_)
      show φ (x⁻¹ * δ * (sigmaGL σ) x) = φ (x⁻¹ * δ * (GlobalTheory.LBC.galAct σ n) x)
      rw [hgalg]
    rw [heqk, hL, heqE, hO, hvol]
  · intro γ μγ hγ hno hγh
    obtain ⟨-, -, heqk⟩ := kSide k n μk hμk hk1 Uk f hLk hHk γ hγ μγ hγh
    rw [heqk]
    have h0 : GlobalTheory.BCT.twOrb (MonoidHom.id (GL (Fin n) k)) (unitGL k) γ f = 0 := by
      by_contra hne
      obtain ⟨δ, hδ⟩ := hsurj γ hγ hne
      exact hno ⟨δ, hnormOf δ γ hγ (by rw [← hnorm]; exact hδ)⟩
    rw [h0, mul_zero]
end UpperTheory.Gal.InertialTypesAlt.L
