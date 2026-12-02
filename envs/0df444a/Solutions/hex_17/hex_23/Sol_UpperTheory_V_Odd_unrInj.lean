-- Prove2me | solution 1 for UpperTheory.V.Odd.unrInj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:23:57.130153+00:00
-- url     : https://prove2.me/submissions/26f206d2-7aef-4079-a6e6-97664763571c

import Definitions.hex_21.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZeroMemUnrHom
import Definitions.hex_26.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ZmodToQZ
import Definitions.hex_c4.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ToGalDict
import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
import Definitions.hex_ee.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbFam
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_6a.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_GalOfCyc
import Definitions.hex_39.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_FnCycMap
import Definitions.hex_36.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_TorsRep
import Definitions.hex_20.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_CobOne
import Definitions.hex_e0.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_FixLev
import Definitions.hex_ec.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_UnrInj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_d0.hex_1b.Thm_ReciprocityTheory_Gal_continuous_toGS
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
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_33.hex_5f.Thm_UpperTheory_V_Base_galEmbFam
import Theorems.hex_74.hex_3a.Thm_UpperTheory_V_Base_galEmbTop
import Theorems.hex_39.hex_b6.Thm_UpperTheory_V_Base_places
import Theorems.hex_8a.hex_bd.Thm_UpperTheory_V_Base_range_galEmb
import Theorems.hex_17.hex_7d.Thm_UpperTheory_V_Kum_fnCyc
import Theorems.hex_16.hex_8d.Thm_UpperTheory_V_Kum_galOfCyc
import Theorems.hex_d0.hex_e7.Thm_UpperTheory_V_Kum_zmodToQZ
import Theorems.hex_b0.hex_64.Thm_UpperTheory_V_LDataCardLeFinrank_qzG_apply
import Theorems.hex_9a.hex_67.Thm_UpperTheory_V_LDataCardLeFinrank_qzTw_comp_toGS
import Theorems.hex_38.hex_b5.Thm_UpperTheory_V_Odd_cobOne
import Theorems.hex_bc.hex_a2.Thm_UpperTheory_V_Odd_torsRep
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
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
attribute [local simp] GlobalTheory.CycInertial.coe_gen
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
attribute [local simp] UpperTheory.V.B5.dirOf_unit
attribute [local simp] UpperTheory.V.B5.ev_single


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd
private theorem unrInj_smul {l : ℕ} [Fact l.Prime] {u : ℤ_[l]ˣ} (hu : u ∈ KStar.TotallyRealRoots.princ l 1) {x : QZ l}
    (hx : (l : ℤ_[l]) • x = 0) : (u : ℤ_[l]) • x = x := by
  obtain ⟨ι, hinj, hrange, hsmul⟩ := UpperTheory.V.Kum.zmodToQZ l 1
  have hmem : x ∈ Set.range ι := (hrange x).2 (by simpa using hx)
  obtain ⟨a, rfl⟩ := hmem
  have hu' : PadicInt.toZModPow 1 (u : ℤ_[l]) = 1 := by
    have h := hu
    rw [KStar.TotallyRealRoots.princ, MonoidHom.mem_ker] at h
    exact congrArg Units.val h
  rw [← hsmul, hu', one_mul]
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd
set_option maxHeartbeats 400000
namespace UpperTheory.V.Odd
theorem _root_.solution :
    ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (D : LData E Ω l) (e : ℤ), ∃ f : Submodule.torsionBy ℤ_[l] (H1 (qzTw D e)) (l : ℤ_[l]) → UnrHom (Fn E Ω l 1) Ω l, Function.Injective f := by
  intro E Ω _ _ _ _ _ l _ D e
  classical
  obtain ⟨ι, hinj, hrange, -⟩ := UpperTheory.V.Kum.zmodToQZ l 1
  let eq1 := ZMod.ringEquivCongr (pow_one l)
  haveI hcyc := (UpperTheory.V.Kum.fnCyc E Ω l 1).1
  have hgal : galOf E (Fn E Ω l 1) Ω = levU l (galOf E E Ω) 1 :=
    UpperTheory.V.Kum.galOfCyc E Ω l 1 E (Fn E Ω l 1)
  have key : ∀ z : Z1 (qzTw D e), (∀ g, (l : ℤ_[l]) • (z : GS Ω (↑D.S : Set (HeightOneSpectrum (𝓞 E))) → QZ l) g = 0) →
      ∃ φ : UnrHom (Fn E Ω l 1) Ω l, ∀ σ,
        ι (eq1.symm (φ.1 σ)) = (z : GS Ω (↑D.S : Set (HeightOneSpectrum (𝓞 E))) → QZ l) (toGS Ω (↑D.S : Set (HeightOneSpectrum (𝓞 E))) (galEmb E (Fn E Ω l 1) Ω σ)) := by
    intro z hz
    have hzc : Continuous (z : GS Ω (↑D.S : Set (HeightOneSpectrum (𝓞 E))) → QZ l) := z.2.1
    have hzco : ∀ g h, (z : GS Ω (↑D.S : Set (HeightOneSpectrum (𝓞 E))) → QZ l) (g * h) = (z : GS Ω (↑D.S : Set (HeightOneSpectrum (𝓞 E))) → QZ l) g + (qzTw D e g) ((z : GS Ω (↑D.S : Set (HeightOneSpectrum (𝓞 E))) → QZ l) h) := z.2.2
    let w : G (Fn E Ω l 1) Ω → QZ l := fun σ => (z : GS Ω (↑D.S : Set (HeightOneSpectrum (𝓞 E))) → QZ l) (toGS Ω (↑D.S : Set (HeightOneSpectrum (𝓞 E))) (galEmb E (Fn E Ω l 1) Ω σ))
    have hwt : ∀ σ, w σ ∈ Set.range ι := fun σ => (hrange _).2 (by simpa using hz _)
    let φ : G (Fn E Ω l 1) Ω → ZMod l := fun σ => eq1 (Function.invFun ι (w σ))
    have hφ : ∀ σ, ι (eq1.symm (φ σ)) = w σ := by
      intro σ
      simp only [φ, RingEquiv.symm_apply_apply]
      exact Function.invFun_eq (hwt σ)
    have hdet : ∀ σ (c : ZMod l), ι (eq1.symm c) = w σ → φ σ = c := by
      intro σ c h
      have h2 := hφ σ
      rw [← h] at h2
      have h3 := hinj h2
      simpa using congrArg eq1 h3
    have hmul : ∀ a b, w (a * b) = w a + w b := by
      intro a b
      have hg := hzco (toGS Ω (↑D.S : Set (HeightOneSpectrum (𝓞 E))) (galEmb E (Fn E Ω l 1) Ω a)) (toGS Ω (↑D.S : Set (HeightOneSpectrum (𝓞 E))) (galEmb E (Fn E Ω l 1) Ω b))
      have h1 : (qzTw D e) (toGS Ω (↑D.S : Set (HeightOneSpectrum (𝓞 E))) (galEmb E (Fn E Ω l 1) Ω a)) = qzG E Ω l e (galEmb E (Fn E Ω l 1) Ω a) := by
        rw [← qzTw_comp_toGS D e]
        rfl
      have hm := galEmb_mem E (Fn E Ω l 1) Ω a
      rw [hgal] at hm
      have hu : (cycZ E Ω l (galEmb E (Fn E Ω l 1) Ω a)) ^ (-e) ∈ KStar.TotallyRealRoots.princ l 1 :=
        Subgroup.zpow_mem (KStar.TotallyRealRoots.princ l 1) (Subgroup.mem_comap.1 hm.2) _
      rw [h1, qzG_apply, unrInj_smul hu (by simpa using hz _), ← map_mul, ← map_mul] at hg
      exact hg
    have hz1 : (z : GS Ω (↑D.S : Set (HeightOneSpectrum (𝓞 E))) → QZ l) 1 = 0 := by
      have h := hzco 1 1
      rw [map_one, mul_one, Module.End.one_apply] at h
      simpa using h
    have hwc : Continuous w :=
      hzc.comp ((continuous_toGS Ω _).comp (galEmbTop E (Fn E Ω l 1) Ω).1.continuous)
    refine ⟨⟨φ, ?_, ?_, ?_⟩, hφ⟩
    · exact ((IsLocallyConstant.iff_continuous w).2 hwc).comp (fun y => eq1 (Function.invFun ι y))
    · intro a b
      apply hdet
      rw [map_add, map_add, hφ, hφ, hmul]
    · intro A hA g hg
      have hg' : galEmb E (Fn E Ω l 1) Ω g ∈ Ine A := by
        have h := ((galEmbFam E (Fn E Ω l 1) Ω l).1 A).2
        rw [← h] at hg
        exact hg
      have h1 : toGS Ω (↑D.S : Set (HeightOneSpectrum (𝓞 E))) (galEmb E (Fn E Ω l 1) Ω g) = 1 := by
        by_cases htop : A = ⊤
        · have h := ((places E Ω l A).2.1 htop).1
          rw [h, Subgroup.mem_bot] at hg'
          rw [hg', map_one]
        · obtain ⟨v, hv⟩ := (places E Ω l A).1 htop
          rw [toGS, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
          apply Subgroup.le_topologicalClosure
          apply Subgroup.subset_normalClosure
          have hvS : v ∈ (↑D.S : Set (HeightOneSpectrum (𝓞 E)))ᶜ := by
            intro h
            rw [D.hS] at h
            exact hA (((places E Ω l A).2.2.1 v hv).2 h)
          exact Set.mem_iUnion₂.2 ⟨v, hvS, Set.mem_iUnion₂.2 ⟨A, hv, hg'⟩⟩
      apply hdet
      simp only [w, h1, hz1, map_zero]
  choose zf hzf using fun x : Submodule.torsionBy ℤ_[l] (H1 (qzTw D e)) (l : ℤ_[l]) =>
    UpperTheory.V.Odd.torsRep E Ω l D e x.1 ((Submodule.mem_torsionBy_iff _ _).1 x.2)
  choose φf hφf using fun x => key (zf x) (hzf x).2
  refine ⟨φf, ?_⟩
  intro x y hxy
  have hv : ∀ σ, (zf x : GS Ω (↑D.S : Set (HeightOneSpectrum (𝓞 E))) → QZ l) (toGS Ω (↑D.S : Set (HeightOneSpectrum (𝓞 E))) (galEmb E (Fn E Ω l 1) Ω σ)) =
      (zf y : GS Ω (↑D.S : Set (HeightOneSpectrum (𝓞 E))) → QZ l) (toGS Ω (↑D.S : Set (HeightOneSpectrum (𝓞 E))) (galEmb E (Fn E Ω l 1) Ω σ)) := by
    intro σ
    rw [← hφf x σ, ← hφf y σ, hxy]
  apply Subtype.ext
  rw [(hzf x).1, (hzf y).1, ← sub_eq_zero, ← Submodule.Quotient.mk_sub]
  apply UpperTheory.V.Odd.cobOne E Ω l D e
  intro g hg
  rw [← range_galEmb E (Fn E Ω l 1) Ω] at hg
  obtain ⟨σ, rfl⟩ := hg
  simp only [Submodule.coe_sub, Pi.sub_apply]
  rw [hv σ, sub_self]
end UpperTheory.V.Odd
