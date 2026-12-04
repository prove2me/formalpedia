-- Prove2me | solution 1 for GlobalTheory.KerT.UK.idxExp_dnN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:24:45.612533+00:00
-- url     : https://prove2.me/submissions/49a220b0-39ad-464f-b997-3e5b1d7ab03b

import Mathlib
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_49.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UkTermOfMoveStep
import Theorems.hex_05.hex_02.Thm_GlobalTheory_KerT_UK_intAt_smul_mem
import Theorems.hex_47.hex_ba.Thm_GlobalTheory_KerT_UK_mem_dnN_at
import Theorems.hex_33.hex_10.Thm_GlobalTheory_KerT_UK_exists_f_one
import Theorems.hex_89.hex_16.Thm_GlobalTheory_KerT_UK_exists_lift
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_84.hex_dc.Thm_GlobalTheory_CharValCompare_dt_eq
import Theorems.hex_5e.hex_5f.Thm_GlobalTheory_CharValCompare_dt_ne
import Theorems.hex_71.hex_f1.Thm_GlobalTheory_CharValCompare_exists_isFr
import Theorems.hex_3c.hex_da.Thm_GlobalTheory_CharValCompare_intAt_iff
import Theorems.hex_aa.hex_eb.Thm_GlobalTheory_CharValCompare_ordDet_eq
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open GlobalTheory GlobalTheory.KerT GlobalTheory.KerT.UK
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree (AgreeOff InBox moveScal idxExp locScal)
open GlobalTheory.CharValCompare (IsFr exists_isFr ordDet_eq intAt_iff dt dt_eq dt_ne)
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n a b : ℕ} {ST SG SG' : Finset (HeightOneSpectrum (𝓞 E))}
namespace GlobalTheory.KerT.UK
theorem _root_.solution {d : Deco E n ST SG} (hd : d.Ok) (P : ST) (hne : conjPrime₂ P.1 ≠ P.1) : idxExp P.1 d.N (d.dnN P) = 1 := by
  obtain ⟨φ, hφ⟩ := exists_lift hd P
  obtain ⟨e, he, hfe⟩ := exists_f_one hd P
  have he' : e ∈ d.at P.1 := le_locP _ _ he
  have hP := P.1.isPrime
  have hve : P.1.valuation E (φ e) = 1 :=
    le_antisymm (hφ e he').1 (not_lt.1 fun h => one_ne_zero (hfe.symm.trans ((hφ e he').2.2 h)))
  have he0 : φ e ≠ 0 := fun h => by simp [h] at hve
  obtain ⟨π, hπ⟩ := P.1.valuation_exists_uniformizer E
  have hπ0 : π ≠ 0 := fun h => by
    rw [h, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hπ1 : P.1.valuation E π < 1 := by rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have hc : P.1.valuation E ((π - 1) / φ e) ≤ 1 := by
    rw [map_div₀, hve, div_one]
    exact (Valuation.map_sub _ _ _).trans (max_le hπ1.le (by simp))
  set g := LinearMap.transvection (((π - 1) / φ e) • φ) e with hg
  have hdet : LinearMap.det g = π := by
    rw [hg, LinearMap.transvection.det, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ he0]
    ring
  have hgv : ∀ v, g v = v + ((π - 1) / φ e * φ v) • e := fun v => by
    rw [hg, LinearMap.transvection.apply, LinearMap.smul_apply, smul_eq_mul]
  have hφg : ∀ v, φ (g v) = π * φ v := fun v => by
    rw [hgv, map_add, map_smul, smul_eq_mul]
    field_simp
    ring
  have hkey : ∀ t : E, P.1.valuation E (π * t) < 1 ↔ P.1.valuation E t ≤ 1 := fun t => by
    by_cases ht : t = 0
    · simp [ht]
    · have h1 : P.1.valuation E t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
      rw [map_mul, hπ, ← WithZero.exp_log h1, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_lt_exp, WithZero.exp_le_exp]
      omega
  have hint : ∀ v, P.1.valuation E (φ v) ≤ 1 → ((π - 1) / φ e * φ v) • e ∈ d.at P.1 := fun v hv =>
    intAt_smul_mem (intAt_iff.2 (by rw [map_mul]; exact mul_le_one' hc hv)) he'
  obtain ⟨fr, hfr⟩ := exists_isFr P.1 hd.lat
  let g' := g.equivOfDetNeZero (hdet ▸ hπ0)
  have hg' : ∀ v, g' v = g v := fun v => rfl
  have hfr' : IsFr P.1 (d.dnN P) (g' * fr) := fun x => by
    rw [← hfr x, LinearEquiv.mul_apply, hg', mem_dnN_at hd P hne]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := (hφ _ h1).2.1 h2
      rw [hφg, hkey] at h3
      rw [hgv] at h1
      exact (Submodule.add_mem_iff_left _ (hint _ h3)).1 h1
    · intro h1
      have h3 : g (fr x) ∈ d.at P.1 := by
        rw [hgv]
        exact add_mem h1 (hint _ (hφ _ h1).1)
      refine ⟨h3, (hφ _ h3).2.2 ?_⟩
      rw [hφg, hkey]
      exact (hφ _ h1).1
  have hd' : dt (g' * fr) = π * dt fr := by
    rw [dt, map_mul, Units.val_mul, LinearEquiv.coe_det g', ← hdet]
    rfl
  have h1 : P.1.valuation E (dt fr) ≠ 0 := (Valuation.ne_zero_iff _).2 (dt_ne fr)
  unfold idxExp
  rw [ordDet_eq hfr', ordDet_eq hfr, hd', ordE, ordE, map_mul, hπ, WithZero.log_mul (by simp) h1, WithZero.log_exp]
  ring
end GlobalTheory.KerT.UK
