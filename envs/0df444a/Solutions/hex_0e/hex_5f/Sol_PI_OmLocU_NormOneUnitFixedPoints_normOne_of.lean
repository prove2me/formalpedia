-- Prove2me | solution 1 for PI.OmLocU.NormOneUnitFixedPoints.normOne_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:27:27.560452+00:00
-- url     : https://prove2.me/submissions/77114d84-b212-4400-88b3-18a5272a5376

import Mathlib
import Definitions.hex_e7.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_GramInvOHolds
import Definitions.hex_7b.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_SigRAlgebraMap
import Definitions.hex_2e.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_NormLeOfNear
import Definitions.hex_73.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OBas1OfUnitV
import Definitions.hex_fb.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_MemUnifOIff
import Definitions.hex_4b.hex_94.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_NormOneUnitFixedPoints
import Theorems.hex_b7.hex_e2.Thm_PI_OmLocU_NormOneUnitFixedPoints_sc_mul_ne_one
import Theorems.hex_d8.hex_e5.Thm_PI_OmLocU_NormOneUnitFixedPoints_sc_mul_sc
import Theorems.hex_d4.hex_f6.Thm_PI_OmLocU_NormOneUnitFixedPoints_fix_int_sc
import Theorems.hex_3c.hex_49.Thm_PI_OmLocU_NormOneUnitFixedPoints_redR_eq_zero
import Theorems.hex_e9.hex_8f.Thm_PI_OmLocU_NormOneUnitFixedPoints_sc_mem
import Theorems.hex_0c.hex_eb.Thm_PI_OmLocU_NormOneUnitFixedPoints_sc_eq
import Theorems.hex_da.hex_30.Thm_P2M_PI_OmLocU_NormOneUnitFixedPoints_sigR_sc__ac17181b60ed
import Theorems.hex_aa.hex_d2.Thm_PI_OmLocU_NormOneUnitFixedPoints_norm_le_one_of
import Theorems.hex_7e.hex_a4.Thm_PI_OmLocU_NormOneUnitFixedPoints_norm_eq_one_of
import Theorems.hex_a3.hex_e9.Thm_PI_OmLocU_NormOneUnitFixedPoints_exists_theta
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fa.hex_d4.Thm_PI_OmLocU_Nrm_ff_binary
import Theorems.hex_d0.hex_a0.Thm_PI_OmLocU_Nrm_solve_int
import Theorems.hex_ec.hex_ce.Thm_PI_OmLocU_Orb_sigR_invol
import Theorems.hex_04.hex_fe.Thm_PI_OmLocU_UnN_sigR_mem
import Theorems.hex_62.hex_c8.Thm_PI_OmLocU_mem_unifO_iff
import Theorems.hex_14.hex_19.Thm_PI_OmLocU_oEv_mul
import Theorems.hex_af.hex_c7.Thm_PI_OmLocU_unifEx_holds
import Theorems.hex_17.hex_99.Thm_PI_VolStabSW_red_surj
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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
open PI PI.OmLocU PI.OmLocU.NormOneUnitFixedPoints
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain
open PI.VolStabSW PI.OmLocU
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F))
namespace PI.OmLocU.NormOneUnitFixedPoints
theorem _root_.solution (hRes : PI.OmLocU.Red.ResAlg σ J ψ v) : PI.OmLocU.Orb.NormOne σ J ψ v := by
  classical
  intro hstd hun u hu0 hus hinv
  obtain ⟨u', hu'0, huu'⟩ := hinv
  have hcm : IsCMExt F E σ := hstd.1
  obtain ⟨ϖ, hϖ⟩ := unifEx_holds v
  obtain ⟨θ, hθ0, hθd⟩ := exists_theta σ J ψ v hRes hstd hun hϖ
  set θs := sigR (Fv F v) σ θ with hθs
  have hθs0 : θs ∈ OEv (E := E) v := PI.OmLocU.UnN.sigR_mem σ v hθ0
  have hθinv : sigR (Fv F v) σ θs = θ := PI.OmLocU.Orb.sigR_invol (v := v) σ hcm θ
  obtain ⟨t, ht, hT⟩ := fix_int_sc σ v hcm (oEv_add v hθ0 hθs0) (by rw [map_add, hθinv, add_comm])
  obtain ⟨m, hm, hM⟩ := fix_int_sc σ v hcm (oEv_mul v hθ0 hθs0) (by rw [map_mul, hθinv, mul_comm])
  obtain ⟨ε, hε, hU⟩ := fix_int_sc σ v hcm hu0 hus
  have hus' : sigR (Fv F v) σ u' = u' := by
    have h1 : sigR (Fv F v) σ u' * u = 1 := by
      rw [← hus, ← map_mul, show u' * u = 1 by rw [mul_comm]; exact huu', map_one]
    calc sigR (Fv F v) σ u' = sigR (Fv F v) σ u' * (u * u') := by rw [huu', mul_one]
      _ = (sigR (Fv F v) σ u' * u) * u' := by ring
      _ = u' := by rw [h1, one_mul]
  obtain ⟨ε', hε', hU'⟩ := fix_int_sc σ v hcm hu'0 hus'

  have hDsc : sc (E := E) v (t ^ 2 - 4 * m) = (θ - θs) * (θ - θs) := by
    have e : (θ - θs) * (θ - θs) = (θ + θs) * (θ + θs) - 4 * (θ * θs) := by ring
    rw [e, hT, hM, sc_eq, sc_eq, sc_eq]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    ring
  obtain ⟨tO, htO⟩ : ∃ tO : v.adicCompletionIntegers F, (tO : Fv F v) = t := ⟨⟨t, ht⟩, rfl⟩
  obtain ⟨mO, hmO⟩ : ∃ mO : v.adicCompletionIntegers F, (mO : Fv F v) = m := ⟨⟨m, hm⟩, rfl⟩
  obtain ⟨eO, heO⟩ : ∃ eO : v.adicCompletionIntegers F, (eO : Fv F v) = ε' := ⟨⟨ε', hε'⟩, rfl⟩
  have hDc : ((tO ^ 2 - 4 * mO : v.adicCompletionIntegers F) : Fv F v) = t ^ 2 - 4 * m := by
    push_cast
    rw [htO, hmO]
    rfl
  have hDint : t ^ 2 - 4 * m ∈ v.adicCompletionIntegers F := hDc ▸ (tO ^ 2 - 4 * mO).2
  have hDv : ¬ Valued.v (t ^ 2 - 4 * m) < 1 := by
    intro hlt
    obtain ⟨d, hd⟩ := (mem_unifO_iff v hϖ (⟨_, hDint⟩ : v.adicCompletionIntegers F)).2 hlt
    apply hθd
    refine ⟨sc (E := E) v d, sc_mem v d.2, ?_⟩
    rw [← hDsc, sc_mul_sc]
    exact congrArg (sc (E := E) v) hd
  have hε'1 : ¬ Valued.v ε' < 1 := by
    intro hlt
    apply sc_mul_ne_one v hε' hlt (hU ▸ hu0 : sc (E := E) v ε ∈ OEv (E := E) v)
    rw [← hU', ← hU, mul_comm]
    exact huu'

  haveI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  letI := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  have hDk : redR v tO ^ 2 - 4 * redR v mO ≠ 0 := by
    intro h0
    apply hDv
    have h1 : redR v (tO ^ 2 - 4 * mO) = 0 := by
      rw [map_sub, map_mul, map_pow, map_ofNat]
      exact h0
    have h2 := (redR_eq_zero v _).1 h1
    rwa [hDc] at h2
  obtain ⟨xb, yb, hxy⟩ := PI.OmLocU.Nrm.ff_binary (redR v tO) (redR v mO) (redR v eO) hDk
  obtain ⟨x0, hx0, hx0r⟩ := red_surj v xb
  obtain ⟨y0, hy0, hy0r⟩ := red_surj v yb
  obtain ⟨xO, hxO⟩ : ∃ xO : v.adicCompletionIntegers F, (xO : Fv F v) = x0 := ⟨⟨x0, hx0⟩, rfl⟩
  obtain ⟨yO, hyO⟩ : ∃ yO : v.adicCompletionIntegers F, (yO : Fv F v) = y0 := ⟨⟨y0, hy0⟩, rfl⟩
  have hres : redR v (xO ^ 2 + tO * xO * yO + mO * yO ^ 2 - eO) = 0 := by
    rw [map_sub, map_add, map_add, map_mul, map_mul, map_mul, map_pow, map_pow]
    have ex : redR v xO = xb := by
      show red v (xO : Fv F v) = xb
      rw [hxO]
      exact hx0r
    have ey : redR v yO = yb := by
      show red v (yO : Fv F v) = yb
      rw [hyO]
      exact hy0r
    rw [ex, ey, hxy, sub_self]
  have hrc : ((xO ^ 2 + tO * xO * yO + mO * yO ^ 2 - eO : v.adicCompletionIntegers F) : Fv F v) =
      x0 ^ 2 + t * x0 * y0 + m * y0 ^ 2 - ε' := by
    push_cast
    rw [hxO, hyO, htO, hmO, heO]
  have h0 : ‖x0 ^ 2 + t * x0 * y0 + m * y0 ^ 2 - ε'‖ < 1 := by
    have h3 := (redR_eq_zero v _).1 hres
    rw [hrc] at h3
    exact Valued.toNormedField.norm_lt_one_iff.2 h3
  obtain ⟨x, y, hx, hy, hq⟩ := PI.OmLocU.Nrm.solve_int t m ε' x0 y0 (norm_le_one_of v ht) (norm_le_one_of v hm)
    (norm_eq_one_of v hDint hDv) (norm_eq_one_of v hε' hε'1) (norm_le_one_of v hx0) (norm_le_one_of v hy0) h0
  have hxi : x ∈ v.adicCompletionIntegers F := Valued.toNormedField.norm_le_one_iff.1 hx
  have hyi : y ∈ v.adicCompletionIntegers F := Valued.toNormedField.norm_le_one_iff.1 hy
  refine ⟨sc (E := E) v x + sc (E := E) v y * θ, oEv_add v (sc_mem v hxi) (oEv_mul v (sc_mem v hyi) hθ0), ?_⟩
  have hl : sigR (Fv F v) σ (sc (E := E) v x + sc (E := E) v y * θ) = sc (E := E) v x + sc (E := E) v y * θs := by
    rw [map_add, map_mul, sigR_sc', sigR_sc']
  rw [hl]
  have e1 : (sc (E := E) v x + sc (E := E) v y * θs) * (sc (E := E) v x + sc (E := E) v y * θ) =
      sc (E := E) v x * sc (E := E) v x + sc (E := E) v x * sc (E := E) v y * (θ + θs) +
        sc (E := E) v y * sc (E := E) v y * (θ * θs) := by ring
  have e2 : sc (E := E) v x * sc (E := E) v x + sc (E := E) v x * sc (E := E) v y * sc (E := E) v t +
      sc (E := E) v y * sc (E := E) v y * sc (E := E) v m = sc (E := E) v (x ^ 2 + t * x * y + m * y ^ 2) := by
    simp only [sc_eq, map_add, map_mul, map_pow]
    ring
  rw [e1, hT, hM, e2, hq, ← hU', mul_comm]
  exact huu'
end PI.OmLocU.NormOneUnitFixedPoints
