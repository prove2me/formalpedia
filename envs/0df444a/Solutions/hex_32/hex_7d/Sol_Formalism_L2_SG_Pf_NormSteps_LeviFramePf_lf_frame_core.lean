-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NormSteps.LeviFramePf.lf_frame_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:12:31.26778+00:00
-- url     : https://prove2.me/submissions/e39585bc-5759-4d63-8a8a-921bf164577c

import Mathlib
import Definitions.hex_d1.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoS
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_e4.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviFrame
import Theorems.hex_0e.hex_8b.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_lf_memL_smul
import Theorems.hex_17.hex_79.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_lf_mL_le
import Theorems.hex_fb.hex_0c.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_lf_hA_sum_right
import Theorems.hex_c5.hex_48.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_lf_hA_cong
import Theorems.hex_14.hex_66.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_lf_eps_vec_cong
import Theorems.hex_6c.hex_d9.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_lf_inv_on
import Theorems.hex_c7.hex_3b.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_lf_proj_orth
import Theorems.hex_e4.hex_fc.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_lf_proj_mem
import Theorems.hex_ca.hex_d6.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_lf_proj_cong
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_55.hex_25.Thm_Formalism_L2_SG_Pf_unitaryCongruence_Z_sum
import Theorems.hex_22.hex_e5.Thm_Formalism_L2_SG_Pf_unitaryCongruence_sigA_mem
import Theorems.hex_4a.hex_97.Thm_Formalism_L2_SG_Pf_unitaryCongruence_sigA_sigA
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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


section
noncomputable section
open scoped TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Matrix
namespace Formalism.L2.SG.Pf.NormSteps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace LeviFramePf
open Formalism.L2.SG.Pf.unitaryCongruence
section Gen
variable (I : AutInst) (g : ℕ)
private theorem hA_smul_right_eq_mul (I : AutInst) (x y : VA I) (a : I.E ⊗[I.F] Af I.F) :
    hA I x (a • y) = a * hA I x y := by
  unfold hA Formalism.UG.hform
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
private theorem hA_smul_left_eq_sigA_mul (I : AutInst) (x y : VA I) (a : I.E ⊗[I.F] Af I.F) :
    hA I (a • x) y = sigA I a * hA I x y := by
  unfold hA Formalism.UG.hform sigA
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
private theorem zMod'_mul_of_mem_intAf (I : AutInst) (g : ℕ) {c a : I.E ⊗[I.F] Af I.F} (hc : c ∈ IntAf I.F I.E)
    (ha : ZMod' I g a) : ZMod' I g (c * a) := by
  obtain ⟨t, ht, rfl⟩ := ha
  exact ⟨c * t, mul_mem hc ht, by ring⟩
end Gen
section Eps
variable {I : AutInst} {g : ℕ} {ε : I.E ⊗[I.F] Af I.F}
end Eps
section Proj
variable (I : AutInst) {ι : Type} [Fintype ι] [DecidableEq ι] (ε : I.E ⊗[I.F] Af I.F) (uR : ι → VA I)
  (Q : Matrix ι ι (I.E ⊗[I.F] Af I.F))
end Proj
section HidaSetting
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u : D.what₂.Word)
end HidaSetting
end LeviFramePf
namespace LeviOntoSPf
open LeviFramePf
end LeviOntoSPf
end Formalism.L2.SG.Pf.NormSteps
end
end

set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NormSteps.LeviFramePf
open Formalism.L2.SG.Pf.unitaryCongruence
namespace Formalism.L2.SG.Pf.NormSteps.LeviFramePf
theorem _root_.solution (I : AutInst) (g : ℕ) {ε : I.E ⊗[I.F] Af I.F} (hεO : ε ∈ IntAf I.F I.E)
    (hεε : ε * ε = ε) (hσε : sigA I ε = ε) (h1ε : ZMod' I g (1 - ε))
    (hU : ∀ s ∈ IntAf I.F I.E, ∃ s' ∈ IntAf I.F I.E, ε * ((1 + (g : I.E ⊗[I.F] Af I.F) * s) * s') = ε)
    {ι : Type} [Fintype ι] [DecidableEq ι] (uR u0 : ι → VA I) (Q0 : Matrix ι ι (I.E ⊗[I.F] Af I.F))
    (hQ0O : ∀ k l, Q0 k l ∈ IntAf I.F I.E) (hQ0 : Q0 * Q0 = 1) (hu0 : ∀ k, u0 k ∈ I.Lf)
    (hc : ∀ k, ε • (uR k - u0 k) ∈ mL I g) (hgr : ∀ k l, ZMod' I g (hA I (u0 k) (u0 l) - Q0 k l))
    {m : ℕ} (ew : I.E ⊗[I.F] Af I.F) (bw bwd : Fin m → VA I) (hewi : ew * ew = ew)
    (hewO : ew ∈ IntAf I.F I.E) (hbL : ∀ i, bw i ∈ I.Lf ∧ bwd i ∈ I.Lf) (hbw : ∀ i, bw i = ew • bw i)
    (hbwd : ∀ i, bwd i = sigA I ew • bwd i)
    (hdual : ∀ i j, ZMod' I g (hA I (bwd i) (bw j) - if i = j then ew else 0))
    (hW : ∀ k j, ZMod' I g (hA I (u0 k) (bw j)) ∧ ZMod' I g (hA I (u0 k) (bwd j))) :
    ∃ (η : I.E ⊗[I.F] Af I.F) (b d : Fin m → VA I), η ∈ IntAf I.F I.E ∧ η * η = η ∧ η * ew = η ∧
      ZMod' I g (ew - η) ∧
      (∀ s ∈ IntAf I.F I.E, ∃ s' ∈ IntAf I.F I.E, η * ((1 + (g : I.E ⊗[I.F] Af I.F) * s) * s') = η) ∧
      (∀ i, b i ∈ I.Lf ∧ d i ∈ I.Lf ∧ η • b i = b i ∧ sigA I η • d i = d i) ∧
      (∀ k i, hA I (uR k) (b i) = 0 ∧ hA I (uR k) (d i) = 0) ∧
      (∀ i j, hA I (d i) (b j) = if i = j then η else 0) ∧
      ∀ i j, ZMod' I g (hA I (bwd i) (b j) - if i = j then ew else 0) ∧
        ZMod' I g (hA I (d i) (bw j) - if i = j then ew else 0) := by
  classical
  have hεu : ∀ k, ε • uR k - u0 k ∈ mL I g := fun k => by
    have h2 := lf_eps_vec_cong h1ε (hu0 k)
    have e : ε • uR k - u0 k = ε • (uR k - u0 k) + (ε • u0 k - u0 k) := by rw [smul_sub]; abel
    rw [e]
    exact (mL I g).add_mem (hc k) h2
  have huL : ∀ k, ε • uR k ∈ I.Lf := fun k => by
    have e : ε • uR k = (ε • uR k - u0 k) + u0 k := by abel
    rw [e]
    exact I.Lf.add_mem (lf_mL_le I g (hεu k)) (hu0 k)
  have hz0 : ∀ v : VA I, v - v ∈ mL I g := fun v => by
    rw [sub_self]
    exact (mL I g).zero_mem
  have hG : ∀ k l, ZMod' I g (ε * lfGram I uR k l - Q0 k l) := fun k l => by
    have e1 : ε * lfGram I uR k l = hA I (ε • uR k) (ε • uR l) := by
      simp only [lfGram, Matrix.of_apply]
      rw [hA_smul_left_eq_sigA_mul, hA_smul_right_eq_mul, hσε, ← mul_assoc, hεε]
    have h1 := lf_hA_cong I g (hu0 k) (huL l) (hεu k) (hεu l)
    have h2 := Z_add (ha := h1) (hb := hgr k l)
    convert h2 using 1
    rw [e1]
    ring
  have hGQ : ∀ k l, ZMod' I g (ε * (lfGram I uR * Q0) k l - (1 : Matrix ι ι (I.E ⊗[I.F] Af I.F)) k l) := fun k l => by
    have hs := Z_sum (I := I) (g := g) (s := Finset.univ)
      (f := fun m => Q0 m l * (ε * lfGram I uR k m - Q0 k m))
      (h := fun m _ => zMod'_mul_of_mem_intAf I g (hQ0O m l) (hG k m))
    convert hs using 1
    try dsimp only
    rw [← hQ0, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  choose tG htG heG using hGQ
  obtain ⟨M, hMO, hM1, -, -⟩ := lf_inv_on I g hεO hU (Matrix.of tG) (fun i j => htG i j)
  have hE : ε • (lfGram I uR * Q0) = ε • (1 + (g : I.E ⊗[I.F] Af I.F) • Matrix.of tG) := by
    ext k l
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.of_apply]
    linear_combination ε * heG k l - (lfGram I uR * Q0) k l * hεε
  have hPQ : ε • (lfGram I uR * (Q0 * M)) = ε • 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.smul_mul, hE, Matrix.smul_mul, hM1]
  have hQ : ∀ k l, (Q0 * M) k l ∈ IntAf I.F I.E := fun k l => by
    rw [Matrix.mul_apply]
    exact sum_mem fun m _ => mul_mem (hQ0O k m) (hMO m l)
  have hZy : ∀ y, y ∈ I.Lf → (∀ l, ZMod' I g (hA I (u0 l) y)) → ∀ l, ZMod' I g (hA I (ε • uR l) y) :=
    fun y hy hy0 l => by
      have h1 := lf_hA_cong I g (hu0 l) hy (hεu l) (hz0 y)
      have h2 := Z_add (ha := h1) (hb := hy0 l)
      simpa using h2
  obtain ⟨b', hb'L, hb'o, hb'c⟩ : ∃ b' : Fin m → VA I, (∀ i, b' i ∈ I.Lf) ∧
      (∀ i k, hA I (uR k) (b' i) = 0) ∧ ∀ i, b' i - bw i ∈ mL I g :=
    ⟨fun i => lfProj I ε uR (Q0 * M) (bw i),
      fun i => lf_proj_mem I ε uR (Q0 * M) hεO hεε hσε huL hQ (hbL i).1,
      fun i k => lf_proj_orth I ε uR (Q0 * M) hPQ (bw i) k,
      fun i => lf_proj_cong I ε uR (Q0 * M) g hεε hσε h1ε huL hQ (hbL i).1
        (hZy (bw i) (hbL i).1 fun l => (hW l i).1)⟩
  obtain ⟨d', hd'L, hd'o, hd'c⟩ : ∃ d' : Fin m → VA I, (∀ i, d' i ∈ I.Lf) ∧
      (∀ i k, hA I (uR k) (d' i) = 0) ∧ ∀ i, d' i - bwd i ∈ mL I g :=
    ⟨fun i => lfProj I ε uR (Q0 * M) (bwd i),
      fun i => lf_proj_mem I ε uR (Q0 * M) hεO hεε hσε huL hQ (hbL i).2,
      fun i k => lf_proj_orth I ε uR (Q0 * M) hPQ (bwd i) k,
      fun i => lf_proj_cong I ε uR (Q0 * M) g hεε hσε h1ε huL hQ (hbL i).2
        (hZy (bwd i) (hbL i).2 fun l => (hW l i).2)⟩
  have hH : ∀ i j, ZMod' I g (hA I (d' i) (b' j) - if i = j then ew else 0) := fun i j => by
    have h1 := lf_hA_cong I g (hbL i).2 (hb'L j) (hd'c i) (hb'c j)
    have h2 := Z_add (ha := h1) (hb := hdual i j)
    convert h2 using 1
    ring
  have hηO : ε * ew ∈ IntAf I.F I.E := mul_mem hεO hewO
  have hηη : ε * ew * (ε * ew) = ε * ew := by linear_combination ew * ew * hεε + ε * hewi
  have hηew : ε * ew * ew = ε * ew := by rw [mul_assoc, hewi]
  obtain ⟨t1, ht1, he1⟩ := id h1ε
  have hewη : ZMod' I g (ew - ε * ew) := ⟨t1 * ew, mul_mem ht1 hewO, by linear_combination ew * he1⟩
  have hηU : ∀ s ∈ IntAf I.F I.E, ∃ s' ∈ IntAf I.F I.E,
      ε * ew * ((1 + (g : I.E ⊗[I.F] Af I.F) * s) * s') = ε * ew := fun s hs => by
    obtain ⟨s', hs', he⟩ := hU s hs
    exact ⟨s', hs', by linear_combination ew * he⟩
  choose tH htH heH using hH
  obtain ⟨N, hNO, hN1, -, hNc⟩ := lf_inv_on I g hηO hηU (Matrix.of tH) (fun i j => htH i j)
  have hEH : (ε * ew) • (Matrix.of fun i j => hA I (d' i) (b' j)) =
      (ε * ew) • (1 + (g : I.E ⊗[I.F] Af I.F) • Matrix.of tH) := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply]
    have h := heH i j
    split_ifs at h ⊢
    · linear_combination (ε * ew) * h + hηew
    · linear_combination (ε * ew) * h
  have hHN : ∀ i j, ε * ew * ∑ l, hA I (d' i) (b' l) * N l j =
      ε * ew * (1 : Matrix (Fin m) (Fin m) (I.E ⊗[I.F] Af I.F)) i j := by
    have h : (ε * ew) • ((Matrix.of fun i j => hA I (d' i) (b' j)) * N) = (ε * ew) • 1 := by
      rw [← Matrix.smul_mul, hEH, Matrix.smul_mul, hN1]
    intro i j
    have := congrFun (congrFun h i) j
    simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply] using this
  refine ⟨ε * ew, fun j => ∑ l, (ε * ew * N l j) • b' l, fun i => sigA I (ε * ew) • d' i, hηO, hηη, hηew,
    hewη, hηU, fun i => ⟨?_, ?_, ?_, ?_⟩, fun k i => ⟨?_, ?_⟩, fun i j => ?_, fun i j => ⟨?_, ?_⟩⟩
  · exact I.Lf.sum_mem fun l _ => lf_memL_smul I (mul_mem hηO (hNO l i)) (hb'L l)
  · exact lf_memL_smul I (sigA_mem (ha := hηO)) (hd'L i)
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul]
    congr 1
    linear_combination N l i * hηη
  · rw [smul_smul, ← map_mul, hηη]
  · rw [lf_hA_sum_right]
    exact Finset.sum_eq_zero fun l _ => by rw [hA_smul_right_eq_mul, hb'o l k, mul_zero]
  · rw [hA_smul_right_eq_mul, hd'o i k, mul_zero]
  · rw [lf_hA_sum_right]
    have e3 : ∀ l, hA I (sigA I (ε * ew) • d' i) ((ε * ew * N l j) • b' l) =
        ε * ew * (hA I (d' i) (b' l) * N l j) := fun l => by
      rw [hA_smul_right_eq_mul, hA_smul_left_eq_sigA_mul, sigA_sigA]
      linear_combination (N l j * hA I (d' i) (b' l)) * hηη
    rw [Finset.sum_congr rfl fun l _ => e3 l, ← Finset.mul_sum, hHN i j, Matrix.one_apply]
    split_ifs <;> ring
  · have hK : ∀ l, ZMod' I g (hA I (bwd i) (b' l) - if i = l then ew else 0) := fun l => by
      have h1 := lf_hA_cong I g (hbL i).2 (hb'L l) (hz0 (bwd i)) (hb'c l)
      have h2 := Z_add (ha := h1) (hb := hdual i l)
      convert h2 using 1
      ring
    have A1 := Z_sum (I := I) (g := g) (s := Finset.univ)
      (f := fun l => ε * ew * N l j * (hA I (bwd i) (b' l) - if i = l then ew else 0))
      (h := fun l _ => zMod'_mul_of_mem_intAf I g (mul_mem hηO (hNO l j)) (hK l))
    have A3 : ZMod' I g (ε * ew * (1 : Matrix (Fin m) (Fin m) (I.E ⊗[I.F] Af I.F)) i j - if i = j then ew else 0) := by
      rw [Matrix.one_apply]
      split_ifs
      · rw [mul_one]
        obtain ⟨t, ht, he⟩ := hewη
        exact ⟨-t, neg_mem ht, by linear_combination -he⟩
      · exact ⟨0, zero_mem _, by ring⟩
    have hs : ∑ l, ε * ew * N l j * (if i = l then ew else 0) = ε * ew * N i j := by
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      linear_combination (ε * N i j) * hewi
    have h4 := Z_add (ha := Z_add (ha := A1) (hb := hNc i j)) (hb := A3)
    convert h4 using 1
    try dsimp only
    rw [lf_hA_sum_right]
    simp only [hA_smul_right_eq_mul]
    rw [Finset.sum_congr rfl fun l _ => mul_sub (ε * ew * N l j) (hA I (bwd i) (b' l))
      (if i = l then ew else 0), Finset.sum_sub_distrib, hs]
    ring
  · have hK : ZMod' I g (hA I (d' i) (bw j) - if i = j then ew else 0) := by
      have h1 := lf_hA_cong I g (hbL i).2 (hbL j).1 (hd'c i) (hz0 (bw j))
      have h2 := Z_add (ha := h1) (hb := hdual i j)
      convert h2 using 1
      ring
    have B2 : ZMod' I g (ε * ew * (if i = j then ew else 0) - if i = j then ew else 0) := by
      split_ifs
      · obtain ⟨t, ht, he⟩ := hewη
        exact ⟨-t, neg_mem ht, by linear_combination -he + hηew⟩
      · exact ⟨0, zero_mem _, by ring⟩
    have h4 := Z_add (ha := zMod'_mul_of_mem_intAf I g hηO hK) (hb := B2)
    convert h4 using 1
    rw [hA_smul_left_eq_sigA_mul, sigA_sigA]
    ring
end Formalism.L2.SG.Pf.NormSteps.LeviFramePf
