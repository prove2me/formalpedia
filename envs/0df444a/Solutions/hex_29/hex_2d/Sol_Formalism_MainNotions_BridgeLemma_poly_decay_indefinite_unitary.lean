-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.poly_decay_indefinite_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:58:19.977161+00:00
-- url     : https://prove2.me/submissions/a0ba2c11-6a78-45dc-9cd8-f05d45f6fda1

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_af.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_TraceConjMulEqHilbertSchmidt
import Theorems.hex_32.hex_f4.Thm_Formalism_MainNotions_BridgeLemma_poly_decay_of_decay_statement
import Theorems.hex_72.hex_29.Thm_Formalism_MainNotions_BridgeLemma_hs_unitary_conj
import Theorems.hex_ef.hex_20.Thm_Formalism_MainNotions_BridgeLemma_star_projection_is_orth_proj
import Theorems.hex_e3.hex_d7.Thm_Formalism_MainNotions_BridgeLemma_lowest_unit_cayley_indep
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexOrder
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : Formalism.BasicNotions.D7) (ha2 : adm2 D) (h1 : DiscreteSeriesDecayBound D) (k r : ℕ)
    (ε : Fin (2 * r + k + 1) → Bool) (lam : Fin (2 * r + k + 1) → ℝ) (hlam : Formalism.QuantumDeterminants.IsHCParam lam)
    (σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)) (hσ : IsDSHpk k r ε lam σ)
    (h : ℝ) (hgap : Formalism.QuantumDeterminants.GapAtLeast ε lam h)
    (hth : 120 * ((2 * r + k + 1 : ℕ) : ℝ) * ((min (pOf ε) (qOf ε) : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ h)
    (hq : 1 ≤ min (pOf ε) (qOf ε)) (w : H) (hw : IsLowUnitH k r ε lam σ w)
    (x : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (hx : x ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r)) :
    ‖⟪w, σ x w⟫_ℂ‖ ≤
      Real.sqrt ((2 * r + k + 1 : ℕ) : ℝ) ^ (h / (8 * Real.sqrt (2 * ((min (pOf ε) (qOf ε) : ℕ) : ℝ)))) *
        Real.exp (h / (8 * Real.sqrt (2 * ((min (pOf ε) (qOf ε) : ℕ) : ℝ))) /
          Real.sqrt (2 * ((min (pOf ε) (qOf ε) : ℕ) : ℝ))) *
        Real.sqrt (Formalism.REAL.hs x) ^ (-(h / (8 * Real.sqrt (2 * ((min (pOf ε) (qOf ε) : ℕ) : ℝ))))) := by
  obtain ⟨P, hPC, hDS⟩ := hσ
  obtain ⟨P', hP'C, hLU'⟩ := hw
  have hPu := hPC.2
  have hPJ : P.conjTranspose * Formalism.REAL.Jm ε * P = Formalism.QuantumDeterminants.Hpk k r := hPC.1.2
  have hP1 : P.conjTranspose * P = 1 := Matrix.mem_unitaryGroup_iff'.mp hPu
  have hP2 : P * P.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp hPu
  have hPi : P⁻¹ = P.conjTranspose := Matrix.inv_eq_left_inv hP1
  haveI : CompleteSpace H := hDS.1
  have hLU := lowest_unit_cayley_indep k r ε lam σ P P' hPC hP'C hDS.2.2.1 w hLU'
  unfold adm2 at ha2
  haveI : FiniteDimensional ℂ (lowKSub ε lam (fun g => σ (P⁻¹ * g * P))) :=
    (ha2 (2 * r + k + 1) ε lam hlam H (fun g => σ (P⁻¹ * g * P)) hDS).1.1
  obtain ⟨E, hE⟩ : ∃ E : H →L[ℂ] H, IsOrthProjOnto E (lowKSub ε lam (fun g => σ (P⁻¹ * g * P))) :=
    ⟨_, star_projection_is_orth_proj _⟩
  have hmem : P * x * P.conjTranspose ∈ UJset ε := by
    show Formalism.REAL.inUJ ε (P * x * P.conjTranspose)
    unfold Formalism.REAL.inUJ
    have hx' : x.conjTranspose * Formalism.QuantumDeterminants.Hpk k r * x = Formalism.QuantumDeterminants.Hpk k r := hx
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc P * (x.conjTranspose * P.conjTranspose) * Formalism.REAL.Jm ε * (P * x * P.conjTranspose)
        = P * (x.conjTranspose * (P.conjTranspose * Formalism.REAL.Jm ε * P) * x) * P.conjTranspose := by
          simp only [Matrix.mul_assoc]
      _ = P * (P.conjTranspose * Formalism.REAL.Jm ε * P) * P.conjTranspose := by rw [hPJ, hx']
      _ = Formalism.REAL.Jm ε := by
          simp only [← Matrix.mul_assoc, hP2, Matrix.one_mul]
          simp only [Matrix.mul_assoc, hP2, Matrix.mul_one]
  have e1 : P⁻¹ * (P * x * P.conjTranspose) * P = x := by
    rw [hPi]
    simp only [← Matrix.mul_assoc, hP1, Matrix.one_mul]
    simp only [Matrix.mul_assoc, hP1, Matrix.mul_one]
  have e2 : Formalism.REAL.hs (P * x * P.conjTranspose) = Formalism.REAL.hs x := hs_unitary_conj P x hPu
  have hb := poly_decay_of_decay_statement D h1 (2 * r + k + 1) ε lam hlam H (fun g => σ (P⁻¹ * g * P)) hDS
    E hE h hgap hth hq w hLU (P * x * P.conjTranspose) hmem
  rw [e1, e2] at hb
  exact hb
end Formalism.MainNotions.BridgeLemma
