-- Prove2me | Definitions.hex_38.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormSqLeadMinorTurnP
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormSqLeadMinorTurnP
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:38:40.174426+00:00
-- url     : https://prove2.me/theorems/380e1ac8-bb5c-4a26-88d9-ee2355970315
-- title:
--   Norm Sq Lead Minor Turn P
-- statement:
--   Definitions and structural lemmas for Norm Sq Lead Minor Turn P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormSqLeadMinorTurnP.lean

import Mathlib
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open Formalism.QuantumDeterminants Formalism.MainNotions.S.ThB MeasureTheory Matrix
noncomputable section
namespace GlobalTheory.FrameTurn
section Conj
variable {m : ℕ}
def cj (d : Fin m → ℂ) (g : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  diagonal (star d) * g * diagonal d
theorem cj_apply (d : Fin m → ℂ) (g : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    cj d g i j = star (d i) * g i j * d j := by
  simp [cj, Matrix.mul_diagonal, Matrix.diagonal_mul]
def Uni (d : Fin m → ℂ) : Prop := ∀ i, star (d i) * d i = 1
theorem Uni.st {d : Fin m → ℂ} (h : Uni d) : Uni (star d) := fun i => by
  have := h i
  simp only [Pi.star_apply, star_star]
  rw [mul_comm]; exact this
theorem Uni.l {d : Fin m → ℂ} (h : Uni d) : diagonal (star d) * diagonal d = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; exact h i
theorem Uni.r {d : Fin m → ℂ} (h : Uni d) : diagonal d * diagonal (star d) = 1 := by
  have := h.st.l
  rwa [star_star] at this
theorem Uni.inv {d : Fin m → ℂ} (h : Uni d) : (diagonal d)⁻¹ = diagonal (star d) :=
  Matrix.inv_eq_left_inv h.l
theorem Uni.inv' {d : Fin m → ℂ} (h : Uni d) : (diagonal (star d))⁻¹ = diagonal d :=
  Matrix.inv_eq_left_inv h.r
theorem cj_mul {d : Fin m → ℂ} (h : Uni d) (a b : Matrix (Fin m) (Fin m) ℂ) : cj d (a * b) = cj d a * cj d b := by
  unfold cj
  calc diagonal (star d) * (a * b) * diagonal d
      = diagonal (star d) * a * (diagonal d * diagonal (star d)) * b * diagonal d := by
        rw [h.r]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]
theorem cj_inv {d : Fin m → ℂ} (h : Uni d) (a : Matrix (Fin m) (Fin m) ℂ) : cj d a⁻¹ = (cj d a)⁻¹ := by
  unfold cj
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, h.inv, h.inv', Matrix.mul_assoc]
theorem cj_star_cj {d : Fin m → ℂ} (h : Uni d) (a : Matrix (Fin m) (Fin m) ℂ) : cj (star d) (cj d a) = a := by
  unfold cj
  rw [star_star]
  calc diagonal d * (diagonal (star d) * a * diagonal d) * diagonal (star d)
      = (diagonal d * diagonal (star d)) * a * (diagonal d * diagonal (star d)) := by simp only [Matrix.mul_assoc]
    _ = a := by rw [h.r]; simp
theorem cj_cj_star {d : Fin m → ℂ} (h : Uni d) (a : Matrix (Fin m) (Fin m) ℂ) : cj d (cj (star d) a) = a := by
  have := cj_star_cj h.st a
  rwa [star_star] at this
theorem cj_conjTranspose (d : Fin m → ℂ) (a : Matrix (Fin m) (Fin m) ℂ) : (cj d a)ᴴ = cj d aᴴ := by
  ext i j
  simp only [conjTranspose_apply, cj_apply, star_mul', star_star]
  ring
theorem cj_mulVec (d : Fin m → ℂ) (a : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → ℂ) :
    cj d a *ᵥ v = diagonal (star d) *ᵥ (a *ᵥ (diagonal d *ᵥ v)) := by
  simp only [cj, Matrix.mulVec_mulVec, Matrix.mul_assoc]
theorem measurable_cj (d : Fin m → ℂ) :
    Measurable (fun x : Fin m → Fin m → ℂ => (fun i j => cj d (Matrix.of x) i j : Fin m → Fin m → ℂ)) := by
  simp only [cj_apply, Matrix.of_apply]
  fun_prop
def cjE {d : Fin m → ℂ} (h : Uni d) : (Fin m → Fin m → ℂ) ≃ᵐ (Fin m → Fin m → ℂ) where
  toFun x := fun i j => cj d (Matrix.of x) i j
  invFun x := fun i j => cj (star d) (Matrix.of x) i j
  left_inv x := cj_star_cj h (Matrix.of x)
  right_inv x := cj_cj_star h (Matrix.of x)
  measurable_toFun := measurable_cj d
  measurable_invFun := measurable_cj (star d)
def cjR (d : Fin m → ℂ) :
    EuclideanSpace ℝ (Fin m × Fin m × Bool) →ₗ[ℝ] EuclideanSpace ℝ (Fin m × Fin m × Bool) where
  toFun x := (WithLp.equiv 2 _).symm (realifyFun (cj d (unrealify x)))
  map_add' x y := by
    ext ⟨i, j, b⟩
    cases b <;> simp [realifyFun, cj_apply, unrealify] <;> ring
  map_smul' c x := by
    ext ⟨i, j, b⟩
    cases b <;> simp [realifyFun, cj_apply, unrealify] <;> ring
end Conj
section Tor
variable {k r : ℕ}
structure Tor (k r : ℕ) (d : Fin (2 * r + k + 1) → ℂ) : Prop where
  uni : Uni d
  sym : ∀ i j : Fin (2 * r + k + 1), i.val + j.val = 2 * r + k → i.val < r → d i = d j
  mid : ∀ i : Fin (2 * r + k + 1), r ≤ i.val → i.val ≤ r + k → d i = 1
variable {d : Fin (2 * r + k + 1) → ℂ}
theorem Tor.st (h : Tor k r d) : Tor k r (star d) :=
  ⟨h.uni.st, fun i j a b => by simp only [Pi.star_apply, h.sym i j a b],
    fun i a b => by simp only [Pi.star_apply, h.mid i a b, star_one]⟩
theorem cj_Hpk (h : Tor k r d) : cj d (Hpk k r) = Hpk k r := by
  ext i j
  rw [cj_apply]
  unfold Hpk
  split_ifs with h1 h2 h3 h4
  · rw [← h.sym i j h1.2 h1.1, mul_one, h.uni i]
  · rw [h.sym j i (by omega) h2.1, mul_one, h.uni i]
  · rw [← h3.2.2, h.mid i h3.1 h3.2.1]; simp
  · rw [← h3.2.2, h.mid i h3.1 h3.2.1]; simp
  · simp
theorem cj_mem_UH (h : Tor k r d) {g : Mx k r} (hg : g ∈ UH (Hpk k r)) : cj d g ∈ UH (Hpk k r) := by
  have hg' : gᴴ * Hpk k r * g = Hpk k r := hg
  show (cj d g)ᴴ * Hpk k r * cj d g = Hpk k r
  rw [cj_conjTranspose]
  conv_lhs => rw [← cj_Hpk h]
  rw [← cj_mul h.uni, ← cj_mul h.uni, hg', cj_Hpk h]
theorem diag_wb (h : Tor k r d) {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) : diagonal d *ᵥ z = z := by
  funext i
  rw [mulVec_diagonal]
  by_cases hi : i.val < r ∨ r + k < i.val
  · rw [hz i hi, mul_zero]
  · rw [h.mid i (by omega) (by omega), one_mul]
theorem diag_bvec {m : ℕ} (d : Fin m → ℂ) (i : Fin m) : diagonal d *ᵥ bvec i = d i • bvec i := by
  funext j
  rw [mulVec_diagonal]
  by_cases e : j = i
  · subst e; simp
  · simp [bvec, e]
theorem cj_fix {m : ℕ} {d : Fin m → ℂ} (h : Uni d) {g : Matrix (Fin m) (Fin m) ℂ} {i : Fin m}
    (hg : g *ᵥ bvec i = bvec i) : cj d g *ᵥ bvec i = bvec i := by
  rw [cj_mulVec, diag_bvec, mulVec_smul, hg, mulVec_smul, diag_bvec, smul_smul, Pi.star_apply, mul_comm, h i, one_smul]
theorem cj_mem_UW (h : Tor k r d) {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) {g : Mx k r}
    (hg : g ∈ UWset k r z) : cj d g ∈ UWset k r z := by
  refine ⟨cj_mem_UH h hg.1, fun a => ⟨cj_fix h.uni (hg.2.1 a).1, cj_fix h.uni (hg.2.1 a).2⟩, ?_⟩
  rw [cj_mulVec, diag_wb h hz, hg.2.2, diag_wb h.st hz]
theorem cj_frame (h : Tor k r d) {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) {g : Mx k r}
    (hg : IsFrameW k r z g) : IsFrameW k r z (cj d g) := by
  refine ⟨cj_mem_UH h hg.1, fun a => ⟨cj_fix h.uni (hg.2.1 a).1, cj_fix h.uni (hg.2.1 a).2⟩, ?_⟩
  rw [cj_mulVec, mulVec_smul, diag_bvec, h.mid (wI k r (Fin.last k)) (by simp [wI]) (by simp [wI]), one_smul, hg.2.2,
    diag_wb h.st hz]
theorem cj_blockW (h : Tor k r d) (x : Matrix (Fin k) (Fin k) ℂ) : cj d (blockW k r x) = blockW k r x := by
  ext i j
  rw [cj_apply]
  unfold blockW
  split_ifs with h1 h2 h3
  · rw [h.mid i h1.1 (by omega), h.mid j h2.1 (by omega)]; simp
  · simp
  · rw [← h3, mul_one, h.uni i]
  · simp
theorem isHCTypeW_cj (h : Tor k r d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) {u : Fin k → ℝ} {π : Mx k r → (H →L[ℂ] H)}
    (hπ : IsHCTypeW k r z u π) : IsHCTypeW k r z u (fun g => π (cj (star d) g)) := by
  obtain ⟨g, hg, hU⟩ := hπ
  refine ⟨cj d g, cj_frame h hz hg, ?_⟩
  have e : ∀ x, cj (star d) (cj d g * blockW k r x * (cj d g)⁻¹) = g * blockW k r x * g⁻¹ := fun x => by
    conv_lhs => rw [← cj_blockW h x]
    rw [← cj_inv h.uni, ← cj_mul h.uni, ← cj_mul h.uni, cj_star_cj h.uni]
  simp only [e]
  exact hU
theorem isDSHpk_cj (h : Tor k r d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ} {σ : Mx k r → (H →L[ℂ] H)}
    (hσ : IsDSHpk k r ε lam σ) : IsDSHpk k r ε lam (fun g => σ (cj (star d) g)) := by
  obtain ⟨P, ⟨⟨hP1, hP2⟩, hP3⟩, hD⟩ := hσ
  refine ⟨P * diagonal d, ⟨⟨hP1.mul (IsUnit.of_mul_eq_one _ h.uni.r), ?_⟩, ?_⟩, ?_⟩
  · have := cj_Hpk h
    rw [← this, ← hP2, conjTranspose_mul, diagonal_conjTranspose, cj]
    simp only [Matrix.mul_assoc]
  · refine mul_mem hP3 ?_
    rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose, h.uni.l]
  · have e : ∀ g, cj (star d) ((P * diagonal d)⁻¹ * g * (P * diagonal d)) = P⁻¹ * g * P := fun g => by
      conv_rhs => rw [← cj_star_cj h.uni (P⁻¹ * g * P)]
      congr 1
      rw [Matrix.mul_inv_rev, h.uni.inv, cj]
      simp only [Matrix.mul_assoc]
    simp only [e]
    exact hD
theorem measurable_lmulM (s : Mx k r) : Measurable (lmulM (k := k) (r := r) s) := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  show Measurable fun x : Mt k r => (s * Matrix.of x) i j
  simp only [Matrix.mul_apply, Matrix.of_apply]
  fun_prop
theorem isHaarOn_cj (h : Uni d) {S : Set (Mx k r)} (hS : ∀ g ∈ S, cj d g ∈ S) (hS' : ∀ g ∈ S, cj (star d) g ∈ S)
    {μ : Measure (Mt k r)} (hμ : IsHaarOn S μ ∧ μ Set.univ = 1) :
    IsHaarOn S (μ.map (cjE h)) ∧ (μ.map (cjE h)) Set.univ = 1 := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hμ
  have hu : (μ.map (cjE h)) Set.univ = 1 := by rw [MeasurableEquiv.map_apply, Set.preimage_univ, h5]
  refine ⟨⟨(cjE h).sigmaFinite_map, fun e => by simp [e] at hu, ?_, fun s hs => ?_⟩, hu⟩
  · rw [MeasurableEquiv.map_apply]
    exact measure_mono_null (fun x hx hx' => hx (hS _ hx')) h3
  · have e : lmulM s ∘ cjE h = cjE h ∘ lmulM (cj (star d) s) := by
      funext x
      show s * cj d (Matrix.of x) = cj d (cj (star d) s * Matrix.of x)
      rw [cj_mul h, cj_cj_star h]
    rw [Measure.map_map (measurable_lmulM s) (cjE h).measurable, e,
      ← Measure.map_map (cjE h).measurable (measurable_lmulM _), h4 _ (hS' s hs)]
end Tor
section Turn
variable {k r : ℕ}
def dT (k r : ℕ) (i : Fin (2 * r + k + 1)) : ℂ := (-Complex.I) ^ ((r - i.val) + (i.val - (r + k)))
theorem uni_pow (n : ℕ) : star ((-Complex.I) ^ n) * (-Complex.I) ^ n = 1 := by
  rw [star_pow, ← mul_pow]
  simp
theorem tor_dT (k r : ℕ) : Tor k r (dT k r) := by
  refine ⟨fun i => uni_pow _, fun i j h1 h2 => ?_, fun i h1 h2 => ?_⟩
  · unfold dT; congr 1; omega
  · unfold dT
    have : (r - i.val) + (i.val - (r + k)) = 0 := by omega
    rw [this, pow_zero]
def turnB (w : ℂ) (bs : List (ℂ × ℕ)) : List (ℂ × ℕ) :=
  bs.foldr (fun b (F : ℂ → List (ℂ × ℕ)) w =>
    (w * (-Complex.I) ^ (b.2 - 1) * b.1, b.2) :: F (w * (-Complex.I) ^ (2 * b.2))) (fun _ => []) w
theorem turnB_nil (w : ℂ) : turnB w [] = [] := rfl
theorem turnB_cons (w t : ℂ) (s : ℕ) (bs : List (ℂ × ℕ)) :
    turnB w ((t, s) :: bs) = (w * (-Complex.I) ^ (s - 1) * t, s) :: turnB (w * (-Complex.I) ^ (2 * s)) bs := rfl
theorem turnB_snd (bs : List (ℂ × ℕ)) : ∀ w, (turnB w bs).map Prod.snd = bs.map Prod.snd := by
  induction bs with
  | nil => intro w; rfl
  | cons b bs ih => intro w; obtain ⟨t, s⟩ := b; simp [turnB_cons, ih]
theorem turnB_ok (bs : List (ℂ × ℕ)) : ∀ w, w ≠ 0 → (∀ b ∈ bs, b.1 ≠ 0 ∧ 1 ≤ b.2) →
    ∀ b ∈ turnB w bs, b.1 ≠ 0 ∧ 1 ≤ b.2 := by
  induction bs with
  | nil => intro w _ _ b hb; simp [turnB_nil] at hb
  | cons b bs ih =>
    intro w hw h b' hb'
    obtain ⟨t, s⟩ := b
    have hI : (-Complex.I) ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
    have h0 := h (t, s) (by simp)
    rw [turnB_cons, List.mem_cons] at hb'
    rcases hb' with rfl | hb'
    · exact ⟨mul_ne_zero (mul_ne_zero hw (pow_ne_zero _ hI)) h0.1, h0.2⟩
    · exact ih _ (mul_ne_zero hw (pow_ne_zero _ hI)) (fun b hb => h b (List.mem_cons_of_mem _ hb)) _ hb'
def turnP (p : Point ℂ (r + 1)) : Point ℂ (r + 1) :=
  ⟨turnB (Complex.I ^ (2 * r)) p.1, turnB_ok _ _ (pow_ne_zero _ Complex.I_ne_zero) p.2.1, by rw [turnB_snd]; exact p.2.2⟩
def turnL (L : LocBessel k r) : LocBessel k r :=
  { L with
    σ := fun g => L.σ (cj (star (dT k r)) g)
    hσ := isDSHpk_cj (tor_dT k r) L.hσ
    π := fun g => L.π (cj (star (dT k r)) g)
    hπ := isHCTypeW_cj (tor_dT k r) L.hz.1 L.hπ
    π' := fun g => L.π' (cj (star (dT k r)) g)
    hπ' := isHCTypeW_cj (tor_dT k r) L.hz'.1 L.hπ'
    c := -Complex.I * L.c
    μW := L.μW.map (cjE (tor_dT k r).uni)
    μW' := L.μW'.map (cjE (tor_dT k r).uni)
    hμW := isHaarOn_cj _ (fun _ => cj_mem_UW (tor_dT k r) L.hz.1) (fun _ => cj_mem_UW (tor_dT k r).st L.hz.1) L.hμW
    hμW' := isHaarOn_cj _ (fun _ => cj_mem_UW (tor_dT k r) L.hz'.1) (fun _ => cj_mem_UW (tor_dT k r).st L.hz'.1) L.hμW' }
def turnF (L : LocBessel k r) (f : Mx k r → (L.Wq →L[ℂ] L.Wp)) : Mx k r → ((turnL L).Wq →L[ℂ] (turnL L).Wp) :=
  fun g => f (cj (star (dT k r)) g)
def cj4 (k r : ℕ) : PairSp k r ≃ᵐ PairSp k r :=
  ((cjE (tor_dT k r).uni).prodCongr (cjE (tor_dT k r).uni)).prodCongr
    ((cjE (tor_dT k r).uni).prodCongr (cjE (tor_dT k r).uni))
end Turn
section Orb
variable {k r : ℕ}
end Orb
end GlobalTheory.FrameTurn


