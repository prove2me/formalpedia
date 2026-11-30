-- Prove2me | Definitions.hex_e7.hex_75.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA
-- name    : Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T03:45:04.519985+00:00
-- url     : https://prove2.me/theorems/e775bca2-20b1-4b07-b217-32bde41980f5
-- title:
--   THProv A
-- statement:
--   Definitions and structural lemmas for THProv A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/THProvA.lean

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_06.hex_af.Def_Lemmata_ProductIdentities_ProdInvZpowMulOfProdZpowEqOne
import Theorems.hex_88.hex_03.Thm_Bl_FirstBlockLemmaE_goal1
import Theorems.hex_bb.hex_5d.Thm_Bl_ProductIdentities_goal1
import Theorems.hex_56.hex_23.Thm_Bl_general_b_fact_right_ter_form_goal1
import Theorems.hex_1f.hex_bd.Thm_Formalism_BasicNotions_TH_lineEquiv_isLeft
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Matrix MeasureTheory Formalism.BasicNotions.TH
noncomputable section
namespace Formalism.MainNotions.DIV.Inh
section DetExp
open NormedSpace
variable {n : Type} [Fintype n] [DecidableEq n]
open scoped Matrix.Norms.Operator in
theorem hasDerivAt_exp_entry (X : Matrix n n ℂ) (i j : n) :
    HasDerivAt (fun t : ℝ => (exp (t • X)) i j) (X i j) 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  simp only [zero_smul, exp_zero, one_mul] at h
  let L : Matrix n n ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  exact L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
theorem hasDerivAt_det_of_one (A : ℝ → Matrix n n ℂ) (A' : Matrix n n ℂ) (h0 : A 0 = 1)
    (h : ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) 0) :
    HasDerivAt (fun t => (A t).det) A'.trace 0 := by
  first | exact Bl.ProductIdentities.goal1 .. | (apply Bl.ProductIdentities.goal1 <;> assumption) | (intros; apply Bl.ProductIdentities.goal1 <;> assumption)
theorem det_exp (X : Matrix n n ℂ) : (exp X).det = Complex.exp X.trace := by
  set φ : ℝ → ℂ := fun t => (exp (t • X)).det with hφ
  have hmul : ∀ s t, φ (s + t) = φ s * φ t := by
    intro s t
    simp only [hφ, add_smul]
    rw [Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left s).smul_right t), det_mul]
  have h0 : HasDerivAt φ X.trace 0 :=
    hasDerivAt_det_of_one _ _ (by simp) (hasDerivAt_exp_entry X)
  have hd : ∀ t, HasDerivAt φ (φ t * X.trace) t := by
    intro t
    have h1 : HasDerivAt (fun s => φ (s - t)) X.trace t := by
      have h00 := h0
      rw [← sub_self t] at h00
      exact h00.comp_sub_const t t
    have h2 := h1.const_mul (φ t)
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    show φ s = φ t * φ (s - t)
    rw [← hmul]; congr 1; ring
  let ψ : ℝ → ℂ := fun t => φ t * Complex.exp (-((t : ℂ) * X.trace))
  have hψ : ∀ t, HasDerivAt ψ 0 t := by
    intro t
    have e0 : HasDerivAt (fun t : ℝ => -((t : ℂ) * X.trace)) (-(1 * X.trace)) t := by
      have h := ((hasDerivAt_id t).ofReal_comp.mul_const X.trace).fun_neg
      simpa using h
    have e1 := e0.cexp
    have h3 := (hd t).fun_mul e1
    have h4 : φ t * X.trace * Complex.exp (-((t : ℂ) * X.trace)) +
        φ t * (Complex.exp (-((t : ℂ) * X.trace)) * -(1 * X.trace)) = 0 := by ring
    rw [h4] at h3
    exact h3
  have hc := is_const_of_deriv_eq_zero (fun t => (hψ t).differentiableAt) (fun t => (hψ t).deriv) 1 0
  simp only [ψ, hφ, one_smul, zero_smul, exp_zero, det_one, Complex.ofReal_one, one_mul,
    Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one] at hc
  rw [Complex.exp_neg] at hc
  exact (eq_of_mul_inv_eq_one hc)
end DetExp
variable (p q : ℕ)
theorem Jm_sq : Jm p q * Jm p q = 1 := by
  simp [Jm, Formalism.UG.Jpq, Matrix.fromBlocks_multiply]
theorem mem_Upq_iff (g : GL (Ix p q) ℂ) :
    g ∈ Formalism.UG.Upq p q ↔ (g : Mat p q)ᴴ * Jm p q * (g : Mat p q) = Jm p q := Iff.rfl
def covSub : Subgroup (GL (Ix p q) ℂ × ℂˣ) where
  carrier := {x | x.1 ∈ Formalism.UG.Upq p q ∧ ((x.2 : ℂˣ) : ℂ) ^ 2 = ((x.1 : GL (Ix p q) ℂ) : Mat p q).det}
  one_mem' := ⟨one_mem _, by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨mul_mem ha hb, by simp [mul_pow, ha', hb']⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨inv_mem ha, ?_⟩
    have h1 : ((a.1⁻¹ : GL (Ix p q) ℂ) : Mat p q).det * ((a.1 : GL (Ix p q) ℂ) : Mat p q).det = 1 := by
      rw [← det_mul, ← Units.val_mul]; simp
    show ((a.2⁻¹ : ℂˣ) : ℂ) ^ 2 = ((a.1⁻¹ : GL (Ix p q) ℂ) : Mat p q).det
    rw [Units.val_inv_eq_inv_val, inv_pow, ha']
    exact (eq_inv_of_mul_eq_one_left h1).symm
instance : LocallyCompactSpace (Mat p q) :=
  inferInstanceAs (LocallyCompactSpace (Ix p q → Ix p q → ℂ))
theorem covSub_closed : IsClosed (covSub p q : Set (GL (Ix p q) ℂ × ℂˣ)) := by
  have hv : Continuous fun x : GL (Ix p q) ℂ × ℂˣ => ((x.1 : GL (Ix p q) ℂ) : Mat p q) :=
    Units.continuous_val.comp continuous_fst
  have h1 : IsClosed {x : GL (Ix p q) ℂ × ℂˣ |
      ((x.1 : GL (Ix p q) ℂ) : Mat p q)ᴴ * Jm p q * ((x.1 : GL (Ix p q) ℂ) : Mat p q) = Jm p q} :=
    isClosed_eq ((hv.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hv) continuous_const
  have h2 : IsClosed {x : GL (Ix p q) ℂ × ℂˣ |
      ((x.2 : ℂˣ) : ℂ) ^ 2 = ((x.1 : GL (Ix p q) ℂ) : Mat p q).det} :=
    isClosed_eq ((Units.continuous_val.comp continuous_snd).pow 2) hv.matrix_det
  exact h1.inter h2
instance : LocallyCompactSpace (covSub p q) :=
  (covSub_closed p q).isClosedEmbedding_subtypeVal.locallyCompactSpace
variable {p q}
theorem exp_mul_exp_neg (X : Mat p q) : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl X))]; simp
theorem exp_neg_mul_exp (X : Mat p q) : NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl X))]; simp
def expU (X : Mat p q) : GL (Ix p q) ℂ :=
  ⟨NormedSpace.exp X, NormedSpace.exp (-X), exp_mul_exp_neg X, exp_neg_mul_exp X⟩
def expC (z : ℂ) : ℂˣ :=
  ⟨Complex.exp z, Complex.exp (-z), by rw [← Complex.exp_add]; simp, by rw [← Complex.exp_add]; simp⟩
theorem expU_mem {X : Mat p q} (h : X ∈ upq p q) : expU X ∈ Formalism.UG.Upq p q := by
  rw [mem_Upq_iff]
  show (NormedSpace.exp X)ᴴ * Jm p q * NormedSpace.exp X = Jm p q
  have hX : Xᴴ * Jm p q + Jm p q * X = 0 := h
  have hJ := Jm_sq p q
  have hinv : (Jm p q)⁻¹ = Jm p q := Matrix.inv_eq_right_inv hJ
  have hu : IsUnit (Jm p q) := ⟨⟨Jm p q, Jm p q, hJ, hJ⟩, rfl⟩
  have h1 : Xᴴ = Jm p q * (-X) * (Jm p q)⁻¹ := by
    rw [hinv]
    have : Xᴴ * Jm p q = -(Jm p q * X) := eq_neg_of_add_eq_zero_left hX
    calc Xᴴ = Xᴴ * (Jm p q * Jm p q) := by rw [hJ, Matrix.mul_one]
      _ = (Xᴴ * Jm p q) * Jm p q := by rw [Matrix.mul_assoc]
      _ = Jm p q * (-X) * Jm p q := by rw [this, Matrix.mul_neg]
  rw [← Matrix.exp_conjTranspose, h1, Matrix.exp_conj _ _ hu, hinv]
  calc Jm p q * NormedSpace.exp (-X) * Jm p q * Jm p q * NormedSpace.exp X
      = Jm p q * (NormedSpace.exp (-X) * (Jm p q * Jm p q) * NormedSpace.exp X) := by
        simp only [Matrix.mul_assoc]
    _ = Jm p q := by rw [hJ, Matrix.mul_one, exp_neg_mul_exp, Matrix.mul_one]
theorem exp_pair_mem {X : Mat p q} (h : X ∈ upq p q) :
    (expU X, expC (X.trace / 2)) ∈ covSub p q := by
  refine ⟨expU_mem h, ?_⟩
  show Complex.exp (X.trace / 2) ^ 2 = (NormedSpace.exp X).det
  rw [det_exp, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring
theorem smul_mem_upq {X : Mat p q} (h : X ∈ upq p q) (s : ℝ) : s • X ∈ upq p q := by
  have hX : Xᴴ * Jm p q + Jm p q * X = 0 := h
  show (s • X)ᴴ * Jm p q + Jm p q * (s • X) = 0
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX, smul_zero]
theorem zero_mem_upq : (0 : Mat p q) ∈ upq p q := by
  show (0 : Mat p q)ᴴ * Jm p q + Jm p q * 0 = 0
  simp
open Classical in

def exptStd (X : Mat p q) : covSub p q :=
  if h : X ∈ upq p q then ⟨(expU X, expC (X.trace / 2)), exp_pair_mem h⟩ else 1
theorem exptStd_of_mem {X : Mat p q} (h : X ∈ upq p q) :
    exptStd X = ⟨(expU X, expC (X.trace / 2)), exp_pair_mem h⟩ := dif_pos h
open scoped Matrix.Norms.Operator in
theorem continuous_matExp : Continuous (NormedSpace.exp : Mat p q → Mat p q) :=
  NormedSpace.exp_continuous
theorem exptStd_cont : ContinuousOn (exptStd (p := p) (q := q)) (upq p q) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous fun X : upq p q =>
      (⟨(expU (X : Mat p q), expC ((X : Mat p q).trace / 2)), exp_pair_mem X.2⟩ : covSub p q) := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · refine Units.continuous_iff.2 ⟨?_, ?_⟩
      · exact continuous_matExp.comp continuous_subtype_val
      · exact continuous_matExp.comp continuous_subtype_val.neg
    · have ht : Continuous fun X : upq p q => (X : Mat p q).trace / 2 :=
        (continuous_subtype_val.matrix_trace).div_const 2
      refine Units.continuous_iff.2 ⟨?_, ?_⟩
      · exact Complex.continuous_exp.comp ht
      · exact Complex.continuous_exp.comp ht.neg
  refine hc.congr fun X => ?_
  exact (exptStd_of_mem X.2).symm
variable (p q)
def stdGrp : GrpData p q :=
  letI : MeasurableSpace (covSub p q) := borel _
  haveI : BorelSpace (covSub p q) := ⟨rfl⟩
  { G := covSub p q
    haar := Measure.haar
    cov := (MonoidHom.fst _ _).comp (covSub p q).subtype
    sq := (MonoidHom.snd _ _).comp (covSub p q).subtype
    cov_mem := fun x => x.2.1
    sq_sq := fun x => x.2.2
    bij := fun g hg w hw => ⟨⟨(g, w), hg, hw⟩, ⟨rfl, rfl⟩, fun y hy => Subtype.ext (Prod.ext hy.1 hy.2)⟩
    emb := Topology.IsEmbedding.subtypeVal
    expt := exptStd
    expt_cov := fun X hX => by rw [exptStd_of_mem hX]; rfl
    expt_cont := exptStd_cont
    expt_zero := by
      rw [exptStd_of_mem zero_mem_upq]
      refine Subtype.ext (Prod.ext (Units.ext ?_) (Units.ext ?_))
      · show NormedSpace.exp (0 : Mat p q) = 1
        exact NormedSpace.exp_zero
      · show Complex.exp ((0 : Mat p q).trace / 2) = 1
        simp
    expt_add := fun X hX s t => by
      rw [exptStd_of_mem (smul_mem_upq hX _), exptStd_of_mem (smul_mem_upq hX s),
        exptStd_of_mem (smul_mem_upq hX t)]
      refine Subtype.ext (Prod.ext (Units.ext ?_) (Units.ext ?_))
      · show NormedSpace.exp ((s + t) • X) = NormedSpace.exp (s • X) * NormedSpace.exp (t • X)
        rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left s).smul_right t)]
      · show Complex.exp (((s + t) • X).trace / 2) =
          Complex.exp ((s • X).trace / 2) * Complex.exp ((t • X).trace / 2)
        rw [← Complex.exp_add, add_smul, Matrix.trace_add, add_div] }
section Emb
open scoped Kronecker
theorem Jm_apply {p q : ℕ} (a b : Ix p q) :
    Jm p q a b = if a = b then (if a.isLeft then 1 else -1) else 0 := by
  rcases a with a | a <;> rcases b with b | b <;>
    simp [Jm, Formalism.UG.Jpq, Matrix.one_apply]
  split_ifs <;> simp
variable (p q r s : ℕ)
def krMat (A : Mat p q) (B : Mat r s) : Mat (p * r + q * s) (p * s + q * r) :=
  Matrix.reindex (lineEquiv p q r s) (lineEquiv p q r s) (Matrix.kroneckerMap (· * ·) A B)
theorem krMat_mul (A A' : Mat p q) (B B' : Mat r s) :
    krMat p q r s (A * A') (B * B') = krMat p q r s A B * krMat p q r s A' B' := by
  simp only [krMat, Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv]
  congr 1
  exact Matrix.mul_kronecker_mul A A' B B'
theorem krMat_one : krMat p q r s 1 1 = 1 := by
  simp only [krMat, Matrix.reindex_apply]
  have : Matrix.kroneckerMap (· * ·) (1 : Mat p q) (1 : Mat r s) = 1 := Matrix.one_kronecker_one
  rw [this, Matrix.submatrix_one_equiv]
theorem krMat_conjTranspose (A : Mat p q) (B : Mat r s) :
    (krMat p q r s A B)ᴴ = krMat p q r s Aᴴ Bᴴ := by
  simp only [krMat, Matrix.reindex_apply, Matrix.conjTranspose_submatrix]
  congr 1
  exact Matrix.conjTranspose_kronecker A B
theorem krMat_Jm : krMat p q r s (Jm p q) (Jm r s) = Jm (p * r + q * s) (p * s + q * r) := by
  ext i j
  obtain ⟨l, rfl⟩ := (lineEquiv p q r s).surjective i
  obtain ⟨l', rfl⟩ := (lineEquiv p q r s).surjective j
  rw [Jm_apply, lineEquiv_isLeft]
  simp only [krMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply, Jm_apply, EmbeddingLike.apply_eq_iff_eq]
  rcases l with ⟨a, c⟩
  rcases l' with ⟨a', c'⟩
  by_cases h1 : a = a' <;> by_cases h2 : c = c' <;> simp [h1, h2, Prod.ext_iff]
  subst h1; subst h2
  rcases a with a | a <;> rcases c with c | c <;> simp [linePos]
theorem krMat_det (A : Mat p q) (B : Mat r s) :
    (krMat p q r s A B).det = A.det ^ (r + s) * B.det ^ (p + q) := by
  simp only [krMat]
  rw [Matrix.det_reindex_self]
  have := Matrix.det_kronecker A B
  simpa using this
def krGL : GL (Ix p q) ℂ × GL (Ix r s) ℂ →* GL (Ix (p * r + q * s) (p * s + q * r)) ℂ where
  toFun x := ⟨krMat p q r s x.1 x.2, krMat p q r s (x.1⁻¹ : GL (Ix p q) ℂ) (x.2⁻¹ : GL (Ix r s) ℂ),
    by rw [← krMat_mul, Units.mul_inv, Units.mul_inv, krMat_one],
    by rw [← krMat_mul, Units.inv_mul, Units.inv_mul, krMat_one]⟩
  map_one' := Units.ext (krMat_one p q r s)
  map_mul' x y := Units.ext (krMat_mul p q r s _ _ _ _)
theorem kr_mem (x : covSub p q) (y : covSub r s) :
    (krGL p q r s (x.1.1, y.1.1), x.1.2 ^ (r + s) * y.1.2 ^ (p + q)) ∈
      covSub (p * r + q * s) (p * s + q * r) := by
  refine ⟨?_, ?_⟩
  · rw [mem_Upq_iff]
    show (krMat p q r s x.1.1 y.1.1)ᴴ * Jm _ _ * krMat p q r s x.1.1 y.1.1 = Jm _ _
    rw [krMat_conjTranspose, ← krMat_Jm, ← krMat_mul, ← krMat_mul,
      (mem_Upq_iff p q _).1 x.2.1, (mem_Upq_iff r s _).1 y.2.1]
  · show (((x.1.2 ^ (r + s) * y.1.2 ^ (p + q) : ℂˣ)) : ℂ) ^ 2 = (krMat p q r s x.1.1 y.1.1).det
    rw [krMat_det, ← x.2.2, ← y.2.2]
    push_cast
    ring
def embStd : covSub p q × covSub r s →* covSub (p * r + q * s) (p * s + q * r) where
  toFun x := ⟨(krGL p q r s (x.1.1.1, x.2.1.1), x.1.1.2 ^ (r + s) * x.2.1.2 ^ (p + q)), kr_mem p q r s x.1 x.2⟩
  map_one' := Subtype.ext (Prod.ext (map_one (krGL p q r s)) (by simp))
  map_mul' x y := Subtype.ext (Prod.ext (map_mul (krGL p q r s) (x.1.1.1, x.2.1.1) (y.1.1.1, y.2.1.1))
    (by
      show (x.1.1.2 * y.1.1.2) ^ (r + s) * (x.2.1.2 * y.2.1.2) ^ (p + q) = _
      rw [mul_pow, mul_pow]; exact mul_mul_mul_comm _ _ _ _))
structure FockCore where
  H : Type
  [nacg : NormedAddCommGroup H]
  [ips : InnerProductSpace ℂ H]
  [cs : CompleteSpace H]
  Om : (stdGrp (p * r + q * s) (p * s + q * r)).G →* (H →L[ℂ] H)
  isom : ∀ g x, ‖Om g x‖ = ‖x‖
  cont : ∀ x, Continuous fun g => Om g x
  ι : Pol p q r s →ₗ[ℂ] H
  ι_inj : Function.Injective ι
  dense : Dense (Set.range ι)
  fockIP : ∀ α β, inner ℂ (ι (MvPolynomial.monomial α 1)) (ι (MvPolynomial.monomial β 1)) =
    if α = β then α.prod (fun _ k => (k.factorial : ℂ)) else 0
  der : ∀ Z ∈ upq (p * r + q * s) (p * s + q * r), ∀ P,
    HasDerivAt (fun t : ℝ => Om ((stdGrp (p * r + q * s) (p * s + q * r)).expt (t • Z)) (ι P))
      (ι (omAct p q r s
        (Matrix.reindex (lineEquiv p q r s).symm (lineEquiv p q r s).symm Z) P)) 0
attribute [instance] FockCore.nacg FockCore.ips FockCore.cs
variable {p q r s}
def FockCore.toFockData (C : FockCore p q r s) :
    FockData (stdGrp (p * r + q * s) (p * s + q * r)) (stdGrp p q) (stdGrp r s) where
  H := C.H
  Om := C.Om
  isom := C.isom
  cont := C.cont
  ι := C.ι
  ι_inj := C.ι_inj
  dense := C.dense
  fockIP := C.fockIP
  der := C.der
  emb := embStd p q r s
  emb_cov := fun _ _ => rfl
  emb_sq := fun _ _ => rfl
end Emb
section Checks
open MvPolynomial
variable {p q r s : ℕ}
abbrev Xm (l : Ln p q r s) : Module.End ℂ (Pol p q r s) := LinearMap.mulLeft ℂ (X l)
abbrev Dm (l : Ln p q r s) : Module.End ℂ (Pol p q r s) := (pderiv l).toLinearMap
end Checks
section Skew
open MvPolynomial
variable {p q r s : ℕ}
def fac (α : Ln p q r s →₀ ℕ) : ℂ := α.prod (fun _ k => (k.factorial : ℂ))
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ι : Pol p q r s →ₗ[ℂ] H)
def FockIP : Prop := ∀ α β, inner ℂ (ι (monomial α 1)) (ι (monomial β 1)) = if α = β then fac α else 0
def IsAdj (T T' : Module.End ℂ (Pol p q r s)) : Prop :=
  ∀ P Q, inner ℂ (ι (T P)) (ι Q) = inner ℂ (ι P) (ι (T' Q))
variable {ι}
theorem IsAdj.symm {T T' : Module.End ℂ (Pol p q r s)} (h : IsAdj ι T T') : IsAdj ι T' T := fun P Q => by
  rw [← inner_conj_symm, ← h Q P, inner_conj_symm]
def eps (l : Ln p q r s) : ℂ := if linePos l then 1 else -1
end Skew
section Compact
variable {p q : ℕ}
def boxM (p q : ℕ) : Set (Mat p q) := Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) 1
end Compact
section Triv
variable {p q : ℕ}
def gkTriv (p q : ℕ) : GKMod p q where
  V := ℂ
  act := 0
  lie := by intro X Y; simp
  kfin := fun v => ⟨⊤, inferInstance, trivial, fun _ _ _ _ => trivial⟩
  wts := fun v => by
    refine Submodule.mem_iSup_of_mem (0 : Ix p q → ℚ) ?_
    simp [wtSub]
def dsTriv (T : GrpData p q) [CompactSpace T.G] : DSRep T where
  U := { H := ℂ, π := 1, isom := fun _ _ => rfl, cont := fun _ => continuous_const }
  nontriv := inferInstanceAs (Nontrivial ℂ)
  irred := fun S _ _ => eq_bot_or_eq_top S
  fdeg := (T.haar Set.univ).toReal⁻¹
  fdeg_pos := inv_pos.2 (ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top _ _))
  schur := fun (x y : ℂ) => by
    refine ⟨(integrable_const (‖inner ℂ y x‖ ^ 2) : Integrable (fun _ : T.G => ‖inner ℂ y x‖ ^ 2) T.haar), ?_⟩
    show ∫ _ : T.G, ‖inner ℂ y x‖ ^ 2 ∂T.haar = _
    rw [integral_const]
    simp [Measure.real, mul_pow]
    ring
  HK := gkTriv p q
  ι := LinearMap.id
  ι_inj := Function.injective_id
  ι_range := fun x => ⟨fun _ => inferInstanceAs (FiniteDimensional ℂ (Submodule.span ℂ _ : Submodule ℂ ℂ)),
    fun _ => ⟨x, rfl⟩⟩
  der := fun X _ v => by
    exact (hasDerivAt_const (0 : ℝ) (show ℂ from v) : HasDerivAt (fun _ : ℝ => (show ℂ from v)) (0 : ℂ) 0)
end Triv
def gkZero (p q : ℕ) : GKMod p q where
  V := PUnit
  act := 0
  lie := by intro X Y; simp
  kfin := fun v => ⟨⊤, inferInstance, trivial, fun _ _ _ _ => trivial⟩
  wts := fun v => by rw [Subsingleton.elim v 0]; exact zero_mem _
def FockExists : Prop := ∀ p q r s : ℕ, Nonempty (FockCore p q r s)
def DSExists : Prop := ∀ p q : ℕ, 1 ≤ p → 1 ≤ q → Nonempty (DSRep (stdGrp p q))
end Formalism.MainNotions.DIV.Inh
end


