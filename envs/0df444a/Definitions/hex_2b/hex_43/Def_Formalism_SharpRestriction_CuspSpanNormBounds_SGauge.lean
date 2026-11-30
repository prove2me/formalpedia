-- Prove2me | Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T03:39:32.1539+00:00
-- url     : https://prove2.me/theorems/2b43c3db-0697-534e-af28-3ac8c1f4ab41
-- title:
--   SGauge
-- statement:
--   Definitions and structural lemmas for SGauge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SGauge.lean

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_e9.hex_94.Thm_Formalism_REAL_exp_indefinite_unitary_holds
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open MeasureTheory Filter Topology
noncomputable section
namespace Formalism.MainNotions.S.Gauge
variable {n : ℕ}
abbrev gLie (ε : Fin n → Bool) : Submodule ℝ (EuclideanSpace ℝ (Fin n × Fin n × Bool)) :=
  lieE {g : Matrix (Fin n) (Fin n) ℂ | Formalism.REAL.inUJ ε g}
def expSet (ε : Fin n → Bool) (A : Set (gLie ε)) : Set (Formalism.REAL.UJ ε) :=
  {g | ∃ x ∈ A, uMat g = NormedSpace.exp (unrealify (x : EuclideanSpace ℝ (Fin n × Fin n × Bool)))}
def ratioAt (ε : Fin n → Bool) (ρ : ℝ) : ℝ :=
  (Formalism.REAL.muG ε (expSet ε (Metric.ball 0 ρ))).toReal / (volume (Metric.ball (0 : gLie ε) ρ)).toReal
def gaugeU (ε : Fin n → Bool) : ℝ := limUnder (𝓝[>] (0 : ℝ)) (ratioAt ε)
def GaugeDens (ε : Fin n → Bool) : Prop := Tendsto (ratioAt ε) (𝓝[>] (0 : ℝ)) (𝓝 (gaugeU ε)) ∧ 0 < gaugeU ε
def muGauge (ε : Fin n → Bool) : Measure (Formalism.REAL.UJ ε) := ENNReal.ofReal (gaugeU ε)⁻¹ • Formalism.REAL.muG ε
end Formalism.MainNotions.S.Gauge
namespace Formalism.MainNotions.S.AutInst
variable (I : AutInst)
def gaugeU : ℝ := ∏ v : NumberField.InfinitePlace I.F, Gauge.gaugeU (I.ε v)
def volKg (μf : Measure I.Gf) (g : ℕ) : ℝ := (μf (I.Kg g)).toReal * I.gaugeU
end Formalism.MainNotions.S.AutInst
open MeasureTheory Filter Topology
open scoped ENNReal Kronecker Matrix
noncomputable section
namespace Formalism.MainNotions.S.Gauge
variable {n : ℕ}
theorem unrealify_realify (X : Matrix (Fin n) (Fin n) ℂ) :
    unrealify ((WithLp.equiv 2 _).symm (realifyFun X)) = X := by
  ext i j
  apply Complex.ext <;> simp [unrealify, realifyFun]
theorem unrealify_add (x y : EuclideanSpace ℝ (Fin n × Fin n × Bool)) :
    unrealify (x + y) = unrealify x + unrealify y := by
  ext i j
  apply Complex.ext <;> simp [unrealify]
theorem unrealify_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin n × Fin n × Bool)) :
    unrealify (c • x) = (c : ℂ) • unrealify x := by
  ext i j
  apply Complex.ext <;> simp [unrealify]
theorem unrealify_zero : unrealify (0 : EuclideanSpace ℝ (Fin n × Fin n × Bool)) = 0 := by
  ext i j
  apply Complex.ext <;> simp [unrealify]
def unrealL (n : ℕ) : EuclideanSpace ℝ (Fin n × Fin n × Bool) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun := unrealify
  map_add' := unrealify_add
  map_smul' := by
    intro c x
    rw [unrealify_smul]
    exact Complex.coe_smul c _
section ExpD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open scoped Matrix.Norms.Operator in
theorem exp_entry (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp ((t : ℂ) • X)) i j) (X i j) 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  have := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  simp only [Complex.coe_smul]
  exact this
theorem exp_deriv (X : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • X)) X 0 := by
  have : HasDerivAt (fun t : ℝ => (fun i j => (NormedSpace.exp ((t : ℂ) • X)) i j : Fin n → Fin n → ℂ)) (fun i j => X i j) 0 := by
    rw [hasDerivAt_pi]
    intro i
    rw [hasDerivAt_pi]
    intro j
    exact exp_entry X i j
  exact this
def mulL (a : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ a)
def mulR (a : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap (LinearMap.mulRight ℝ a)
theorem inG_of_lieOf {ε : Fin n → Bool} {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ lieOf {g : Matrix (Fin n) (Fin n) ℂ | Formalism.REAL.inUJ ε g}) : Formalism.REAL.inG ε X := by
  have hJ : Formalism.REAL.Jm ε * Formalism.REAL.Jm ε = 1 := Formalism.REAL.Jm_mul_self ε
  have hf : HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • Xᴴ)) Xᴴ 0 := exp_deriv _
  have hg : HasDerivAt (fun t : ℝ => Formalism.REAL.Jm ε * NormedSpace.exp ((t : ℂ) • (-X)) * Formalism.REAL.Jm ε)
      (Formalism.REAL.Jm ε * (-X) * Formalism.REAL.Jm ε) 0 :=
    (mulR (Formalism.REAL.Jm ε)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((mulL (Formalism.REAL.Jm ε)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (exp_deriv (-X)))
  have hfg : (fun t : ℝ => NormedSpace.exp ((t : ℂ) • Xᴴ)) =
      fun t : ℝ => Formalism.REAL.Jm ε * NormedSpace.exp ((t : ℂ) • (-X)) * Formalism.REAL.Jm ε := by
    funext t
    have hU : (NormedSpace.exp ((t : ℂ) • X))ᴴ * Formalism.REAL.Jm ε * NormedSpace.exp ((t : ℂ) • X) = Formalism.REAL.Jm ε := hX t
    have hst : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hst] at hU
    have e2 : NormedSpace.exp ((t : ℂ) • X) * NormedSpace.exp ((t : ℂ) • (-X)) = 1 := by
      rw [smul_neg, ← Matrix.exp_add_of_commute _ _ ((Commute.refl ((t : ℂ) • X)).neg_right)]
      simp
    calc NormedSpace.exp ((t : ℂ) • Xᴴ)
        = NormedSpace.exp ((t : ℂ) • Xᴴ) * Formalism.REAL.Jm ε *
            (NormedSpace.exp ((t : ℂ) • X) * NormedSpace.exp ((t : ℂ) • (-X))) * Formalism.REAL.Jm ε := by
          rw [e2, Matrix.mul_one, Matrix.mul_assoc, hJ, Matrix.mul_one]
      _ = (NormedSpace.exp ((t : ℂ) • Xᴴ) * Formalism.REAL.Jm ε * NormedSpace.exp ((t : ℂ) • X)) *
            NormedSpace.exp ((t : ℂ) • (-X)) * Formalism.REAL.Jm ε := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU]
  rw [hfg] at hf
  have e := hf.unique hg
  show Xᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * X = 0
  rw [e, Matrix.mul_assoc, hJ]
  simp
end ExpD
theorem inG_add {ε : Fin n → Bool} {X Y : Matrix (Fin n) (Fin n) ℂ} (hX : Formalism.REAL.inG ε X) (hY : Formalism.REAL.inG ε Y) :
    Formalism.REAL.inG ε (X + Y) := by
  unfold Formalism.REAL.inG at *
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
  calc Xᴴ * Formalism.REAL.Jm ε + Yᴴ * Formalism.REAL.Jm ε + (Formalism.REAL.Jm ε * X + Formalism.REAL.Jm ε * Y)
      = (Xᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * X) + (Yᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * Y) := by abel
    _ = 0 := by rw [hX, hY, add_zero]
theorem inG_smul {ε : Fin n → Bool} {X : Matrix (Fin n) (Fin n) ℂ} (hX : Formalism.REAL.inG ε X) (c : ℝ) :
    Formalism.REAL.inG ε ((c : ℂ) • X) := by
  unfold Formalism.REAL.inG at *
  have hst : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
  rw [Matrix.conjTranspose_smul, hst, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX, smul_zero]
theorem inG_of_gLie (ε : Fin n → Bool) (x : gLie ε) :
    Formalism.REAL.inG ε (unrealify (x : EuclideanSpace ℝ (Fin n × Fin n × Bool))) := by
  obtain ⟨x, hx⟩ := x
  show Formalism.REAL.inG ε (unrealify x)
  unfold gLie lieE at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨X, hX, rfl⟩ := h
    simp only
    rw [unrealify_realify]
    exact inG_of_lieOf hX
  | zero => rw [unrealify_zero]; simp [Formalism.REAL.inG]
  | add x y _ _ hx hy => rw [unrealify_add]; exact inG_add hx hy
  | smul c x _ hx => rw [unrealify_smul]; exact inG_smul hx c
theorem exists_uMat (ε : Fin n → Bool) (x : gLie ε) :
    ∃ g : Formalism.REAL.UJ ε, uMat g = NormedSpace.exp (unrealify (x : EuclideanSpace ℝ (Fin n × Fin n × Bool))) := by
  have h := Formalism.REAL.exp_indefinite_unitary_holds n ε _ (inG_of_gLie ε x) 1
  simp only [Complex.ofReal_one, one_smul] at h
  have hr := (Formalism.REAL.isClosedEmbeddingMatrix n ε).2
  have : NormedSpace.exp (unrealify (x : EuclideanSpace ℝ (Fin n × Fin n × Bool))) ∈
      Set.range (fun g : Formalism.REAL.UJ ε => ((g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [hr]; exact h
  obtain ⟨g, hg⟩ := this
  exact ⟨g, hg⟩
def expG (ε : Fin n → Bool) (x : gLie ε) : Formalism.REAL.UJ ε := (exists_uMat ε x).choose
abbrev MP (n : ℕ) := Fin n → Fin n → ℂ
def realV (X : Matrix (Fin n) (Fin n) ℂ) : EuclideanSpace ℝ (Fin n × Fin n × Bool) := (WithLp.equiv 2 _).symm (realifyFun X)
def realL (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin n × Bool) where
  toFun := realV
  map_add' := by
    intro X Y; ext p; obtain ⟨i, j, b⟩ := p; cases b <;> simp [realV, realifyFun]
  map_smul' := by
    intro c X; ext p; obtain ⟨i, j, b⟩ := p; cases b <;> simp [realV, realifyFun]
abbrev dimL (ε : Fin n → Bool) : ℕ := Module.finrank ℝ (gLie ε)
def dPart {N : ℕ} (Θ : EuclideanSpace ℝ (Fin N) → MP n) (t : EuclideanSpace ℝ (Fin N)) (i : Fin N) : MP n :=
  fderiv ℝ Θ t (EuclideanSpace.single i 1)
def chartJac {N : ℕ} (Θ : EuclideanSpace ℝ (Fin N) → MP n) (t : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.sqrt (Matrix.det (Matrix.of fun i j : Fin N =>
    @inner ℝ _ _ (realV ((Matrix.of (Θ t))⁻¹ * Matrix.of (dPart Θ t i))) (realV ((Matrix.of (Θ t))⁻¹ * Matrix.of (dPart Θ t j)))))
open Classical in

def toUJ (ε : Fin n → Bool) (M : Matrix (Fin n) (Fin n) ℂ) : Formalism.REAL.UJ ε :=
  if h : ∃ g : Formalism.REAL.UJ ε, uMat g = M then h.choose else 1
def GaugeCV (ε : Fin n → Bool) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (U : Set (EuclideanSpace ℝ (Fin (dimL ε)))) (Θ : EuclideanSpace ℝ (Fin (dimL ε)) → MP n),
    IsOpen U → ContDiffOn ℝ 1 Θ U → Set.InjOn Θ U → (∀ t ∈ U, Formalism.REAL.inUJ ε (Matrix.of (Θ t))) →
    ∀ φ : Formalism.REAL.UJ ε → ℝ≥0∞, Measurable φ →
      ∫⁻ g in {g : Formalism.REAL.UJ ε | (uMat g : MP n) ∈ Θ '' U}, φ g ∂(Formalism.REAL.muG ε) =
        ENNReal.ofReal c * ∫⁻ t in U, φ (toUJ ε (Matrix.of (Θ t))) * ENNReal.ofReal (chartJac Θ t)
abbrev obG (ε : Fin n → Bool) := stdOrthonormalBasis ℝ (gLie ε)
def linT (ε : Fin n → Bool) : EuclideanSpace ℝ (Fin (dimL ε)) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap ((unrealL n).comp ((gLie ε).subtype.comp
    ((obG ε).repr.symm.toLinearEquiv.toLinearMap)))
def thetaExp (ε : Fin n → Bool) (t : EuclideanSpace ℝ (Fin (dimL ε))) : MP n := Matrix.of.symm (NormedSpace.exp (linT ε t))
section ExpChart
open scoped Matrix.Norms.Operator
end ExpChart
def CdGauge (D : Formalism.BasicNotions.D7) (n : ℕ) (ε : Fin n → Bool) : Prop :=
  (D.s.cdScale n ε : ℝ) * gaugeU ε * (muGauge (fun _ : Fin n => true) Set.univ).toReal = 1
def VolUn (n : ℕ) : Prop :=
  (muGauge (fun _ : Fin n => true) Set.univ).toReal = ∏ i ∈ Finset.Icc 1 n, (2 * Real.pi) ^ i / ((i - 1).factorial : ℝ)
end Formalism.MainNotions.S.Gauge


