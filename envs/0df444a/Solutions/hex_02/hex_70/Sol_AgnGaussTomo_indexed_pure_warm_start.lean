-- Prove2me | solution 1 for AgnGaussTomo.indexed_pure_warm_start
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-09T02:09:19.156076+00:00
-- url     : https://prove2.me/submissions/913dc1e4-253a-45a6-a354-d85946299c2c

import Mathlib
import Definitions.hex_14.hex_bc.Def_AgnGaussTomo_grouped
import Definitions.hex_a1.hex_37.Def_AgnGaussTomo_opNorm
import Theorems.hex_e5.hex_de.Thm_BosonicResources_gaussian_overlap
import Definitions.hex_93.hex_6a.Def_AgnGaussTomo_Succeeds
import Theorems.hex_3a.hex_e6.Thm_AgnGaussTomo_robust_iterative_seed_calibration
import Theorems.hex_a7.hex_7d.Thm_AgnGaussTomo_countable_gaussian_oracle
import Theorems.hex_13.hex_05.Thm_AgnGaussTomo_calibrated_pure_reconstruction
import Theorems.hex_ac.hex_9d.Thm_AgnGaussTomo_fockPOVM_tv_le_traceDist
import Theorems.hex_e3.hex_3a.Thm_BosonicResources_gaussian_measurement_law
import Theorems.hex_40.hex_70.Thm_BosonicLearn_traceDist_triangle
import Definitions.hex_37.hex_38.Def_OptGaussTomo_boseGauss
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_fa.hex_94.Def_AgnGaussTomo_IsGaussianPOVM
import Definitions.hex_8e.hex_cb.Def_AgnGaussTomo_LL

open Matrix BosonicLearn
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance)

namespace AgnGaussTomo.GroupedCalibration
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Write a positive covariance and its inverse in the same orthonormal eigenbasis. -/
private theorem inverse_coordinates (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    ∃ (e : Matrix ι ι ℝ ≃⋆ₐ[ℝ] Matrix ι ι ℝ) (a : ι → ℝ),
      (∀ i, 0 < a i) ∧ e A = diagonal a ∧ e A⁻¹ = diagonal (fun i => (a i)⁻¹) ∧
      (∀ X, opNorm (e X) = opNorm X) ∧ (∀ X, (e X).PosSemidef ↔ X.PosSemidef) := by
  let u := hA.isHermitian.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) (star u)
  let a := hA.isHermitian.eigenvalues
  have ha (i) : 0 < a i := hA.eigenvalues_pos i
  have hdiag : e A = diagonal a := by
    simpa [e,u,a] using hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨e, a, ha, hdiag, ?_, ?_, ?_⟩
  · have hL : e A * e A⁻¹ = 1 := by
      rw [← map_mul, A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp hA.isUnit), map_one]
    have hR : e A * diagonal (fun i => (a i)⁻¹) = 1 := by
      rw [hdiag, diagonal_mul_diagonal]; simp [(ha _).ne']
    exact Matrix.right_inv_eq_right_inv hL hR
  · intro X
    change ‖e X‖ = ‖X‖
    simp only [e, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  · intro X
    rw [← Matrix.nonneg_iff_posSemidef, ← Matrix.nonneg_iff_posSemidef]
    exact ⟨fun h => by simpa using map_nonneg e.symm h, fun h => map_nonneg e h⟩

/-- A positive covariance dominates the identity after scaling by the inverse norm. -/
private theorem identity_le_invNorm_smul (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    1 ≤ opNorm A⁻¹ • A := by
  obtain ⟨e,a,ha,hA',hi,hn,hp⟩ := inverse_coordinates A hA
  apply le_iff.mpr
  apply (hp _).mp
  rw [map_sub, map_smul, map_one, hA']
  have hnorm : opNorm A⁻¹ = ‖fun i => (a i)⁻¹‖ := by
    rw [← hn A⁻¹, hi]; exact l2_opNorm_diagonal _
  rw [← diagonal_one (n := ι), ← diagonal_smul, diagonal_sub]
  apply PosSemidef.diagonal
  intro i
  have h := norm_le_pi_norm (fun j => (a j)⁻¹) i
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ha _)), ← hnorm] at h
  simpa [Pi.smul_apply, smul_eq_mul] using
    (sub_nonneg.mpr ((inv_le_iff_one_le_mul₀ (ha i)).mp h))

private def groupEquiv (n : ℕ) : (Fin n ⊕ Fin n) ≃ InterleavedQuadrature (Fin n) where
  toFun := groupIdx
  invFun i := if i.2 = 0 then Sum.inl i.1 else Sum.inr i.1
  left_inv i := by cases i <;> rfl
  right_inv i := by rcases i with ⟨j,k⟩; fin_cases k <;> rfl

theorem grouped_gaussian {n : ℕ} (π : State (Occupation (Fin n)))
    (m : InterleavedQuadrature (Fin n) → ℝ) (V : OscillatorCovariance (Fin n))
    (hp : GaussianAt π.coefficients m V) :
    IsGaussianState π (m ∘ groupIdx) ((1 / 2 : ℝ) • grouped V) := by
  let e := groupEquiv n
  change GaussianAt π.coefficients (fun i => m (e (e.symm i)))
    (fun i j => 2 * ((1/2 : ℝ) * V (e (e.symm i)) (e (e.symm j))))
  simpa only [Equiv.apply_symm_apply, ← mul_assoc, one_div, mul_inv_cancel₀ (two_ne_zero' ℝ),
    one_mul] using hp

/-- In grouped coordinates, the inverse-norm promise makes the vacuum seed an
admissible initial seed for the adaptive calibration procedure. -/
theorem vacuum_seed_bound {n : ℕ} (π : State (Occupation (Fin n)))
    (m : InterleavedQuadrature (Fin n) → ℝ) (V : OscillatorCovariance (Fin n))
    (hg : GaussianAt π.coefficients m V) (κ : ℝ) (hκ : opNorm V⁻¹ ≤ κ) :
    (κ • ((1/2 : ℝ) • grouped V) - (1/2 : ℝ) • 1).PosSemidef := by
  let e := groupEquiv n
  have hS := (BosonicResources.gaussian_overlap π π _ _ _ _
    (grouped_gaussian π m V hg) (grouped_gaussian π m V hg)).1
  have hX : (grouped V).PosDef := by
    simpa only [smul_smul, show (2 : ℝ) * (1/2) = 1 by norm_num, one_smul]
      using hS.smul (show 0 < (2 : ℝ) by norm_num)
  have hV : V.PosDef := by
    change (V.submatrix e e).PosDef at hX
    simpa using hX.submatrix e.symm.injective
  have hs : 1 ≤ κ • V := (identity_le_invNorm_smul V hV).trans
    (smul_le_smul_of_nonneg_right hκ hV.posSemidef.nonneg)
  have ht := (Matrix.le_iff.mp hs).submatrix e
  change (κ • V.submatrix e e - (1 : OscillatorCovariance (Fin n)).submatrix e e).PosSemidef at ht
  rw [Matrix.submatrix_one_equiv] at ht
  change (κ • ((1/2 : ℝ) • V.submatrix e e) - (1/2 : ℝ) • 1).PosSemidef
  convert ht.smul (show 0 ≤ (1/2 : ℝ) by norm_num) using 1
  module

end
end AgnGaussTomo.GroupedCalibration

/-! The conditional product law for a frozen final readout follows the published
adaptive calibration certificate. The final readout may depend on all calibration outcomes. -/

section
open MeasureTheory ProbabilityTheory BosonicLearn
open scoped ENNReal

namespace AgnGaussTomo.RobustReadout

abbrev Hist (O : Type) (N : ℕ) := Fin N → O

def takeHist {O : Type} {L t : ℕ} (h : L ≤ t) (x : Hist O t) : Hist O L :=
  fun i => x (Fin.castLE h i)

def lastHist {O : Type} (L M : ℕ) (x : Hist O (L+M)) : Hist O M :=
  fun i => x (Fin.natAdd L i)

lemma measurable_take {O : Type} [MeasurableSpace O] {L t : ℕ} (h : L ≤ t) :
    Measurable (takeHist (O := O) h) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

lemma measurable_last {O : Type} [MeasurableSpace O] (L M : ℕ) :
    Measurable (lastHist (O := O) L M) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

def snocHist {O : Type} {t : ℕ} (p : Hist O t × O) : Hist O (t+1) :=
  Fin.snoc (α := fun _ => O) p.1 p.2

lemma measurable_snoc {O : Type} [MeasurableSpace O] (t : ℕ) : Measurable (snocHist (O := O) (t := t)) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [snocHist] using (measurable_snd : Measurable (Prod.snd : Hist O t × O → O))
  · simp only [snocHist,Fin.snoc_castSucc]
    exact ((measurable_pi_apply (X := fun _ : Fin t => O) j).comp measurable_fst)

private lemma take_snoc {O : Type} (L k : ℕ) (b : Hist O (L+k)) (o : O) :
    takeHist (Nat.le_add_right L (k+1)) (snocHist (b,o)) = takeHist (Nat.le_add_right L k) b := by
  funext i
  change Fin.snoc (α := fun _ => O) b o (Fin.castSucc (Fin.castLE (Nat.le_add_right L k) i)) = _
  exact Fin.snoc_castSucc (α := fun _ => O) o _ _

private lemma last_snoc {O : Type} (L k : ℕ) (b : Hist O (L+k)) (o : O) :
    lastHist L (k+1) (snocHist (b,o)) = snocHist (lastHist L k b, o) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change Fin.snoc (α := fun _ => O) b o (Fin.last (L+k)) = Fin.snoc (α := fun _ => O) _ _ (Fin.last k)
    simp
  · change Fin.snoc (α := fun _ => O) b o (Fin.castSucc (Fin.natAdd L j)) = Fin.snoc (α := fun _ => O) _ _ (Fin.castSucc j)
    simp only [Fin.snoc_castSucc]
    rfl

lemma seq_probability {O : Type} [MeasurableSpace O] {N : ℕ}
    (κ : (t : Fin N) → Kernel (Hist O t) O) (hκ : ∀ t, IsMarkovKernel (κ t))
    (t : ℕ) (ht : t ≤ N) : IsProbabilityMeasure (sequentialLaw κ t ht) := by
  induction t with
  | zero => dsimp [sequentialLaw]; infer_instance
  | succ t ih =>
    have := ih (Nat.le_of_succ_le ht)
    have := hκ ⟨t,ht⟩
    exact Measure.isProbabilityMeasure_map (measurable_snoc t).aemeasurable

private lemma snoc_pi {O : Type} [MeasurableSpace O] (P : Measure O) [IsProbabilityMeasure P]
    (k : ℕ) (f : Hist O (k+1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ b, ∫⁻ o, f (snocHist (b,o)) ∂P ∂Measure.pi (fun _ : Fin k => P)) =
    ∫⁻ x, f x ∂Measure.pi (fun _ : Fin (k+1) => P) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => O) (Fin.last k)
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => P) (Fin.last k)).symm
  have hm : ((P.prod (Measure.pi (fun _ : Fin k => P))).map e.symm) = _ := h.map_eq
  rw [← hm,lintegral_map hf e.symm.measurable]
  calc
    _ = ∫⁻ p, f (snocHist (p.2,p.1)) ∂(P.prod (Measure.pi fun _ : Fin k => P)) :=
      (lintegral_prod_symm' _ ((hf.comp (measurable_snoc k)).comp measurable_swap)).symm
    _ = _ := by
      apply lintegral_congr
      intro u
      simp [e,snocHist,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]

/-- The law of a repeated final measurement is an iid statistical experiment conditional on its prefix. -/
theorem integral_repeated {O : Type} [MeasurableSpace O] {N : ℕ}
    (κ : (t : Fin N) → Kernel (Hist O t) O) (hκ : ∀ t, IsMarkovKernel (κ t))
    (L : ℕ) (hL : L ≤ N) (K : Kernel (Hist O L) O) [IsMarkovKernel K]
    (hpost : ∀ (t : Fin N) (h : L ≤ t) (x : Hist O t), κ t x = K (takeHist h x))
    (k : ℕ) (hk : L+k ≤ N) (f : Hist O L × Hist O k → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (takeHist (Nat.le_add_right L k) x,lastHist L k x) ∂sequentialLaw κ (L+k) hk) =
    ∫⁻ h, (∫⁻ y, f (h,y) ∂Measure.pi (fun _ : Fin k => K h)) ∂sequentialLaw κ L hL := by
  induction k with
  | zero =>
    apply lintegral_congr
    intro h
    rw [Measure.pi_of_empty (fun _ : Fin 0 => K h) (lastHist L 0 h), lintegral_dirac']
    · rfl
    · exact hf.comp measurable_prodMk_left
  | succ k ih =>
    let g (p : Hist O L × Hist O k) := ∫⁻ o, f (p.1,snocHist (p.2,o)) ∂K p.1
    have hinner : Measurable (fun p : (Hist O L × Hist O k) × O => f (p.1.1, snocHist (p.1.2,p.2))) :=
      hf.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snoc k).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have hg : Measurable g := hinner.lintegral_kernel_prod_right' (κ := K.comap Prod.fst measurable_fst)
    have := seq_probability κ hκ (L+k) (by omega)
    have := hκ ⟨L+k,hk⟩
    have hb : Measurable (fun x : Hist O (L+(k+1)) => f (takeHist (Nat.le_add_right L (k+1)) x,lastHist L (k+1) x)) :=
      hf.comp ((measurable_take _).prodMk (measurable_last _ _))
    change (∫⁻ x, f _ ∂((sequentialLaw κ (L+k) _ ⊗ₘ κ ⟨L+k,hk⟩).map snocHist)) = _
    refine (lintegral_map hb (measurable_snoc (L+k))).trans ?_
    refine (Measure.lintegral_compProd (hb.comp (measurable_snoc (L+k)))).trans ?_
    simp only [Function.comp_apply, hpost ⟨L+k,hk⟩ (Nat.le_add_right L k)]
    refine Eq.trans (b := ∫⁻ x, g (takeHist (Nat.le_add_right L k) x,lastHist L k x) ∂sequentialLaw κ (L+k) (by omega)) ?_ ?_
    · apply lintegral_congr
      intro x
      apply lintegral_congr
      intro o
      rw [take_snoc L k x o,last_snoc L k x o]
    rw [ih (by omega) g hg]
    apply lintegral_congr
    intro h
    exact snoc_pi (K h) k (fun y => f (h,y)) (hf.comp measurable_prodMk_left)
end AgnGaussTomo.RobustReadout
end

section
open MeasureTheory ProbabilityTheory BosonicLearn BosonicResources
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal

namespace AgnGaussTomo.RobustReadout

/-- Retain the prefix of a scheme and repeat its last measurement using that prefix. -/
noncomputable def repeatReadout {O : Type} [MeasurableSpace O] {n L : ℕ}
    (R : AdaptiveScheme n (L+1) O) (M : ℕ) : AdaptiveScheme n (L+M) O where
  povm t x := if h : (t:ℕ) < L then R.povm ⟨t,Nat.lt_succ_of_lt h⟩ x
    else R.povm (Fin.last L) (takeHist (le_of_not_gt h) x)
  round ρ t := if h : (t:ℕ) < L then R.round ρ ⟨t,Nat.lt_succ_of_lt h⟩
    else (R.round ρ (Fin.last L)).comap (takeHist (le_of_not_gt h)) (measurable_take _)
  round_markov ρ t := by
    split
    · exact R.round_markov ρ _
    · have := R.round_markov ρ (Fin.last L)
      infer_instance
  round_born ρ hρ t x := by
    split
    · exact R.round_born ρ hρ _ _
    · simp only [Kernel.comap_apply]
      exact R.round_born ρ hρ _ _

private lemma prefix_eq {O : Type} [MeasurableSpace O] {n L : ℕ}
    (R : AdaptiveScheme n (L+1) O) (M : ℕ) (ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
    (t : ℕ) (ht : t ≤ L) :
    sequentialLaw ((repeatReadout R M).round ρ) t (ht.trans (Nat.le_add_right L M)) =
    sequentialLaw (R.round ρ) t (ht.trans (Nat.le_succ L)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [sequentialLaw]
    rw [ih (Nat.le_of_succ_le ht)]
    simp only [repeatReadout, dif_pos (show t<L by omega)]

theorem repeated_integral {O : Type} [MeasurableSpace O] {n L : ℕ}
    (R : AdaptiveScheme n (L+1) O) (M : ℕ) (ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
    (f : Hist O L × Hist O M → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (takeHist (Nat.le_add_right L M) x,lastHist L M x) ∂transcriptLaw (repeatReadout R M) ρ) =
    ∫⁻ h, (∫⁻ y, f (h,y) ∂Measure.pi (fun _ : Fin M => R.round ρ (Fin.last L) h))
      ∂sequentialLaw (R.round ρ) L (Nat.le_succ L) := by
  have := R.round_markov ρ (Fin.last L)
  rw [← prefix_eq R M ρ L le_rfl]
  apply integral_repeated ((repeatReadout R M).round ρ) ((repeatReadout R M).round_markov ρ)
    L (Nat.le_add_right L M) (R.round ρ (Fin.last L)) _ M le_rfl f hf
  intro t ht x
  simp only [repeatReadout,dif_neg (not_lt.mpr ht),Kernel.comap_apply]

end AgnGaussTomo.RobustReadout
end

namespace AgnGaussTomo.RobustReadout
open MeasureTheory ProbabilityTheory BosonicLearn BosonicResources Matrix
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal
noncomputable section

/-- Collect a fresh batch from the last calibrated device. The success set of the decoder
can depend on the (countably many) devices and on the unknown input state. -/
theorem finish_batch {n L M : ℕ} {O Y : Type} [MeasurableSpace O] [MeasurableSpace Y]
    (R : AdaptiveScheme n (L+1) O) (ρ : State (Occupation (Fin n)))
    (idx : Hist O L → ℕ) (mi : Measurable idx) (read : O → Y) (mr : Measurable read)
    (law : ℕ → Measure Y) (hlaw : ∀ h,
      ((R.povm (Fin.last L) h).law ρ.coefficients).map read = law (idx h))
    (A : Set ℕ) (g : ℕ → Hist Y M → Prop) (d : ℝ) (_hd : 0 ≤ d) (hd' : d ≤ 1)
    (hp : ENNReal.ofReal (1-d) ≤ sequentialLaw (R.round ρ.coefficients) L (Nat.le_succ L) (idx ⁻¹' A))
    (hq : ∀ j ∈ A, ∃ E : Set (Hist Y M), MeasurableSet E ∧
      ENNReal.ofReal (1-d) ≤ (Measure.pi fun _ : Fin M => law j) E ∧ ∀ y ∈ E, g j y) :
    Succeeds (repeatReadout R M) ρ.coefficients
      (fun x => g (idx (takeHist (Nat.le_add_right L M) x)) (fun i => read (lastHist L M x i))) (2*d) := by
  classical
  have wit (j : ℕ) : ∃ E : Set (Hist Y M), MeasurableSet E ∧ (∀ y ∈ E, g j y) ∧
      (j ∈ A → ENNReal.ofReal (1-d) ≤ (Measure.pi fun _ : Fin M => law j) E) := by
    by_cases hj : j ∈ A
    · obtain ⟨E,me,pe,ge⟩ := hq j hj
      exact ⟨E,me,ge,fun _ => pe⟩
    · exact ⟨∅,MeasurableSet.empty,by simp,fun h => (hj h).elim⟩
  choose E me ge pe using wit
  let batch (x : Hist O M) := fun i => read (x i)
  have mb : Measurable batch := measurable_pi_lambda _ fun i => mr.comp (measurable_pi_apply i)
  let D : Set (Hist O L × Hist O M) := {p | batch p.2 ∈ E (idx p.1)}
  have md : MeasurableSet D := by
    have he : D = ⋃ j : ℕ, (idx ⁻¹' {j}) ×ˢ (batch ⁻¹' E j) := by ext p; simp [D,Set.mem_prod]
    rw [he]
    exact MeasurableSet.iUnion fun j => (mi (measurableSet_singleton j)).prod (mb (me j))
  let cut (x : Hist O (L+M)) := (takeHist (Nat.le_add_right L M) x,lastHist L M x)
  have mc : Measurable cut := (measurable_take _).prodMk (measurable_last _ _)
  refine ⟨cut ⁻¹' D,mc md,fun x hx => ge _ _ hx,?_⟩
  let f := D.indicator (fun _ => (1 : ℝ≥0∞))
  have mf : Measurable f := measurable_const.indicator md
  have ind : (cut ⁻¹' D).indicator (1 : Hist O (L+M) → ℝ≥0∞) = fun x => f (cut x) := by
    funext x
    by_cases hx : cut x ∈ D <;> simp [f,Set.indicator,hx]
  rw [← lintegral_indicator_one (mc md),ind]
  change _ ≤ ∫⁻ x, f (takeHist _ x,lastHist L M x) ∂transcriptLaw (repeatReadout R M) ρ.coefficients
  rw [repeated_integral R M ρ.coefficients f mf]
  let μ := sequentialLaw (R.round ρ.coefficients) L (Nat.le_succ L)
  have ma := mi (Set.to_countable A).measurableSet
  calc
    _ ≤ ENNReal.ofReal ((1-d)*(1-d)) := ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg d])
    _ = ENNReal.ofReal (1-d) * ENNReal.ofReal (1-d) := ENNReal.ofReal_mul (by linarith)
    _ ≤ ENNReal.ofReal (1-d) * μ (idx ⁻¹' A) := by gcongr
    _ = ∫⁻ h, (idx ⁻¹' A).indicator (fun _ => ENNReal.ofReal (1-d)) h ∂μ :=
      (lintegral_indicator_const ma _).symm
    _ ≤ _ := by
      apply lintegral_mono
      intro h
      by_cases hh : h ∈ idx ⁻¹' A
      · rw [Set.indicator_of_mem hh]
        have hei : (fun y => f (h,y)) = (batch ⁻¹' E (idx h)).indicator (fun _ => (1 : ℝ≥0∞)) := by
          funext y
          by_cases hy : batch y ∈ E (idx h) <;> simp [f,D,Set.indicator,hy]
        change _ ≤ ∫⁻ y, f (h,y) ∂Measure.pi (fun _ : Fin M => R.round ρ.coefficients (Fin.last L) h)
        rw [hei,lintegral_indicator_const (mb (me _)) _,one_mul,R.round_born _ ρ.density]
        let := (R.povm (Fin.last L) h).law_prob _ ρ.density
        rw [← Measure.map_apply mb (me _),Measure.pi_map_pi (f := fun _ : Fin M => read) (fun _ => mr.aemeasurable),hlaw]
        exact pe _ hh
      · simp [Set.indicator_of_notMem hh]

end
end AgnGaussTomo.RobustReadout

namespace AgnGaussTomo.RobustReadout
open MeasureTheory ProbabilityTheory BosonicLearn BosonicResources Matrix
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal
noncomputable section

abbrev Lab (n : ℕ) := (Fin n ⊕ Fin n → ℝ) × ℝ
abbrev Sample (n : ℕ) := EuclideanSpace ℝ (Fin n ⊕ Fin n)
abbrev Cov (n : ℕ) := Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ
abbrev Density (n : ℕ) := State (Occupation (Fin n))


end
end AgnGaussTomo.RobustReadout

namespace AgnGaussTomo.IndexedPureBatch
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open Matrix MeasureTheory ProbabilityTheory MarkovChainCLT BosonicLearn BosonicResources
open scoped ENNReal Matrix MatrixOrder InnerProductSpace
noncomputable section
private abbrev G (n : ℕ) := Fin n ⊕ Fin n
private abbrev Obs (n : ℕ) := EuclideanSpace ℝ (G n)

private lemma quadratic_reindex {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (S : Matrix ι ι ℝ) (z : ι → ℝ) :
    (z ∘ e) ⬝ᵥ ((S.submatrix e e) *ᵥ (z ∘ e)) = z ⬝ᵥ (S *ᵥ z) := by
  rw [Matrix.submatrix_mulVec_equiv]
  have he : (z ∘ e) ∘ e.symm = z := by ext i; simp
  rw [he, comp_equiv_dotProduct_comp_equiv]

private lemma gaussian_coordinate_change {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (hS : S.PosDef) :
    (multivariateGaussian μ S).map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e) =
      multivariateGaussian (WithLp.toLp 2 (μ.ofLp ∘ e.symm)) (S.submatrix e.symm e.symm) := by
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hcoord (x : EuclideanSpace ℝ ι) : (L x).ofLp = x.ofLp ∘ e.symm := rfl
  apply Measure.ext_of_charFun
  funext t
  obtain ⟨v, rfl⟩ := L.surjective t
  have hmap : charFun ((multivariateGaussian μ S).map L) (L v) = charFun (multivariateGaussian μ S) v := by
    rw [charFun_apply, charFun_apply, integral_map L.continuous.measurable.aemeasurable (by fun_prop)]
    simp only [L.inner_map_map]
  rw [hmap, charFun_multivariateGaussian hS.posSemidef,
      charFun_multivariateGaussian (hS.posSemidef.submatrix e.symm)]
  change Complex.exp (↑(inner ℝ v μ) * Complex.I - ↑(v.ofLp ⬝ᵥ S *ᵥ v.ofLp)/ 2) =
    Complex.exp (↑(inner ℝ (L v) (L μ)) * Complex.I -
       ↑((L v).ofLp ⬝ᵥ S.submatrix e.symm e.symm *ᵥ (L v).ofLp)/2)
  rw [L.inner_map_map, hcoord, quadratic_reindex]

private lemma tv_map_contraction {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X → Y) (hf : Measurable f) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist (μ.map f) (ν.map f) ≤ tvDist μ ν := by
  unfold tvDist
  apply csSup_le
  · exact ⟨_, ∅, MeasurableSet.empty, rfl⟩
  · rintro _ ⟨s,hs,rfl⟩
    rw [Measure.map_apply hf hs, Measure.map_apply hf hs]
    refine le_csSup ?_ ⟨f ⁻¹' s,hf hs,rfl⟩
    refine ⟨1, ?_⟩
    rintro _ ⟨A,_,rfl⟩
    change |μ.real A - ν.real A| ≤ 1
    rw [abs_le]
    have hμ : μ.real A ≤ 1 := measureReal_le_one
    have hν : ν.real A ≤ 1 := measureReal_le_one
    constructor <;> linarith [measureReal_nonneg (μ := μ) (s := A),measureReal_nonneg (μ := ν) (s := A)]

/-- The robust final batch for a pure Gaussian reference after calibration. The estimator
uses the precision η to determine its sample size, uniformly over contamination o. -/
theorem _root_.AgnGaussTomo.indexed_pure_batch (n : ℕ) (hn : 1≤n)
    (δ η : ℝ) (hδ : 0<δ) (hδ1 : δ<1) (hη : 0<η) (hη1 : η≤1) :
    ∃ (B : ℕ) (pick : (Fin B → EuclideanSpace ℝ (Fin n ⊕ Fin n)) → ℕ)
      (est : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ →
        ℕ → State (Occupation (Fin n))),
      (B:ℝ) ≤ 32768*((n+n:ℕ):ℝ)^2*Real.log (Real.exp 1+(n+n:ℕ)+1/δ+1/η)/η^2 ∧
      Measurable pick ∧ (∀ W x, est W x ∈ OptGaussTomo.bosePure n) ∧
      ∀ (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
        (P : FockPOVM (Occupation (Fin n)) (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
        (ρ π : State (Occupation (Fin n))) (m : Fin n ⊕ Fin n → ℝ)
        (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (o : ℝ),
        IsGaussianMeasurement P W → IsGaussianState π m S → IsPure π → ((2:ℝ) • S-W).PosSemidef →
        traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal o → 0≤o → 4*o+15*η ≤ 1/1800 →
        ∃ E : Set (Fin B → EuclideanSpace ℝ (Fin n ⊕ Fin n)), MeasurableSet E ∧
          ENNReal.ofReal (1-δ) ≤ (Measure.pi fun _ : Fin B => P.law ρ.coefficients) E ∧
          ∀ x ∈ E, traceDist ρ.coefficients (est W (pick x)).coefficients ≤ ENNReal.ofReal (1801*o+6750*η) := by
  classical
  obtain ⟨B,select,a,U,cost,ms,hU,stat⟩ := countable_gaussian_oracle (n+n) (by omega) δ η hδ hδ1 hη hη1
  obtain ⟨decode,pure,accurate⟩ := calibrated_pure_reconstruction n η hη
  let e : (Fin n ⊕ Fin n) ≃ Fin (n+n) := finSumFinEquiv
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  let f (x : Fin B → Obs n) := fun i => L (x i)
  have hf : Measurable f := measurable_pi_lambda _ fun i => L.continuous.measurable.comp (measurable_pi_apply i)
  let fitted (j : ℕ) := multivariateGaussian (a j) (U j)
  let Q (j : ℕ) : ProbabilityMeasure (Obs n) :=
    ⟨(fitted j).map L.symm, Measure.isProbabilityMeasure_map L.symm.continuous.measurable.aemeasurable⟩
  refine ⟨B,select ∘ f,fun W j => decode W (Q j),cost,ms.comp hf,fun W j => pure W _,?_⟩
  intro W P ρ π m S o hP hπ pπ hcal hcl ho small
  let law := P.law ρ.coefficients
  let _ : IsProbabilityMeasure law := P.law_prob _ ρ.density
  let _ : IsProbabilityMeasure (P.law π.coefficients) := P.law_prob _ π.density
  let _ : IsProbabilityMeasure (law.map L) := Measure.isProbabilityMeasure_map L.continuous.measurable.aemeasurable
  let sample : ProbabilityMeasure (EuclideanSpace ℝ (Fin (n+n))) := ⟨law.map L, inferInstance⟩
  obtain ⟨E,mE,mass,good⟩ := stat sample
  have hs := (gaussian_overlap _ _ _ _ _ _ hπ hπ).1
  have hgp := hP.choose_spec.1 (0 : Obs n)
  have hW := (gaussian_overlap _ _ _ _ _ _ hgp hgp).1
  have hC := hs.add hW
  have coord : (P.law π.coefficients).map L =
      multivariateGaussian (WithLp.toLp 2 (m ∘ e.symm)) ((S+W).submatrix e.symm e.symm) := by
    rw [gaussian_measurement_law P W hP π m S hπ,gaussian_coordinate_change e _ _ hC]
  have htv : tvDist (sample : Measure _) ((P.law π.coefficients).map L) ≤ o := by
    apply (tv_map_contraction L L.continuous.measurable law (P.law π.coefficients)).trans
    exact (ENNReal.ofReal_le_ofReal_iff ho).mp ((fockPOVM_tv_le_traceDist P ρ π).trans hcl)
  refine ⟨f ⁻¹' E,hf mE,?_,?_⟩
  · rw [← Measure.map_apply hf mE]
    change ENNReal.ofReal (1-δ) ≤ ((Measure.pi fun _ : Fin B => law).map f) E
    rw [Measure.pi_map_pi (f:=fun _ : Fin B => L) (fun _ => L.continuous.measurable.aemeasurable)]
    exact mass
  · intro x hx
    have fit := good (f x) hx (WithLp.toLp 2 (m ∘ e.symm)) _ (hC.submatrix e.symm.injective)
    rw [←coord] at fit
    let _ : IsProbabilityMeasure ((P.law π.coefficients).map L) :=
      Measure.isProbabilityMeasure_map L.continuous.measurable.aemeasurable
    have pull := tv_map_contraction L.symm L.symm.continuous.measurable (fitted (select (f x))) ((P.law π.coefficients).map L)
    have undo : ((P.law π.coefficients).map L).map L.symm = P.law π.coefficients := by
      rw [Measure.map_map L.symm.continuous.measurable L.continuous.measurable]
      have id' : (L.symm ∘ L) = id := by funext z; simp
      rw [id',Measure.map_id]
    rw [undo] at pull
    have bound : tvDist (Q (select (f x)) : Measure (Obs n)) (P.law π.coefficients) ≤ 2*o+7*η :=
      pull.trans (fit.trans (by linarith only [htv]))
    rw [gaussian_measurement_law P W hP π m S hπ] at bound
    have pair := accurate W (Q (select (f x))) π m S (2*o+7*η) hπ pπ hW.posSemidef hcal (by positivity) (by linarith) bound
    have total := (traceDist_triangle ρ.coefficients π.coefficients (decode W (Q (select (f x)))).coefficients).trans (add_le_add hcl pair)
    rw [← ENNReal.ofReal_add ho (by positivity)] at total
    exact total.trans (ENNReal.ofReal_le_ofReal (by ring_nf; rfl))
end
end AgnGaussTomo.IndexedPureBatch

namespace AgnGaussTomo
open MeasureTheory ProbabilityTheory BosonicLearn BosonicResources Matrix
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance)
open RobustReadout
open scoped ENNReal

/-- A measurable countable classical transcript summary for choosing the subsequent
quantum experiment. Both the calibration device and the fitted Gaussian have an integer index. -/
private theorem make_indexed_warm_experiment (n : ℕ) (hn : 1 ≤ n) (κ δ η : ℝ) (hκ : 1≤κ) (hδ : 0<δ)
    (hδ' : δ<1) (hη : 0<η) (hη' : η≤1) :
    ∃ (K B M : ℕ) (S : AdaptiveScheme n (B*K+M) (Lab n))
      (pick : Hist (Lab n) (B*K+M) → ℕ) (state : ℕ → Density n),
      (K:ℝ) ≤ 5 * LL κ ∧
      (B:ℝ) ≤ 32768*((n+n:ℕ):ℝ)^2*Real.log (Real.exp 1+(n+n:ℕ)+((K:ℝ)+1)/(δ/2)+20000)*20000^2 ∧
      (M:ℝ) ≤ 32768*((n+n:ℕ):ℝ)^2*Real.log (Real.exp 1+(n+n:ℕ)+1/(δ/2)+1/η)/η^2 ∧
      AgnGaussTomo.IsGaussianScheme S ∧ Measurable pick ∧ (∀ k, state k ∈ OptGaussTomo.bosePure n) ∧
      ∀ (ρ π : Density n) (m : InterleavedQuadrature (Fin n) → ℝ) (V : OscillatorCovariance (Fin n)) (o : ℝ),
        π ∈ OptGaussTomo.bosePure n → GaussianAt π.coefficients m V → opNorm V⁻¹ ≤ κ →
        traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal o → 0≤o → o≤1/20000 → 4*o+15*η≤1/1800 →
        Succeeds S ρ.coefficients (fun x => traceDist ρ.coefficients (state (pick x)).coefficients ≤
          ENNReal.ofReal (1801*o+6750*η)) δ := by
  classical
  obtain ⟨K,B,R,idx,w,P,hK,hB,hR,mi,hP,hmap,hcal⟩ :=
    robust_iterative_seed_calibration n hn κ (δ/2) hκ (by positivity) (by linarith)
  obtain ⟨M,select,decode,hM,ms,hout,hdec⟩ :=
    indexed_pure_batch n hn (δ/2) η (by positivity) (by linarith) hη hη'
  let read (v : Lab n) : Sample n := WithLp.toLp 2 v.1
  have mr : Measurable read := (PiLp.continuous_toLp 2 _).measurable.comp measurable_fst
  let split (x : Hist (Lab n) (B*K+M)) : ℕ × ℕ :=
    (idx (takeHist (Nat.le_add_right (B*K) M) x), select (fun i => read (lastHist (B*K) M x i)))
  have msplit : Measurable split := (mi.comp (measurable_take _)).prodMk (ms.comp
    (measurable_pi_lambda _ fun i => mr.comp ((measurable_pi_apply i).comp (measurable_last _ _))))
  let pack := Nat.pairEquiv
  let pick := pack ∘ split
  let state (i : ℕ) := decode (w (pack.symm i).1) (pack.symm i).2
  refine ⟨K,B,M,repeatReadout R M,pick,state,hK,hB,hM,?_,(measurable_of_countable _).comp msplit,
    fun _ => hout _ _,?_⟩
  · intro t x
    dsimp only [repeatReadout]; split <;> exact hR _ _
  intro ρ π m V o hp hg hv hcl ho hsmall hprec
  have hπ := GroupedCalibration.grouped_gaussian π m V hg
  have hinit := GroupedCalibration.vacuum_seed_bound π m V hg κ hv
  let A : Set ℕ := {j | ((2:ℝ) • ((1/2:ℝ) • grouped V)-w j).PosSemidef}
  have h := finish_batch (M := M) R ρ idx mi read mr (fun j => (P j).law ρ.coefficients) (hmap ρ)
    A (fun j y => traceDist ρ.coefficients (decode (w j) (select y)).coefficients ≤ ENNReal.ofReal (1801*o+6750*η))
    (δ/2) (by positivity) (by linarith)
    (hcal ρ π _ _ hπ hinit (hcl.trans (ENNReal.ofReal_le_ofReal hsmall)))
    (fun j hj => hdec (w j) (P j) ρ π _ _ o (hP j) hπ hp.2 hj hcl ho hprec)
  simpa only [state,pick,Function.comp_apply,Equiv.symm_apply_apply,split,show 2*(δ/2)=δ by ring] using h

end AgnGaussTomo

open MeasureTheory BosonicLearn
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance)
open scoped ENNReal

open AgnGaussTomo
theorem solution (n : ℕ) (hn : 1 ≤ n) (κ δ η : ℝ) (hκ : 1≤κ) (hδ : 0<δ)
    (hδ' : δ<1) (hη : 0<η) (hη' : η≤1) :
    ∃ (K B M : ℕ) (S : AdaptiveScheme n (B*K+M) ((Fin n ⊕ Fin n → ℝ) × ℝ))
      (pick : (Fin (B*K+M) → (Fin n ⊕ Fin n → ℝ) × ℝ) → ℕ) (state : ℕ → State (Occupation (Fin n))),
      (K:ℝ) ≤ 5 * LL κ ∧
      (B:ℝ) ≤ 32768*((n+n:ℕ):ℝ)^2*Real.log (Real.exp 1+(n+n:ℕ)+((K:ℝ)+1)/(δ/2)+20000)*20000^2 ∧
      (M:ℝ) ≤ 32768*((n+n:ℕ):ℝ)^2*Real.log (Real.exp 1+(n+n:ℕ)+1/(δ/2)+1/η)/η^2 ∧
      AgnGaussTomo.IsGaussianScheme S ∧ Measurable pick ∧ (∀ k, state k ∈ OptGaussTomo.bosePure n) ∧
      ∀ (ρ π : State (Occupation (Fin n))) (m : InterleavedQuadrature (Fin n) → ℝ) (V : OscillatorCovariance (Fin n)) (o : ℝ),
        π ∈ OptGaussTomo.bosePure n → GaussianAt π.coefficients m V → opNorm V⁻¹ ≤ κ →
        traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal o → 0≤o → o≤1/20000 → 4*o+15*η≤1/1800 →
        Succeeds S ρ.coefficients (fun x => traceDist ρ.coefficients (state (pick x)).coefficients ≤
          ENNReal.ofReal (1801*o+6750*η)) δ :=
  AgnGaussTomo.make_indexed_warm_experiment n hn κ δ η hκ hδ hδ' hη hη'
