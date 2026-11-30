-- Prove2me | solution 1 for Peng1990.SMP.costLin_expansion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:32:08.497217+00:00
-- url     : https://prove2.me/submissions/55659dff-6950-4a48-bbf0-72f73686a3e7

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc
import Theorems.hex_07.hex_28.Thm_Peng1990_SMP_perturb_admissible
import Theorems.hex_73.hex_dc.Thm_Peng1990_SMP_semimart_add
import Theorems.hex_d9.hex_51.Thm_Peng1990_SMP_semimart_expect_mul
import Theorems.hex_23.hex_98.Thm_Peng1990_SMP_semimart_expect_mul_integrable
import Theorems.hex_67.hex_1f.Thm_Peng1990_SMP_semimart_memLp
import Theorems.hex_5a.hex_a9.Thm_Peng1990_SMP_semimart_mul
import Theorems.hex_a2.hex_44.Thm_Peng1990_SMP_semimart_of_bsde
import Theorems.hex_99.hex_2c.Thm_Peng1990_SMP_semimart_of_itoProcess
import Theorems.hex_4b.hex_f2.Thm_Peng1990_SMP_state_allMom

section
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix

namespace Peng1990.SMP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {cp : ControlProblem n k d}
  {y : ℝ≥0 → Ω → Fin n → ℝ} {u : ℝ≥0 → Ω → Fin k → ℝ}
  {D : Set (ℝ≥0 × Ω)} {v0 : Fin k → ℝ}

namespace Dual

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

def ts {E : Type*} (φ : ℝ≥0 → Ω → E) : ℝ × Ω → E := fun q => φ q.1.toNNReal q.2

noncomputable abbrev μT (P : Measure Ω) (T : ℝ≥0) : Measure (ℝ × Ω) :=
  (volume.restrict (Set.Icc (0 : ℝ) T)).prod P

theorem ae_mem (P : Measure Ω) (T : ℝ≥0) :
    ∀ᵐ q ∂(μT P T), q.1 ∈ Set.Icc (0 : ℝ) T :=
  (Measure.quasiMeasurePreserving_fst).ae (ae_restrict_mem measurableSet_Icc)

theorem prod_le_prod {𝓕 : Filtration ℝ≥0 mΩ} (T : ℝ≥0) :
    (Subtype.instMeasurableSpace.prod (𝓕 T) : MeasurableSpace (Set.Iic T × Ω)) ≤
      Subtype.instMeasurableSpace.prod mΩ :=
  sup_le_sup le_rfl (MeasurableSpace.comap_mono (𝓕.le T))

theorem prog_aesm {𝓕 : Filtration ℝ≥0 mΩ} {E : Type*} [TopologicalSpace E]
    {φ : ℝ≥0 → Ω → E} (h : IsStronglyProgressive 𝓕 φ) (P : Measure Ω) (T : ℝ≥0) :
    AEStronglyMeasurable (ts φ) (μT P T) := by
  have hg : StronglyMeasurable[Subtype.instMeasurableSpace.prod mΩ]
      (fun p : Set.Iic T × Ω => φ p.1 p.2) := (h T).mono (prod_le_prod T)
  let c : ℝ × Ω → Set.Iic T × Ω := fun q => (⟨min q.1.toNNReal T, Set.mem_Iic.mpr (min_le_right _ _)⟩, q.2)
  have hc : Measurable c :=
    (((measurable_real_toNNReal.comp measurable_fst).min measurable_const).subtype_mk).prodMk
      measurable_snd
  refine (hg.comp_measurable hc).aestronglyMeasurable.congr ?_
  filter_upwards [ae_mem P T] with q hq
  have : min q.1.toNNReal T = q.1.toNNReal :=
    min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hq.2)
  simp [c, ts, this]

theorem lintegral_ts_eq {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {φ : ℝ≥0 → Ω → E} (h : IsStronglyProgressive 𝓕 φ) (P : Measure Ω) [SFinite P] (T : ℝ≥0)
    (m : ℕ) :
    ∫⁻ q, ‖ts φ q‖ₑ ^ m ∂(μT P T) =
      ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ‖φ s.toNNReal ω‖ₑ ^ m ∂volume ∂P := by
  rw [lintegral_prod_symm]
  · rfl
  · exact ((prog_aesm h P T).enorm.pow_const m)

theorem memLp_iff_LmF {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {φ : ℝ≥0 → Ω → E} (h : IsStronglyProgressive 𝓕 φ) (P : Measure Ω) [SFinite P] (T : ℝ≥0)
    (m : ℕ) (hm : m ≠ 0) :
    MemLp (ts φ) m (μT P T) ↔ LmF 𝓕 P T m φ := by
  have hm' : ((m : ℝ≥0∞)) ≠ 0 := by exact_mod_cast hm
  constructor
  · intro hL
    refine ⟨h, ?_⟩
    have := hL.2
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hm' (by simp)] at this
    simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast] at this
    rwa [lintegral_ts_eq h P T m] at this
  · intro hL
    refine ⟨prog_aesm h P T, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hm' (by simp)]
    simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast]
    rw [lintegral_ts_eq h P T m]
    exact hL.2

theorem memLp_iff_L2F {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {φ : ℝ≥0 → Ω → E} (h : IsStronglyProgressive 𝓕 φ) (P : Measure Ω) [SFinite P] (T : ℝ≥0) :
    MemLp (ts φ) 2 (μT P T) ↔ L2F 𝓕 P T φ := by
  have := memLp_iff_LmF h P T 2 (by norm_num)
  exact_mod_cast this

theorem memLp_of_momBdd {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {φ : ℝ≥0 → Ω → E} (h : IsStronglyProgressive 𝓕 φ) (P : Measure Ω) [SFinite P] (T : ℝ≥0)
    (m : ℕ) (hm : m ≠ 0) (hM : MomBdd P T m φ) : MemLp (ts φ) m (μT P T) := by
  have hm' : ((m : ℝ≥0∞)) ≠ 0 := by exact_mod_cast hm
  refine ⟨prog_aesm h P T, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hm' (by simp)]
  simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast]
  rw [lintegral_prod _ ((prog_aesm h P T).enorm.pow_const m)]
  calc ∫⁻ s in Set.Icc (0:ℝ) T, ∫⁻ ω, ‖ts φ (s, ω)‖ₑ ^ m ∂P
      ≤ ∫⁻ s in Set.Icc (0:ℝ) T, (⨆ t ≤ T, ∫⁻ ω, ‖φ t ω‖ₑ ^ m ∂P) := by
        refine setLIntegral_mono (by measurability) ?_
        intro s hs
        exact le_iSup₂ (f := fun t (_ : t ≤ T) => ∫⁻ ω, ‖φ t ω‖ₑ ^ m ∂P) s.toNNReal
          (Real.toNNReal_le_iff_le_coe.mpr hs.2)
    _ = (⨆ t ≤ T, ∫⁻ ω, ‖φ t ω‖ₑ ^ m ∂P) * volume (Set.Icc (0:ℝ) T) := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top hM (by simp)

end Dual

namespace Dual

variable {n k d : ℕ}

theorem holder442 : ENNReal.HolderTriple 4 4 2 := ⟨by
  have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
  rw [h4, ENNReal.mul_inv (by simp) (by simp), ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]⟩

theorem memLp_mul44 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) : MemLp (fun x => f x * g x) 2 μ := by
  have := holder442
  exact hg.mul hf

theorem integrable_mul22 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x => f x * g x) μ :=
  hf.integrable_mul hg

noncomputable def dotL (p : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i, p i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i

theorem dotL_apply (p w : Fin n → ℝ) : dotL p w = p ⬝ᵥ w := by
  simp [dotL, dotProduct]

structure Has2 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E → F) (f' : E → E →L[ℝ] F) (f'' : E → E →L[ℝ] E →L[ℝ] F) : Prop where
  d1 : ∀ x, HasFDerivAt f (f' x) x
  d2 : ∀ x, HasFDerivAt f' (f'' x) x

theorem Has2.of_contDiff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ 2 f) :
    Has2 f (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f)) where
  d1 x := ((hf.differentiable (by norm_num)) x).hasFDerivAt
  d2 x := (((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x).hasFDerivAt

theorem Has2.fderiv_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' f''} (h : Has2 f f' f'') :
    fderiv ℝ (fderiv ℝ f) = f'' := by
  have : fderiv ℝ f = f' := funext fun x => (h.d1 x).fderiv
  rw [this]; exact funext fun x => (h.d2 x).fderiv

theorem Has2.add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {f' f'' g' g''}
    (hf : Has2 f f' f'') (hg : Has2 g g' g'') :
    Has2 (fun x => f x + g x) (fun x => f' x + g' x) (fun x => f'' x + g'' x) where
  d1 x := (hf.d1 x).add (hg.d1 x)
  d2 x := (hf.d2 x).add (hg.d2 x)

theorem Has2.sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (s : Finset ι) {f : ι → E → F}
    {f' : ι → E → E →L[ℝ] F} {f'' : ι → E → E →L[ℝ] E →L[ℝ] F} (hf : ∀ i, Has2 (f i) (f' i) (f'' i)) :
    Has2 (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, f' i x) (fun x => ∑ i ∈ s, f'' i x) where
  d1 x := HasFDerivAt.fun_sum (fun i _ => (hf i).d1 x)
  d2 x := HasFDerivAt.fun_sum (fun i _ => (hf i).d2 x)

theorem Has2.clm {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {f' f''} (hf : Has2 f f' f'') (L : F →L[ℝ] G) :
    Has2 (fun x => L (f x)) (fun x => L.comp (f' x))
      (fun x => (ContinuousLinearMap.compL ℝ E F G L).comp (f'' x)) where
  d1 x := L.hasFDerivAt.comp x (hf.d1 x)
  d2 x := by
    have := (ContinuousLinearMap.compL ℝ E F G L).hasFDerivAt.comp x (hf.d2 x)
    rw [show (fun x => L.comp (f' x)) = ⇑(ContinuousLinearMap.compL ℝ E F G L) ∘ f' from by
      funext x; simp]
    exact this

theorem d2ham_apply (cp : ControlProblem n k d) (h3 : Assumption3 cp) (x : Fin n → ℝ)
    (v : Fin k → ℝ) (p : Fin n → ℝ) (K : Fin d → Fin n → ℝ) (a b : Fin n → ℝ) :
    fderiv ℝ (fderiv ℝ (fun x' => ham cp x' v p K)) x a b =
      fderiv ℝ (fderiv ℝ (fun x' => cp.l x' v)) x a b
      + p ⬝ᵥ fderiv ℝ (fderiv ℝ (fun x' => cp.g x' v)) x a b
      + ∑ j, K j ⬝ᵥ fderiv ℝ (fderiv ℝ (fun x' => cp.σ j x' v)) x a b := by
  have hl := Has2.of_contDiff (h3.l_c2 v)
  have hg := (Has2.of_contDiff (h3.g_c2 v)).clm (dotL p)
  have hs := Has2.sum Finset.univ (fun j => (Has2.of_contDiff (h3.σ_c2 j v)).clm (dotL (K j)))
  have H := (hl.add hg).add hs
  have hfun : (fun x' => ham cp x' v p K) = (fun x' => cp.l x' v + dotL p (cp.g x' v)
      + ∑ j, dotL (K j) (cp.σ j x' v)) := by
    funext x'; simp [ham, dotL_apply]
  rw [hfun, H.fderiv_eq]
  simp [dotL_apply, ContinuousLinearMap.sum_apply]

theorem d2_eq_hess (f : (Fin n → ℝ) → ℝ) (x w : Fin n → ℝ) :
    d2 f x w = w ⬝ᵥ (hess f x *ᵥ w) := by
  have hw : w = ∑ i, w i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  unfold d2
  conv_lhs => rw [hw]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  simp only [dotProduct, Matrix.mulVec, hess, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Dual

namespace Dual

variable {n k d : ℕ}

theorem sum3 {ι : Type*} [Fintype ι] (X Y A Q : ι → ℝ) (Γ Δ : Fin d → ι → ℝ) :
    ∑ i, (X i * Y i + A i * Q i + ∑ j, Γ j i * Δ j i) =
      X ⬝ᵥ Y + A ⬝ᵥ Q + ∑ j, Γ j ⬝ᵥ Δ j := by
  simp only [Finset.sum_add_distrib, dotProduct]
  rw [Finset.sum_comm]

theorem tr_dot (G : Matrix (Fin n) (Fin n) ℝ) (x w : Fin n → ℝ) :
    x ⬝ᵥ (Gᵀ *ᵥ w) = (G *ᵥ x) ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem alg1 (a b p l e c : Fin n → ℝ) (G Mg : Matrix (Fin n) (Fin n) ℝ)
    (S Ms : Fin d → Matrix (Fin n) (Fin n) ℝ) (K ec cc : Fin d → Fin n → ℝ) :
    (fun i => a i + 1 * b i) ⬝ᵥ (fun i => -((Gᵀ *ᵥ p + ∑ j, (S j)ᵀ *ᵥ K j + l) i))
      + (fun i => (G *ᵥ a + e) i + 1 * (G *ᵥ b + c + Mg *ᵥ a) i) ⬝ᵥ p
      + ∑ j, (fun i => (S j *ᵥ a + ec j) i + 1 * (S j *ᵥ b + cc j + Ms j *ᵥ a) i) ⬝ᵥ K j
    = (e + c + Mg *ᵥ a) ⬝ᵥ p + ∑ j, (ec j + cc j + Ms j *ᵥ a) ⬝ᵥ K j - (a + b) ⬝ᵥ l := by
  have h1 : (fun i => a i + 1 * b i) = a + b := by funext i; simp
  have h2 : (fun i => -((Gᵀ *ᵥ p + ∑ j, (S j)ᵀ *ᵥ K j + l) i)) =
      -(Gᵀ *ᵥ p + ∑ j, (S j)ᵀ *ᵥ K j + l) := rfl
  have h3 : (fun i => (G *ᵥ a + e) i + 1 * (G *ᵥ b + c + Mg *ᵥ a) i) =
      G *ᵥ a + G *ᵥ b + (e + c + Mg *ᵥ a) := by
    funext i; simp only [Pi.add_apply, one_mul]; ring
  have h4 : ∀ j, (fun i => (S j *ᵥ a + ec j) i + 1 * (S j *ᵥ b + cc j + Ms j *ᵥ a) i) =
      S j *ᵥ a + S j *ᵥ b + (ec j + cc j + Ms j *ᵥ a) := by
    intro j; funext i; simp only [Pi.add_apply, one_mul]; ring
  rw [h1, h2, h3]
  simp only [h4, dotProduct_neg, dotProduct_add, add_dotProduct, dotProduct_sum, tr_dot,
    Finset.sum_add_distrib]
  ring

theorem em_me (M : Matrix (Fin n) (Fin n) ℝ) : entriesMat (matEntries M) = M := by
  ext i j; rfl

theorem bil (M : Matrix (Fin n) (Fin n) ℝ) (x w : Fin n → ℝ) :
    (fun q : Fin n × Fin n => x q.1 * w q.2) ⬝ᵥ matEntries M = x ⬝ᵥ (M *ᵥ w) := by
  simp only [dotProduct, matEntries, Matrix.mulVec, Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem bil_neg (M : Matrix (Fin n) (Fin n) ℝ) (x w : Fin n → ℝ) :
    (fun q : Fin n × Fin n => x q.1 * w q.2) ⬝ᵥ (fun q => -(matEntries M q)) =
      -(x ⬝ᵥ (M *ᵥ w)) := by
  rw [← bil]
  exact dotProduct_neg _ _

theorem alg2 (a e0 : Fin n → ℝ) (G Pm Hm : Matrix (Fin n) (Fin n) ℝ)
    (S Qm : Fin d → Matrix (Fin n) (Fin n) ℝ) (e : Fin d → Fin n → ℝ) :
    (fun q : Fin n × Fin n => a q.1 * a q.2) ⬝ᵥ (fun q => -(matEntries
        (Gᵀ * entriesMat (matEntries Pm) + entriesMat (matEntries Pm) * G
          + ∑ j, (S j)ᵀ * entriesMat (matEntries Pm) * S j
          + ∑ j, (S j)ᵀ * entriesMat (matEntries (Qm j))
          + ∑ j, entriesMat (matEntries (Qm j)) * S j + Hm) q))
      + (fun q : Fin n × Fin n => a q.1 * (G *ᵥ a + e0) q.2 + (G *ᵥ a + e0) q.1 * a q.2
          + ∑ j, (S j *ᵥ a + e j) q.1 * (S j *ᵥ a + e j) q.2) ⬝ᵥ matEntries Pm
      + ∑ j, (fun q : Fin n × Fin n => a q.1 * (S j *ᵥ a + e j) q.2
          + (S j *ᵥ a + e j) q.1 * a q.2) ⬝ᵥ matEntries (Qm j)
    = -(a ⬝ᵥ (Hm *ᵥ a)) + (a ⬝ᵥ (Pm *ᵥ e0) + e0 ⬝ᵥ (Pm *ᵥ a)
        + ∑ j, ((S j *ᵥ a) ⬝ᵥ (Pm *ᵥ e j) + e j ⬝ᵥ (Pm *ᵥ (S j *ᵥ a))
          + a ⬝ᵥ (Qm j *ᵥ e j) + e j ⬝ᵥ (Qm j *ᵥ a)))
      + ∑ j, e j ⬝ᵥ (Pm *ᵥ e j) := by
  simp only [em_me]
  have hA : (fun q : Fin n × Fin n => a q.1 * (G *ᵥ a + e0) q.2 + (G *ᵥ a + e0) q.1 * a q.2
          + ∑ j, (S j *ᵥ a + e j) q.1 * (S j *ᵥ a + e j) q.2) =
      (fun q : Fin n × Fin n => a q.1 * (G *ᵥ a + e0) q.2)
        + (fun q : Fin n × Fin n => (G *ᵥ a + e0) q.1 * a q.2)
        + ∑ j, (fun q : Fin n × Fin n => (S j *ᵥ a + e j) q.1 * (S j *ᵥ a + e j) q.2) := by
    funext q; simp [Finset.sum_apply]
  have hG : ∀ j, (fun q : Fin n × Fin n => a q.1 * (S j *ᵥ a + e j) q.2
          + (S j *ᵥ a + e j) q.1 * a q.2) =
      (fun q : Fin n × Fin n => a q.1 * (S j *ᵥ a + e j) q.2)
        + (fun q : Fin n × Fin n => (S j *ᵥ a + e j) q.1 * a q.2) := fun j => rfl
  rw [hA, bil_neg]
  simp only [hG, add_dotProduct, sum_dotProduct, bil]
  simp only [Matrix.add_mulVec, Matrix.sum_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add,
    dotProduct_add, add_dotProduct, tr_dot, dotProduct_sum, Finset.sum_add_distrib, neg_add]
  ring

theorem hamXX_quad (cp : ControlProblem n k d) (h3 : Assumption3 cp) (x : Fin n → ℝ)
    (v : Fin k → ℝ) (p : Fin n → ℝ) (K : Fin d → Fin n → ℝ) (a : Fin n → ℝ) :
    a ⬝ᵥ (hamXX cp x v p K *ᵥ a) = d2 (fun x' => cp.l x' v) x a
      + p ⬝ᵥ d2 (fun x' => cp.g x' v) x a + ∑ j, K j ⬝ᵥ d2 (fun x' => cp.σ j x' v) x a := by
  rw [hamXX, ← d2_eq_hess]
  exact d2ham_apply cp h3 x v p K a a

theorem d2_bil (f : (Fin n → ℝ) → ℝ) (x w : Fin n → ℝ) :
    d2 f x w = (fun q : Fin n × Fin n => w q.1 * w q.2) ⬝ᵥ matEntries (hess f x) := by
  rw [bil, d2_eq_hess]

theorem norm_single_le (j : Fin n) : ‖(Pi.single j (1 : ℝ) : Fin n → ℝ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  by_cases h : i = j
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem abs_dot_le (x w : Fin n → ℝ) : |x ⬝ᵥ w| ≤ n * (‖x‖ * ‖w‖) := by
  unfold dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |x i * w i| ≤ ∑ _i : Fin n, ‖x‖ * ‖w‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm w i) (abs_nonneg _)
          (norm_nonneg _)
    _ = n * (‖x‖ * ‖w‖) := by simp

theorem norm_mulVec_le (M : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    ‖M *ᵥ w‖ ≤ n * (‖matEntries M‖ * ‖w‖) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  unfold Matrix.mulVec dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |M i j * w j| ≤ ∑ _j : Fin n, ‖matEntries M‖ * ‖w‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm (matEntries M) (i, j)) (norm_le_pi_norm w j)
          (abs_nonneg _) (norm_nonneg _)
    _ = n * (‖matEntries M‖ * ‖w‖) := by simp

theorem norm_me_transpose (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖matEntries Mᵀ‖ ≤ ‖matEntries M‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun q =>
    norm_le_pi_norm (matEntries M) (q.2, q.1)

theorem norm_me_mul (M N : Matrix (Fin n) (Fin n) ℝ) :
    ‖matEntries (M * N)‖ ≤ n * (‖matEntries M‖ * ‖matEntries N‖) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun q => ?_
  rw [Real.norm_eq_abs]
  show |(M * N) q.1 q.2| ≤ _
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |M q.1 j * N j q.2| ≤ ∑ _j : Fin n, ‖matEntries M‖ * ‖matEntries N‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm (matEntries M) (q.1, j))
          (norm_le_pi_norm (matEntries N) (j, q.2)) (abs_nonneg _) (norm_nonneg _)
    _ = n * (‖matEntries M‖ * ‖matEntries N‖) := by simp

theorem me_add (M N : Matrix (Fin n) (Fin n) ℝ) :
    matEntries (M + N) = matEntries M + matEntries N := rfl

theorem me_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix (Fin n) (Fin n) ℝ) :
    matEntries (∑ j ∈ s, M j) = ∑ j ∈ s, matEntries (M j) := by
  funext q; simp [matEntries, Finset.sum_apply, Matrix.sum_apply]

theorem jac_mulVec (f : (Fin n → ℝ) → (Fin n → ℝ)) (x a : Fin n → ℝ) :
    jac f x *ᵥ a = fderiv ℝ f x a := by
  have ha : a = ∑ j, a j • Pi.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [ha]
  ext i
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, jac,
    Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem norm_entry_le (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (i j : Fin n) :
    ‖L (Pi.single j 1) i‖ ≤ ‖L‖ :=
  calc ‖L (Pi.single j 1) i‖ ≤ ‖L (Pi.single j 1)‖ := norm_le_pi_norm _ i
    _ ≤ ‖L‖ * ‖(Pi.single j (1 : ℝ) : Fin n → ℝ)‖ := L.le_opNorm _
    _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left (norm_single_le j) (norm_nonneg _)
    _ = ‖L‖ := mul_one _

theorem norm_me_jac (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    ‖matEntries (jac f x)‖ ≤ ‖fderiv ℝ f x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun q => norm_entry_le _ q.1 q.2

theorem norm_d2_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (Fin n → ℝ) → F) (x a b : Fin n → ℝ) :
    ‖fderiv ℝ (fderiv ℝ f) x a b‖ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖a‖ * ‖b‖ :=
  (fderiv ℝ (fderiv ℝ f) x).le_opNorm₂ a b

theorem norm_grad_le (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    ‖grad f x‖ ≤ ‖fderiv ℝ f x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  calc ‖fderiv ℝ f x (Pi.single i 1)‖ ≤ ‖fderiv ℝ f x‖ * ‖(Pi.single i (1 : ℝ) : Fin n → ℝ)‖ :=
        (fderiv ℝ f x).le_opNorm _
    _ ≤ ‖fderiv ℝ f x‖ * 1 := mul_le_mul_of_nonneg_left (norm_single_le i) (norm_nonneg _)
    _ = _ := mul_one _

theorem norm_me_hess (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    ‖matEntries (hess f x)‖ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (fderiv ℝ (fderiv ℝ f) x))).2 fun q => ?_
  refine (norm_d2_le f x _ _).trans ?_
  have h1 := norm_single_le q.1
  have h2 := norm_single_le q.2
  calc ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖(Pi.single q.1 (1:ℝ) : Fin n → ℝ)‖
        * ‖(Pi.single q.2 (1:ℝ) : Fin n → ℝ)‖ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ * 1 * 1 := by gcongr
    _ = _ := by ring

noncomputable def cC {cp : ControlProblem n k d} (h3 : Assumption3 cp) : ℝ :=
  Classical.choose h3.bounds

theorem cC_spec {cp : ControlProblem n k d} (h3 : Assumption3 cp) :
    ∀ (x : Fin n → ℝ) (v : Fin k → ℝ),
    ‖fderiv ℝ (fun x => cp.g x v) x‖ ≤ cC h3 ∧
    ‖fderiv ℝ (fderiv ℝ (fun x => cp.g x v)) x‖ ≤ cC h3 ∧
    (∀ j, ‖fderiv ℝ (fun x => cp.σ j x v) x‖ ≤ cC h3) ∧
    (∀ j, ‖fderiv ℝ (fderiv ℝ (fun x => cp.σ j x v)) x‖ ≤ cC h3) ∧
    ‖fderiv ℝ (fderiv ℝ (fun x => cp.l x v)) x‖ ≤ cC h3 ∧
    ‖fderiv ℝ (fderiv ℝ cp.h) x‖ ≤ cC h3 ∧
    ‖cp.g x v‖ ≤ cC h3 * (1 + ‖x‖ + ‖v‖) ∧
    (∀ j, ‖cp.σ j x v‖ ≤ cC h3 * (1 + ‖x‖ + ‖v‖)) ∧
    ‖fderiv ℝ (fun x => cp.l x v) x‖ ≤ cC h3 * (1 + ‖x‖ + ‖v‖) ∧
    ‖fderiv ℝ cp.h x‖ ≤ cC h3 * (1 + ‖x‖ + ‖v‖) :=
  Classical.choose_spec h3.bounds

theorem cC_nonneg {cp : ControlProblem n k d} (h3 : Assumption3 cp) : 0 ≤ cC h3 :=
  (norm_nonneg _).trans (cC_spec h3 0 0).1

section bounds
variable {cp : ControlProblem n k d} (h3 : Assumption3 cp)

theorem b_gX (x : Fin n → ℝ) (v : Fin k → ℝ) (a : Fin n → ℝ) :
    ‖gX cp x v *ᵥ a‖ ≤ cC h3 * ‖a‖ := by
  rw [gX, jac_mulVec]
  exact ((fderiv ℝ _ x).le_opNorm a).trans
    (mul_le_mul_of_nonneg_right (cC_spec h3 x v).1 (norm_nonneg _))

theorem b_σX (j : Fin d) (x : Fin n → ℝ) (v : Fin k → ℝ) (a : Fin n → ℝ) :
    ‖σX cp j x v *ᵥ a‖ ≤ cC h3 * ‖a‖ := by
  rw [σX, jac_mulVec]
  exact ((fderiv ℝ _ x).le_opNorm a).trans
    (mul_le_mul_of_nonneg_right ((cC_spec h3 x v).2.2.1 j) (norm_nonneg _))

theorem b_meGX (x : Fin n → ℝ) (v : Fin k → ℝ) : ‖matEntries (gX cp x v)‖ ≤ cC h3 :=
  (norm_me_jac _ x).trans (cC_spec h3 x v).1

theorem b_meσX (j : Fin d) (x : Fin n → ℝ) (v : Fin k → ℝ) :
    ‖matEntries (σX cp j x v)‖ ≤ cC h3 :=
  (norm_me_jac _ x).trans ((cC_spec h3 x v).2.2.1 j)

theorem b_d2g (x : Fin n → ℝ) (v : Fin k → ℝ) (a : Fin n → ℝ) :
    ‖d2 (fun x => cp.g x v) x a‖ ≤ cC h3 * ‖a‖ ^ 2 := by
  refine (norm_d2_le (fun x => cp.g x v) x a a).trans ?_
  rw [sq, ← mul_assoc]
  gcongr
  exact (cC_spec h3 x v).2.1

theorem b_d2σ (j : Fin d) (x : Fin n → ℝ) (v : Fin k → ℝ) (a : Fin n → ℝ) :
    ‖d2 (fun x => cp.σ j x v) x a‖ ≤ cC h3 * ‖a‖ ^ 2 := by
  refine (norm_d2_le (fun x => cp.σ j x v) x a a).trans ?_
  rw [sq, ← mul_assoc]
  gcongr
  exact (cC_spec h3 x v).2.2.2.1 j

theorem b_d2l (x : Fin n → ℝ) (v : Fin k → ℝ) (a : Fin n → ℝ) :
    ‖d2 (fun x => cp.l x v) x a‖ ≤ cC h3 * ‖a‖ ^ 2 := by
  refine (norm_d2_le (fun x => cp.l x v) x a a).trans ?_
  rw [sq, ← mul_assoc]
  gcongr
  exact (cC_spec h3 x v).2.2.2.2.1

theorem b_lX (x : Fin n → ℝ) (v : Fin k → ℝ) :
    ‖lX cp x v‖ ≤ cC h3 * (1 + ‖x‖ + ‖v‖) :=
  (norm_grad_le _ x).trans (cC_spec h3 x v).2.2.2.2.2.2.2.2.1

theorem b_gradh (x : Fin n → ℝ) : ‖grad cp.h x‖ ≤ cC h3 * (1 + ‖x‖) := by
  have := (cC_spec h3 x 0).2.2.2.2.2.2.2.2.2
  simp only [norm_zero, add_zero] at this
  exact (norm_grad_le _ x).trans this

theorem b_hess (x : Fin n → ℝ) : ‖matEntries (hess cp.h x)‖ ≤ cC h3 :=
  (norm_me_hess _ x).trans (cC_spec h3 x 0).2.2.2.2.2.1

theorem b_g (x : Fin n → ℝ) (v : Fin k → ℝ) : ‖cp.g x v‖ ≤ cC h3 * (1 + ‖x‖ + ‖v‖) :=
  (cC_spec h3 x v).2.2.2.2.2.2.1

theorem b_σ (j : Fin d) (x : Fin n → ℝ) (v : Fin k → ℝ) :
    ‖cp.σ j x v‖ ≤ cC h3 * (1 + ‖x‖ + ‖v‖) :=
  (cC_spec h3 x v).2.2.2.2.2.2.2.1 j

theorem b_hamXX (x : Fin n → ℝ) (v : Fin k → ℝ) (p : Fin n → ℝ) (K : Fin d → Fin n → ℝ) :
    ‖matEntries (hamXX cp x v p K)‖ ≤ cC h3 * (1 + n * ‖p‖ + ∑ j, n * ‖K j‖) := by
  have hC := cC_nonneg h3
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun q => ?_
  show ‖hess (fun x' => ham cp x' v p K) x q.1 q.2‖ ≤ _
  simp only [hess, Matrix.of_apply]
  rw [d2ham_apply cp h3 x v p K]
  have e1 := norm_single_le q.1
  have e2 := norm_single_le q.2
  have hD : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : (Fin n → ℝ) → F),
      ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ cC h3 →
      ‖fderiv ℝ (fderiv ℝ f) x (Pi.single q.1 1) (Pi.single q.2 1)‖ ≤ cC h3 := by
    intro F _ _ f hf
    refine (norm_d2_le f x _ _).trans ?_
    calc ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖(Pi.single q.1 (1:ℝ) : Fin n → ℝ)‖
          * ‖(Pi.single q.2 (1:ℝ) : Fin n → ℝ)‖ ≤ cC h3 * 1 * 1 := by gcongr
      _ = cC h3 := by ring
  have h1 := hD (fun x' => cp.l x' v) (cC_spec h3 x v).2.2.2.2.1
  have h2 := hD (fun x' => cp.g x' v) (cC_spec h3 x v).2.1
  have h4 : ∀ j, ‖fderiv ℝ (fderiv ℝ fun x' => cp.σ j x' v) x (Pi.single q.1 1)
      (Pi.single q.2 1)‖ ≤ cC h3 := fun j => hD _ ((cC_spec h3 x v).2.2.2.1 j)
  calc ‖fderiv ℝ (fderiv ℝ fun x' => cp.l x' v) x (Pi.single q.1 1) (Pi.single q.2 1)
        + p ⬝ᵥ fderiv ℝ (fderiv ℝ fun x' => cp.g x' v) x (Pi.single q.1 1) (Pi.single q.2 1)
        + ∑ j, K j ⬝ᵥ fderiv ℝ (fderiv ℝ fun x' => cp.σ j x' v) x (Pi.single q.1 1)
          (Pi.single q.2 1)‖
      ≤ cC h3 + n * (‖p‖ * cC h3) + ∑ j, n * (‖K j‖ * cC h3) := by
        refine (norm_add₃_le).trans (add_le_add (add_le_add h1 ?_) ?_)
        · rw [Real.norm_eq_abs]
          refine (abs_dot_le _ _).trans ?_
          gcongr
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [Real.norm_eq_abs]
          refine (abs_dot_le _ _).trans ?_
          gcongr
          exact h4 j
    _ = cC h3 * (1 + n * ‖p‖ + ∑ j, n * ‖K j‖) := by
        rw [mul_add, mul_add, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun j _ => by ring

theorem b_l (x : Fin n → ℝ) (v : Fin k → ℝ) :
    |cp.l x v| ≤ |cp.l 0 v| + cC h3 * (1 + ‖x‖ + ‖v‖) * ‖x‖ := by
  have hC := cC_nonneg h3
  have hd : Differentiable ℝ (fun x => cp.l x v) := (h3.l_c2 v).differentiable (by norm_num)
  have hmv : ‖cp.l x v - cp.l 0 v‖ ≤ cC h3 * (1 + ‖x‖ + ‖v‖) * ‖x - 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd z) (fun z hz => ?_)
      (convex_segment 0 x) (left_mem_segment ℝ 0 x) (right_mem_segment ℝ 0 x)
    refine ((cC_spec h3 z v).2.2.2.2.2.2.2.2.1).trans ?_
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have : ‖a • (0 : Fin n → ℝ) + b • x‖ ≤ ‖x‖ := by
      rw [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg hb]
      nlinarith [norm_nonneg x]
    gcongr
  rw [sub_zero, Real.norm_eq_abs] at hmv
  have := abs_sub_abs_le_abs_sub (cp.l x v) (cp.l 0 v)
  linarith

end bounds

end Dual

namespace Dual

variable {n k d : ℕ}

noncomputable def restF (a e0 : Fin n → ℝ) (Pm : Matrix (Fin n) (Fin n) ℝ)
    (S Qm : Fin d → Matrix (Fin n) (Fin n) ℝ) (e : Fin d → Fin n → ℝ) : ℝ :=
  a ⬝ᵥ (Pm *ᵥ e0) + e0 ⬝ᵥ (Pm *ᵥ a)
    + ∑ j, ((S j *ᵥ a) ⬝ᵥ (Pm *ᵥ e j) + e j ⬝ᵥ (Pm *ᵥ (S j *ᵥ a))
      + a ⬝ᵥ (Qm j *ᵥ e j) + e j ⬝ᵥ (Qm j *ᵥ a))

theorem alg2' (a e0 : Fin n → ℝ) (G Pm Hm : Matrix (Fin n) (Fin n) ℝ)
    (S Qm : Fin d → Matrix (Fin n) (Fin n) ℝ) (e : Fin d → Fin n → ℝ) :
    (fun q : Fin n × Fin n => a q.1 * a q.2) ⬝ᵥ (fun q => -(matEntries
        (Gᵀ * entriesMat (matEntries Pm) + entriesMat (matEntries Pm) * G
          + ∑ j, (S j)ᵀ * entriesMat (matEntries Pm) * S j
          + ∑ j, (S j)ᵀ * entriesMat (matEntries (Qm j))
          + ∑ j, entriesMat (matEntries (Qm j)) * S j + Hm) q))
      + (fun q : Fin n × Fin n => a q.1 * (G *ᵥ a + e0) q.2 + (G *ᵥ a + e0) q.1 * a q.2
          + ∑ j, (S j *ᵥ a + e j) q.1 * (S j *ᵥ a + e j) q.2) ⬝ᵥ matEntries Pm
      + ∑ j, (fun q : Fin n × Fin n => a q.1 * (S j *ᵥ a + e j) q.2
          + (S j *ᵥ a + e j) q.1 * a q.2) ⬝ᵥ matEntries (Qm j)
    = -(a ⬝ᵥ (Hm *ᵥ a)) + restF a e0 Pm S Qm e + ∑ j, e j ⬝ᵥ (Pm *ᵥ e j) :=
  alg2 a e0 G Pm Hm S Qm e

variable (cp : ControlProblem n k d)

noncomputable def ErF (x : Fin n → ℝ) (v w : Fin k → ℝ) (a p : Fin n → ℝ) (K : Fin d → Fin n → ℝ)
    (Pm : Matrix (Fin n) (Fin n) ℝ) (Qm : Fin d → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ((gX cp x w - gX cp x v) *ᵥ a) ⬝ᵥ p + ∑ j, ((σX cp j x w - σX cp j x v) *ᵥ a) ⬝ᵥ K j
    + (1 / 2 : ℝ) * restF a (cp.g x w - cp.g x v) Pm (fun j => σX cp j x v) Qm
        (fun j => cp.σ j x w - cp.σ j x v)

noncomputable def MnF (x : Fin n → ℝ) (v w : Fin k → ℝ) (p : Fin n → ℝ) (K : Fin d → Fin n → ℝ)
    (Pm : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (cp.l x w - cp.l x v) + (cp.g x w - cp.g x v) ⬝ᵥ p + ∑ j, (cp.σ j x w - cp.σ j x v) ⬝ᵥ K j
    + (1 / 2 : ℝ) * ∑ j, (cp.σ j x w - cp.σ j x v) ⬝ᵥ (Pm *ᵥ (cp.σ j x w - cp.σ j x v))

noncomputable def brkF (x : Fin n → ℝ) (v w : Fin k → ℝ) (a b : Fin n → ℝ) : ℝ :=
  (cp.l x w - cp.l x v) + lX cp x v ⬝ᵥ (a + b) + (1 / 2 : ℝ) * d2 (fun x => cp.l x v) x a

noncomputable def I1F (x : Fin n → ℝ) (v w : Fin k → ℝ) (a b p : Fin n → ℝ)
    (K : Fin d → Fin n → ℝ) : ℝ :=
  (cp.g x w - cp.g x v + (1 / 2 : ℝ) • d2 (fun x => cp.g x v) x a
      + (gX cp x w - gX cp x v) *ᵥ a) ⬝ᵥ p
    + ∑ j, (cp.σ j x w - cp.σ j x v + (1 / 2 : ℝ) • d2 (fun x => cp.σ j x v) x a
      + (σX cp j x w - σX cp j x v) *ᵥ a) ⬝ᵥ K j - (a + b) ⬝ᵥ lX cp x v

noncomputable def I2F (x : Fin n → ℝ) (v w : Fin k → ℝ) (a p : Fin n → ℝ) (K : Fin d → Fin n → ℝ)
    (Pm : Matrix (Fin n) (Fin n) ℝ) (Qm : Fin d → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -(a ⬝ᵥ (hamXX cp x v p K *ᵥ a))
    + restF a (cp.g x w - cp.g x v) Pm (fun j => σX cp j x v) Qm (fun j => cp.σ j x w - cp.σ j x v)
    + ∑ j, (cp.σ j x w - cp.σ j x v) ⬝ᵥ (Pm *ᵥ (cp.σ j x w - cp.σ j x v))

variable {cp}

theorem key_identity (h3 : Assumption3 cp) (x : Fin n → ℝ) (v w : Fin k → ℝ) (a b p : Fin n → ℝ)
    (K : Fin d → Fin n → ℝ) (Pm : Matrix (Fin n) (Fin n) ℝ)
    (Qm : Fin d → Matrix (Fin n) (Fin n) ℝ) :
    brkF cp x v w a b + I1F cp x v w a b p K + (1 / 2 : ℝ) * I2F cp x v w a p K Pm Qm
      - MnF cp x v w p K Pm = ErF cp x v w a p K Pm Qm := by
  unfold brkF I1F I2F MnF ErF
  rw [hamXX_quad cp h3, dotProduct_comm (lX cp x v)]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, Finset.sum_add_distrib,
    dotProduct_comm p, fun j => dotProduct_comm (K j), ← Finset.mul_sum]
  ring

theorem MnF_self (x : Fin n → ℝ) (v : Fin k → ℝ) (p : Fin n → ℝ) (K : Fin d → Fin n → ℝ)
    (Pm : Matrix (Fin n) (Fin n) ℝ) : MnF cp x v v p K Pm = 0 := by
  simp [MnF]

theorem ErF_self (x : Fin n → ℝ) (v : Fin k → ℝ) (a p : Fin n → ℝ) (K : Fin d → Fin n → ℝ)
    (Pm : Matrix (Fin n) (Fin n) ℝ) (Qm : Fin d → Matrix (Fin n) (Fin n) ℝ) :
    ErF cp x v v a p K Pm Qm = 0 := by
  simp [ErF, restF]

theorem MnF_deltaH (x : Fin n → ℝ) (v w : Fin k → ℝ) (p : Fin n → ℝ) (K : Fin d → Fin n → ℝ)
    (Pm : Matrix (Fin n) (Fin n) ℝ) : MnF cp x v w p K Pm = deltaH cp x v w p K Pm := by
  unfold MnF deltaH ham
  simp only [sub_dotProduct, dotProduct_sub, Finset.sum_sub_distrib, dotProduct_comm p,
    fun j => dotProduct_comm (K j)]
  ring

section cont
variable (h3 : Assumption3 cp) {X : Type*} [TopologicalSpace X]
  {f : X → Fin n → ℝ} {g : X → Fin k → ℝ} (hf : Continuous f) (hg : Continuous g)
include h3 hf hg

theorem c_g : Continuous (fun z => cp.g (f z) (g z)) := h3.g_cont.comp (hf.prodMk hg)
theorem c_σ (j : Fin d) : Continuous (fun z => cp.σ j (f z) (g z)) :=
  (h3.σ_cont j).comp (hf.prodMk hg)
theorem c_l : Continuous (fun z => cp.l (f z) (g z)) := h3.l_cont.comp (hf.prodMk hg)

theorem c_gX : Continuous (fun z => gX cp (f z) (g z)) := by
  unfold gX jac
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.of_apply]
  exact (continuous_apply i).comp ((h3.gx_cont.comp (hf.prodMk hg)).clm_apply continuous_const)

theorem c_σX (j : Fin d) : Continuous (fun z => σX cp j (f z) (g z)) := by
  unfold σX jac
  refine continuous_pi fun i => continuous_pi fun j' => ?_
  simp only [Matrix.of_apply]
  exact (continuous_apply i).comp
    (((h3.σx_cont j).comp (hf.prodMk hg)).clm_apply continuous_const)

theorem c_lX : Continuous (fun z => lX cp (f z) (g z)) := by
  unfold lX grad
  exact continuous_pi fun i => (h3.lx_cont.comp (hf.prodMk hg)).clm_apply continuous_const

theorem c_d2g {a : X → Fin n → ℝ} (ha : Continuous a) :
    Continuous (fun z => d2 (fun x => cp.g x (g z)) (f z) (a z)) := by
  unfold d2
  exact ((h3.gxx_cont.comp (hf.prodMk hg)).clm_apply ha).clm_apply ha

theorem c_d2σ (j : Fin d) {a : X → Fin n → ℝ} (ha : Continuous a) :
    Continuous (fun z => d2 (fun x => cp.σ j x (g z)) (f z) (a z)) := by
  unfold d2
  exact (((h3.σxx_cont j).comp (hf.prodMk hg)).clm_apply ha).clm_apply ha

theorem c_d2l {a : X → Fin n → ℝ} (ha : Continuous a) :
    Continuous (fun z => d2 (fun x => cp.l x (g z)) (f z) (a z)) := by
  unfold d2
  exact ((h3.lxx_cont.comp (hf.prodMk hg)).clm_apply ha).clm_apply ha

theorem c_hamXX {p : X → Fin n → ℝ} {K : X → Fin d → Fin n → ℝ} (hp : Continuous p)
    (hK : Continuous K) : Continuous (fun z => hamXX cp (f z) (g z) (p z) (K z)) := by
  unfold hamXX hess
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.of_apply, d2ham_apply cp h3]
  have e1 := ((h3.lxx_cont.comp (hf.prodMk hg)).clm_apply
    (continuous_const (y := (Pi.single i (1:ℝ) : Fin n → ℝ)))).clm_apply
    (continuous_const (y := (Pi.single j (1:ℝ) : Fin n → ℝ)))
  have e2 := ((h3.gxx_cont.comp (hf.prodMk hg)).clm_apply
    (continuous_const (y := (Pi.single i (1:ℝ) : Fin n → ℝ)))).clm_apply
    (continuous_const (y := (Pi.single j (1:ℝ) : Fin n → ℝ)))
  have e3 := fun j' : Fin d => (((h3.σxx_cont j').comp (hf.prodMk hg)).clm_apply
    (continuous_const (y := (Pi.single i (1:ℝ) : Fin n → ℝ)))).clm_apply
    (continuous_const (y := (Pi.single j (1:ℝ) : Fin n → ℝ)))
  exact (e1.add (hp.dotProduct e2)).add
    (continuous_finset_sum _ fun j' _ => ((continuous_apply j').comp hK).dotProduct (e3 j'))

end cont

theorem c_me {X : Type*} [TopologicalSpace X] {M : X → Matrix (Fin n) (Fin n) ℝ}
    (hM : Continuous M) : Continuous (fun z => matEntries (M z)) :=
  continuous_pi fun q => hM.matrix_elem q.1 q.2

theorem c_em {X : Type*} [TopologicalSpace X] {z : X → Fin n × Fin n → ℝ}
    (hz : Continuous z) : Continuous (fun x => entriesMat (z x)) := by
  unfold entriesMat
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.of_apply]
  exact (continuous_apply _).comp hz

theorem c_gradh (h3 : Assumption3 cp) : Continuous (fun x => grad cp.h x) :=
  continuous_pi fun i => h3.hx_cont.clm_apply continuous_const

theorem c_hessh (h3 : Assumption3 cp) : Continuous (fun x => matEntries (hess cp.h x)) :=
  continuous_pi fun q => (h3.hxx_cont.clm_apply continuous_const).clm_apply continuous_const

end Dual

namespace Dual

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k d : ℕ}

abbrev Tup (n k d : ℕ) : Type :=
  (Fin n → ℝ) × (Fin k → ℝ) × (Fin k → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ×
    (Fin d → Fin n → ℝ) × (Fin n × Fin n → ℝ) × (Fin d → Fin n × Fin n → ℝ)

def tup (y : ℝ≥0 → Ω → Fin n → ℝ) (u w : ℝ≥0 → Ω → Fin k → ℝ) (a b p : ℝ≥0 → Ω → Fin n → ℝ)
    (K : Fin d → ℝ≥0 → Ω → Fin n → ℝ) (Pm : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ)
    (Q : Fin d → ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ) : ℝ≥0 → Ω → Tup n k d :=
  fun s ω => (y s ω, u s ω, w s ω, a s ω, b s ω, p s ω, fun j => K j s ω, matEntries (Pm s ω),
    fun j => matEntries (Q j s ω))

theorem prog_pi {𝓕 : Filtration ℝ≥0 mΩ} {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {φ : ι → ℝ≥0 → Ω → E}
    (h : ∀ j, IsStronglyProgressive 𝓕 (φ j)) :
    IsStronglyProgressive 𝓕 (fun s ω j => φ j s ω) := fun i => by
  have hm : ∀ j, Measurable[Subtype.instMeasurableSpace.prod (𝓕 i)]
      (fun p : Set.Iic i × Ω => φ j p.1 p.2) := fun j => (h j i).measurable
  let _ : MeasurableSpace (Set.Iic i × Ω) := Subtype.instMeasurableSpace.prod (𝓕 i)
  exact (measurable_pi_iff.mpr hm).stronglyMeasurable

theorem prog_of {𝓕 : Filtration ℝ≥0 mΩ} {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {Z : ℝ≥0 → Ω → X} (hZ : IsStronglyProgressive 𝓕 Z) {F : X → E} (hF : Continuous F) :
    IsStronglyProgressive 𝓕 (fun s ω => F (Z s ω)) := fun i => hF.comp_stronglyMeasurable (hZ i)

theorem prog_tup {𝓕 : Filtration ℝ≥0 mΩ} {y : ℝ≥0 → Ω → Fin n → ℝ} {u w : ℝ≥0 → Ω → Fin k → ℝ}
    {a b p : ℝ≥0 → Ω → Fin n → ℝ} {K : Fin d → ℝ≥0 → Ω → Fin n → ℝ}
    {Pm : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ} {Q : Fin d → ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hy : IsStronglyProgressive 𝓕 y) (hu : IsStronglyProgressive 𝓕 u)
    (hw : IsStronglyProgressive 𝓕 w) (ha : IsStronglyProgressive 𝓕 a)
    (hb : IsStronglyProgressive 𝓕 b) (hp : IsStronglyProgressive 𝓕 p)
    (hK : ∀ j, IsStronglyProgressive 𝓕 (K j))
    (hP : IsStronglyProgressive 𝓕 (fun s ω => matEntries (Pm s ω)))
    (hQ : ∀ j, IsStronglyProgressive 𝓕 (fun s ω => matEntries (Q j s ω))) :
    IsStronglyProgressive 𝓕 (tup y u w a b p K Pm Q) := fun i =>
  (hy i).prodMk ((hu i).prodMk ((hw i).prodMk ((ha i).prodMk ((hb i).prodMk ((hp i).prodMk
    ((prog_pi hK i).prodMk ((hP i).prodMk (prog_pi hQ i))))))))

theorem memLp_bnd {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    {f : α → E} {g : α → ℝ} {p : ℝ≥0∞} (hg : MemLp g p μ) (hf : AEStronglyMeasurable f μ)
    (c : ℝ) (h : ∀ x, ‖f x‖ ≤ c * g x) : MemLp f p μ :=
  (hg.const_mul c).of_le hf (Eventually.of_forall fun x =>
    (h x).trans (by rw [Real.norm_eq_abs]; exact le_abs_self _))

theorem cast4 : ((4 : ℕ) : ℝ≥0∞) = 4 := by norm_num

theorem LmF_comp {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0}
    {ι : Type*} [Fintype ι] {φ : ℝ≥0 → Ω → ι → ℝ} (hφ : IsStronglyProgressive 𝓕 φ) (m : ℕ)
    (hm : m ≠ 0) {g : ℝ × Ω → ℝ} (hg : MemLp g m (μT P T)) (c : ℝ)
    (h : ∀ q, ‖ts φ q‖ ≤ c * g q) (i : ι) : LmF 𝓕 P T m (fun s ω => φ s ω i) := by
  have hφi : IsStronglyProgressive 𝓕 (fun s ω => φ s ω i) := prog_of hφ (continuous_apply i)
  exact (memLp_iff_LmF hφi P T m hm).1 (memLp_bnd hg (prog_aesm hφi P T) c
    fun q => (norm_le_pi_norm (ts φ q) i).trans (h q))

theorem L2F_comp {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0}
    {ι : Type*} [Fintype ι] {φ : ℝ≥0 → Ω → ι → ℝ} (hφ : IsStronglyProgressive 𝓕 φ)
    {g : ℝ × Ω → ℝ} (hg : MemLp g 2 (μT P T)) (c : ℝ)
    (h : ∀ q, ‖ts φ q‖ ≤ c * g q) (i : ι) : L2F 𝓕 P T (fun s ω => φ s ω i) := by
  have := LmF_comp hφ 2 (by norm_num) (by exact_mod_cast hg) c h i
  exact this

theorem memLp_at {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {E : Type*}
    [NormedAddCommGroup E] {X : ℝ≥0 → Ω → E} (hX : IsStronglyProgressive 𝓕 X) (m : ℕ) (hm : m ≠ 0)
    (hb : MomBdd P T m X) {t : ℝ≥0} (ht : t ≤ T) : MemLp (X t) m P := by
  refine ⟨((hX.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by exact_mod_cast hm) (by simp)]
  simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast]
  exact lt_of_le_of_lt (le_iSup₂ (f := fun t (_ : t ≤ T) => ∫⁻ ω, ‖X t ω‖ₑ ^ m ∂P) t ht) hb

theorem momBdd_real {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {E : Type*}
    [NormedAddCommGroup E] {X : ℝ≥0 → Ω → E} (hX : IsStronglyProgressive 𝓕 X) (m : ℕ)
    (hb : MomBdd P T m X) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≤ T, ∫ ω, ‖X t ω‖ ^ m ∂P ≤ M := by
  refine ⟨(⨆ t ≤ T, ∫⁻ ω, ‖X t ω‖ₑ ^ m ∂P).toReal, ENNReal.toReal_nonneg, fun t ht => ?_⟩
  have hm : AEStronglyMeasurable (X t) P :=
    ((hX.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun ω => ‖X t ω‖ ^ m)
    (Eventually.of_forall fun ω => by positivity)
    ((continuous_pow m).comp_aestronglyMeasurable hm.norm)]
  refine ENNReal.toReal_mono hb.ne ?_
  refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun t (_ : t ≤ T) => ∫⁻ ω, ‖X t ω‖ₑ ^ m ∂P) t ht)
  refine lintegral_congr fun ω => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]

theorem perturb_cases {k : ℕ} (u : ℝ≥0 → Ω → Fin k → ℝ) (D : Set (ℝ≥0 × Ω)) (τ : ℝ≥0) (ε : ℝ)
    (v0 : Fin k → ℝ) (s : ℝ≥0) (ω : Ω) :
    perturb u D τ ε v0 s ω = u s ω ∨
      (perturb u D τ ε v0 s ω = v0 ∧ τ ≤ s ∧ (s : ℝ) ≤ τ + ε ∧ (s, ω) ∈ D) := by
  unfold perturb
  split_ifs with h
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl rfl

theorem norm_perturb_le {k : ℕ} (u : ℝ≥0 → Ω → Fin k → ℝ) (D : Set (ℝ≥0 × Ω)) (τ : ℝ≥0) (ε : ℝ)
    (v0 : Fin k → ℝ) (s : ℝ≥0) (ω : Ω) : ‖perturb u D τ ε v0 s ω‖ ≤ ‖v0‖ + ‖u s ω‖ := by
  rcases perturb_cases u D τ ε v0 s ω with h | ⟨h, -⟩ <;> rw [h]
  · exact le_add_of_nonneg_left (norm_nonneg _)
  · exact le_add_of_nonneg_right (norm_nonneg _)

end Dual

namespace Dual

variable {Ω : Type*} [MeasurableSpace Ω] {n k d : ℕ}

noncomputable def Gf (y : ℝ≥0 → Ω → Fin n → ℝ) (u : ℝ≥0 → Ω → Fin k → ℝ) (v0 : Fin k → ℝ) :
    ℝ × Ω → ℝ := fun q => 1 + ‖ts y q‖ + ‖ts u q‖ + ‖v0‖

noncomputable def Rf (y : ℝ≥0 → Ω → Fin n → ℝ) (u : ℝ≥0 → Ω → Fin k → ℝ) (v0 : Fin k → ℝ)
    (a b : ℝ≥0 → Ω → Fin n → ℝ) : ℝ × Ω → ℝ := fun q => Gf y u v0 q + ‖ts a q‖ + ‖ts b q‖

noncomputable def Pf (p : ℝ≥0 → Ω → Fin n → ℝ) (K : Fin d → ℝ≥0 → Ω → Fin n → ℝ)
    (Pm : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ) (Q : Fin d → ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ) :
    ℝ × Ω → ℝ := fun q => ‖ts p q‖ + ∑ j, ‖ts (K j) q‖ + ‖matEntries (ts Pm q)‖
      + ∑ j, ‖matEntries (ts (Q j) q)‖

section pointwise
variable {y : ℝ≥0 → Ω → Fin n → ℝ} {u : ℝ≥0 → Ω → Fin k → ℝ} {v0 : Fin k → ℝ}
  {a b p : ℝ≥0 → Ω → Fin n → ℝ} {K : Fin d → ℝ≥0 → Ω → Fin n → ℝ}
  {Pm : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ} {Q : Fin d → ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ}
  (q : ℝ × Ω)

theorem Gf_ge : 1 ≤ Gf y u v0 q := by
  unfold Gf; linarith [norm_nonneg (ts y q), norm_nonneg (ts u q), norm_nonneg v0]
theorem Gf_le_Rf : Gf y u v0 q ≤ Rf y u v0 a b q := by
  unfold Rf; linarith [norm_nonneg (ts a q), norm_nonneg (ts b q)]
theorem Rf_ge : 1 ≤ Rf y u v0 a b q := (Gf_ge q).trans (Gf_le_Rf q)
theorem a_le_Rf : ‖ts a q‖ ≤ Rf y u v0 a b q := by
  unfold Rf; linarith [Gf_ge (y := y) (u := u) (v0 := v0) q, norm_nonneg (ts b q)]
theorem b_le_Rf : ‖ts b q‖ ≤ Rf y u v0 a b q := by
  unfold Rf; linarith [Gf_ge (y := y) (u := u) (v0 := v0) q, norm_nonneg (ts a q)]
theorem yu_le_Gf : 1 + ‖ts y q‖ + ‖ts u q‖ ≤ Gf y u v0 q := by
  unfold Gf; linarith [norm_nonneg v0]
theorem yw_le_Gf (D : Set (ℝ≥0 × Ω)) (τ : ℝ≥0) (ε : ℝ) :
    1 + ‖ts y q‖ + ‖ts (perturb u D τ ε v0) q‖ ≤ Gf y u v0 q := by
  unfold Gf
  have := norm_perturb_le u D τ ε v0 q.1.toNNReal q.2
  simp only [ts] at this ⊢
  linarith
theorem v0_le_Gf : 1 + ‖ts y q‖ + ‖v0‖ ≤ Gf y u v0 q := by
  unfold Gf; linarith [norm_nonneg (ts u q)]
theorem Pf_nonneg : 0 ≤ Pf p K Pm Q q := by unfold Pf; positivity
theorem p_le_Pf : ‖ts p q‖ ≤ Pf p K Pm Q q := by
  unfold Pf
  have : 0 ≤ ∑ j, ‖ts (K j) q‖ := by positivity
  have : 0 ≤ ∑ j, ‖matEntries (ts (Q j) q)‖ := by positivity
  linarith [norm_nonneg (matEntries (ts Pm q))]
theorem K_le_Pf (j : Fin d) : ‖ts (K j) q‖ ≤ Pf p K Pm Q q := by
  unfold Pf
  have h1 : ‖ts (K j) q‖ ≤ ∑ j, ‖ts (K j) q‖ :=
    Finset.single_le_sum (f := fun j => ‖ts (K j) q‖) (fun j _ => norm_nonneg _)
      (Finset.mem_univ j)
  have : 0 ≤ ∑ j, ‖matEntries (ts (Q j) q)‖ := by positivity
  linarith [norm_nonneg (matEntries (ts Pm q)), norm_nonneg (ts p q)]
theorem P_le_Pf : ‖matEntries (ts Pm q)‖ ≤ Pf p K Pm Q q := by
  unfold Pf
  have : 0 ≤ ∑ j, ‖ts (K j) q‖ := by positivity
  have : 0 ≤ ∑ j, ‖matEntries (ts (Q j) q)‖ := by positivity
  linarith [norm_nonneg (ts p q)]
theorem Q_le_Pf (j : Fin d) : ‖matEntries (ts (Q j) q)‖ ≤ Pf p K Pm Q q := by
  unfold Pf
  have h1 : ‖matEntries (ts (Q j) q)‖ ≤ ∑ j, ‖matEntries (ts (Q j) q)‖ :=
    Finset.single_le_sum (f := fun j => ‖matEntries (ts (Q j) q)‖) (fun j _ => norm_nonneg _)
      (Finset.mem_univ j)
  have : 0 ≤ ∑ j, ‖ts (K j) q‖ := by positivity
  linarith [norm_nonneg (matEntries (ts Pm q)), norm_nonneg (ts p q)]

end pointwise

end Dual

namespace Dual

variable {n k d : ℕ}

theorem mul4_le {a b c e a' b' c' e' : ℝ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (he : e ≤ e')
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (he0 : 0 ≤ e) : a * b * c * e ≤ a' * b' * c' * e' :=
  mul_le_mul (mul_le_mul (mul_le_mul ha hb hb0 (ha0.trans ha)) hc hc0
    (mul_nonneg (ha0.trans ha) (hb0.trans hb))) he he0
    (mul_nonneg (mul_nonneg (ha0.trans ha) (hb0.trans hb)) (hc0.trans hc))

theorem abs_add4 (a b c e : ℝ) : |a + b + c + e| ≤ |a| + |b| + |c| + |e| := by
  have := abs_add_le (a + b + c) e
  have := abs_add_le (a + b) c
  have := abs_add_le a b
  linarith

section bnds
variable {cp : ControlProblem n k d} (h3 : Assumption3 cp)

theorem bnd_dr1 (x : Fin n → ℝ) (v w : Fin k → ℝ) (a : Fin n → ℝ) (R : ℝ)
    (hv : 1 + ‖x‖ + ‖v‖ ≤ R) (hw : 1 + ‖x‖ + ‖w‖ ≤ R) (ha : ‖a‖ ≤ R) :
    ‖gX cp x v *ᵥ a + (cp.g x w - cp.g x v)‖ ≤ 3 * cC h3 * R := by
  have hC := cC_nonneg h3
  have e1 := (b_gX h3 x v a).trans (mul_le_mul_of_nonneg_left ha hC)
  have e2 := (b_g h3 x w).trans (mul_le_mul_of_nonneg_left hw hC)
  have e3 := (b_g h3 x v).trans (mul_le_mul_of_nonneg_left hv hC)
  calc _ ≤ ‖gX cp x v *ᵥ a‖ + (‖cp.g x w‖ + ‖cp.g x v‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    _ ≤ cC h3 * R + (cC h3 * R + cC h3 * R) := add_le_add e1 (add_le_add e2 e3)
    _ = 3 * cC h3 * R := by ring

theorem bnd_df1 (j : Fin d) (x : Fin n → ℝ) (v w : Fin k → ℝ) (a : Fin n → ℝ) (R : ℝ)
    (hv : 1 + ‖x‖ + ‖v‖ ≤ R) (hw : 1 + ‖x‖ + ‖w‖ ≤ R) (ha : ‖a‖ ≤ R) :
    ‖σX cp j x v *ᵥ a + (cp.σ j x w - cp.σ j x v)‖ ≤ 3 * cC h3 * R := by
  have hC := cC_nonneg h3
  have e1 := (b_σX h3 j x v a).trans (mul_le_mul_of_nonneg_left ha hC)
  have e2 := (b_σ h3 j x w).trans (mul_le_mul_of_nonneg_left hw hC)
  have e3 := (b_σ h3 j x v).trans (mul_le_mul_of_nonneg_left hv hC)
  calc _ ≤ ‖σX cp j x v *ᵥ a‖ + (‖cp.σ j x w‖ + ‖cp.σ j x v‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    _ ≤ cC h3 * R + (cC h3 * R + cC h3 * R) := add_le_add e1 (add_le_add e2 e3)
    _ = 3 * cC h3 * R := by ring

theorem bnd_dr2 (x : Fin n → ℝ) (v w : Fin k → ℝ) (a b : Fin n → ℝ) (R : ℝ) (h1 : 1 ≤ R)
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ‖gX cp x v *ᵥ b + (1 / 2 : ℝ) • d2 (fun x => cp.g x v) x a + (gX cp x w - gX cp x v) *ᵥ a‖
      ≤ 4 * cC h3 * (R * R) := by
  have hC := cC_nonneg h3
  have hR : R ≤ R * R := le_mul_of_one_le_left (by linarith) h1
  have hRR : 0 ≤ cC h3 * (R * R) := mul_nonneg hC (mul_self_nonneg R)
  have ha2 : ‖a‖ ^ 2 ≤ R * R := by
    rw [sq]; exact mul_le_mul ha ha (norm_nonneg _) (by linarith)
  have e1 : ‖gX cp x v *ᵥ b‖ ≤ cC h3 * (R * R) :=
    (b_gX h3 x v b).trans (mul_le_mul_of_nonneg_left (hb.trans hR) hC)
  have e2 : ‖(1 / 2 : ℝ) • d2 (fun x => cp.g x v) x a‖ ≤ cC h3 * (R * R) := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have := (b_d2g h3 x v a).trans (mul_le_mul_of_nonneg_left ha2 hC)
    linarith
  have e3 : ‖(gX cp x w - gX cp x v) *ᵥ a‖ ≤ 2 * cC h3 * (R * R) := by
    rw [Matrix.sub_mulVec]
    refine (norm_sub_le _ _).trans ?_
    have := (b_gX h3 x w a).trans (mul_le_mul_of_nonneg_left (ha.trans hR) hC)
    have := (b_gX h3 x v a).trans (mul_le_mul_of_nonneg_left (ha.trans hR) hC)
    linarith
  calc _ ≤ ‖gX cp x v *ᵥ b‖ + ‖(1 / 2 : ℝ) • d2 (fun x => cp.g x v) x a‖
        + ‖(gX cp x w - gX cp x v) *ᵥ a‖ := norm_add₃_le
    _ ≤ cC h3 * (R * R) + cC h3 * (R * R) + 2 * cC h3 * (R * R) :=
        add_le_add (add_le_add e1 e2) e3
    _ = 4 * cC h3 * (R * R) := by ring

theorem bnd_df2 (j : Fin d) (x : Fin n → ℝ) (v w : Fin k → ℝ) (a b : Fin n → ℝ) (R : ℝ)
    (h1 : 1 ≤ R) (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ‖σX cp j x v *ᵥ b + (1 / 2 : ℝ) • d2 (fun x => cp.σ j x v) x a
      + (σX cp j x w - σX cp j x v) *ᵥ a‖ ≤ 4 * cC h3 * (R * R) := by
  have hC := cC_nonneg h3
  have hR : R ≤ R * R := le_mul_of_one_le_left (by linarith) h1
  have ha2 : ‖a‖ ^ 2 ≤ R * R := by
    rw [sq]; exact mul_le_mul ha ha (norm_nonneg _) (by linarith)
  have e1 : ‖σX cp j x v *ᵥ b‖ ≤ cC h3 * (R * R) :=
    (b_σX h3 j x v b).trans (mul_le_mul_of_nonneg_left (hb.trans hR) hC)
  have e2 : ‖(1 / 2 : ℝ) • d2 (fun x => cp.σ j x v) x a‖ ≤ cC h3 * (R * R) := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have := (b_d2σ h3 j x v a).trans (mul_le_mul_of_nonneg_left ha2 hC)
    have hRR : 0 ≤ cC h3 * (R * R) := mul_nonneg hC (mul_self_nonneg R)
    linarith
  have e3 : ‖(σX cp j x w - σX cp j x v) *ᵥ a‖ ≤ 2 * cC h3 * (R * R) := by
    rw [Matrix.sub_mulVec]
    refine (norm_sub_le _ _).trans ?_
    have := (b_σX h3 j x w a).trans (mul_le_mul_of_nonneg_left (ha.trans hR) hC)
    have := (b_σX h3 j x v a).trans (mul_le_mul_of_nonneg_left (ha.trans hR) hC)
    linarith
  calc _ ≤ ‖σX cp j x v *ᵥ b‖ + ‖(1 / 2 : ℝ) • d2 (fun x => cp.σ j x v) x a‖
        + ‖(σX cp j x w - σX cp j x v) *ᵥ a‖ := norm_add₃_le
    _ ≤ cC h3 * (R * R) + cC h3 * (R * R) + 2 * cC h3 * (R * R) :=
        add_le_add (add_le_add e1 e2) e3
    _ = 4 * cC h3 * (R * R) := by ring

theorem bnd_F1 (x : Fin n → ℝ) (v : Fin k → ℝ) (p : Fin n → ℝ) (K : Fin d → Fin n → ℝ) (Z : ℝ)
    (hv : 1 + ‖x‖ + ‖v‖ ≤ Z) (hp : ‖p‖ ≤ Z) (hK : ∀ j, ‖K j‖ ≤ Z) :
    ‖(gX cp x v)ᵀ *ᵥ p + ∑ j, (σX cp j x v)ᵀ *ᵥ K j + lX cp x v‖ ≤
      (n + d * n + 1) * cC h3 * Z := by
  have hC := cC_nonneg h3
  have e1 : ‖(gX cp x v)ᵀ *ᵥ p‖ ≤ n * (cC h3 * Z) :=
    (norm_mulVec_le _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul
      ((norm_me_transpose _).trans (b_meGX h3 x v)) hp (norm_nonneg _) hC) (Nat.cast_nonneg n))
  have e2 : ‖∑ j, (σX cp j x v)ᵀ *ᵥ K j‖ ≤ ∑ _j : Fin d, n * (cC h3 * Z) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_mulVec_le _ _).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul
      ((norm_me_transpose _).trans (b_meσX h3 j x v)) (hK j) (norm_nonneg _) hC)
      (Nat.cast_nonneg n)))
  have e3 := (b_lX h3 x v).trans (mul_le_mul_of_nonneg_left hv hC)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e2
  calc _ ≤ ‖(gX cp x v)ᵀ *ᵥ p‖ + ‖∑ j, (σX cp j x v)ᵀ *ᵥ K j‖ + ‖lX cp x v‖ := norm_add₃_le
    _ ≤ n * (cC h3 * Z) + d * (n * (cC h3 * Z)) + cC h3 * Z :=
        add_le_add (add_le_add e1 e2) e3
    _ = (n + d * n + 1) * cC h3 * Z := by ring

noncomputable def cF2 : ℝ :=
  n * cC h3 + n * cC h3 + d * (n * (n * cC h3 * cC h3)) + d * (n * cC h3) + d * (n * cC h3)
    + cC h3 * (1 + n + d * n)

theorem bnd_F2 (x : Fin n → ℝ) (v : Fin k → ℝ) (p : Fin n → ℝ) (K : Fin d → Fin n → ℝ)
    (Pm : Matrix (Fin n) (Fin n) ℝ) (Qm : Fin d → Matrix (Fin n) (Fin n) ℝ) (Z : ℝ)
    (hZ : 1 ≤ Z) (hp : ‖p‖ ≤ Z) (hK : ∀ j, ‖K j‖ ≤ Z) (hP : ‖matEntries Pm‖ ≤ Z)
    (hQ : ∀ j, ‖matEntries (Qm j)‖ ≤ Z) :
    ‖matEntries ((gX cp x v)ᵀ * entriesMat (matEntries Pm) + entriesMat (matEntries Pm) * gX cp x v
      + ∑ j, (σX cp j x v)ᵀ * entriesMat (matEntries Pm) * σX cp j x v
      + ∑ j, (σX cp j x v)ᵀ * entriesMat (matEntries (Qm j))
      + ∑ j, entriesMat (matEntries (Qm j)) * σX cp j x v + hamXX cp x v p K)‖ ≤ cF2 h3 * Z := by
  have hC := cC_nonneg h3
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hZ0 : 0 ≤ Z := by linarith
  simp only [em_me, me_add, me_sum]
  have t1 : ‖matEntries ((gX cp x v)ᵀ * Pm)‖ ≤ n * (cC h3 * Z) :=
    (norm_me_mul _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul
      ((norm_me_transpose _).trans (b_meGX h3 x v)) hP (norm_nonneg _) hC) hn)
  have t2 : ‖matEntries (Pm * gX cp x v)‖ ≤ n * (cC h3 * Z) := by
    refine (norm_me_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ hn)
    rw [mul_comm (cC h3)]
    exact mul_le_mul hP (b_meGX h3 x v) (norm_nonneg _) hZ0
  have t3 : ‖∑ j, matEntries ((σX cp j x v)ᵀ * Pm * σX cp j x v)‖ ≤
      d * (n * (n * cC h3 * cC h3) * Z) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j, ‖matEntries ((σX cp j x v)ᵀ * Pm * σX cp j x v)‖ ≤
        n * (n * cC h3 * cC h3) * Z := by
      intro j
      have i1 : ‖matEntries ((σX cp j x v)ᵀ * Pm)‖ ≤ n * (cC h3 * Z) :=
        (norm_me_mul _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul
          ((norm_me_transpose _).trans (b_meσX h3 j x v)) hP (norm_nonneg _) hC) hn)
      refine (norm_me_mul _ _).trans ?_
      calc (n : ℝ) * (‖matEntries ((σX cp j x v)ᵀ * Pm)‖ * ‖matEntries (σX cp j x v)‖)
          ≤ n * ((n * (cC h3 * Z)) * cC h3) :=
            mul_le_mul_of_nonneg_left (mul_le_mul i1 (b_meσX h3 j x v) (norm_nonneg _)
              (by positivity)) hn
        _ = n * (n * cC h3 * cC h3) * Z := by ring
    refine (Finset.sum_le_sum fun j _ => this j).trans (le_of_eq ?_)
    simp
  have t4 : ‖∑ j, matEntries ((σX cp j x v)ᵀ * Qm j)‖ ≤ d * (n * cC h3 * Z) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j, ‖matEntries ((σX cp j x v)ᵀ * Qm j)‖ ≤ n * cC h3 * Z := fun j =>
      (norm_me_mul _ _).trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left (mul_le_mul
        ((norm_me_transpose _).trans (b_meσX h3 j x v)) (hQ j) (norm_nonneg _) hC) hn)
        (by ring))
    refine (Finset.sum_le_sum fun j _ => this j).trans (le_of_eq ?_)
    simp
  have t5 : ‖∑ j, matEntries (Qm j * σX cp j x v)‖ ≤ d * (n * cC h3 * Z) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j, ‖matEntries (Qm j * σX cp j x v)‖ ≤ n * cC h3 * Z := fun j =>
      (norm_me_mul _ _).trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left (mul_le_mul
        (hQ j) (b_meσX h3 j x v) (norm_nonneg _) hZ0) hn) (by ring))
    refine (Finset.sum_le_sum fun j _ => this j).trans (le_of_eq ?_)
    simp
  have t6 : ‖matEntries (hamXX cp x v p K)‖ ≤ cC h3 * (1 + n + d * n) * Z := by
    refine (b_hamXX h3 x v p K).trans ?_
    have hs : ∑ j, (n : ℝ) * ‖K j‖ ≤ d * (n * Z) := by
      refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hK j) hn).trans
        (le_of_eq ?_)
      simp
    calc cC h3 * (1 + n * ‖p‖ + ∑ j, n * ‖K j‖) ≤ cC h3 * (Z + n * Z + d * (n * Z)) := by
          gcongr
      _ = cC h3 * (1 + n + d * n) * Z := by ring
  calc _ ≤ ‖matEntries ((gX cp x v)ᵀ * Pm)‖ + ‖matEntries (Pm * gX cp x v)‖
        + ‖∑ j, matEntries ((σX cp j x v)ᵀ * Pm * σX cp j x v)‖
        + ‖∑ j, matEntries ((σX cp j x v)ᵀ * Qm j)‖ + ‖∑ j, matEntries (Qm j * σX cp j x v)‖
        + ‖matEntries (hamXX cp x v p K)‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact norm_add_le _ _
    _ ≤ n * (cC h3 * Z) + n * (cC h3 * Z) + d * (n * (n * cC h3 * cC h3) * Z)
        + d * (n * cC h3 * Z) + d * (n * cC h3 * Z) + cC h3 * (1 + n + d * n) * Z := by
        gcongr
    _ = cF2 h3 * Z := by unfold cF2; ring

theorem bnd_brk (x : Fin n → ℝ) (v w v0 : Fin k → ℝ) (a b : Fin n → ℝ) (Z : ℝ)
    (hw : w = v ∨ w = v0) (hZ0 : 1 + ‖x‖ + ‖v0‖ ≤ Z) (hZv : 1 + ‖x‖ + ‖v‖ ≤ Z)
    (ha : ‖a‖ ≤ Z) (hb : ‖b‖ ≤ Z) :
    ‖brkF cp x v w a b‖ ≤ 2 * |cp.l x v| + |cp.l 0 v0| + (2 + 2 * n) * cC h3 * (Z * Z) := by
  have hC := cC_nonneg h3
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hZ0' : 0 ≤ Z := by linarith [norm_nonneg x, norm_nonneg v]
  have hxZ : ‖x‖ ≤ Z := by linarith [norm_nonneg v]
  have hCZZ : 0 ≤ cC h3 * (Z * Z) := mul_nonneg hC (mul_self_nonneg Z)
  have hl : |cp.l x w - cp.l x v| ≤ 2 * |cp.l x v| + |cp.l 0 v0| + cC h3 * (Z * Z) := by
    rcases hw with rfl | rfl
    · simp only [sub_self, abs_zero]; positivity
    · have h1 := b_l h3 x w
      have h2 : cC h3 * (1 + ‖x‖ + ‖w‖) * ‖x‖ ≤ cC h3 * (Z * Z) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hZ0 hxZ (norm_nonneg _) hZ0') hC
      have h3' := abs_sub (cp.l x w) (cp.l x v)
      linarith [abs_nonneg (cp.l x v)]
  have hlx : |lX cp x v ⬝ᵥ (a + b)| ≤ 2 * n * cC h3 * (Z * Z) := by
    refine (abs_dot_le _ _).trans ?_
    have e1 := (b_lX h3 x v).trans (mul_le_mul_of_nonneg_left hZv hC)
    have e2 : ‖a + b‖ ≤ Z + Z := (norm_add_le _ _).trans (add_le_add ha hb)
    calc (n : ℝ) * (‖lX cp x v‖ * ‖a + b‖) ≤ n * ((cC h3 * Z) * (Z + Z)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul e1 e2 (norm_nonneg _) (by positivity)) hn
      _ = 2 * n * cC h3 * (Z * Z) := by ring
  have hd : |(1 / 2 : ℝ) * d2 (fun x => cp.l x v) x a| ≤ cC h3 * (Z * Z) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    have := (b_d2l h3 x v a).trans (mul_le_mul_of_nonneg_left
      (show ‖a‖ ^ 2 ≤ Z * Z by rw [sq]; exact mul_le_mul ha ha (norm_nonneg _) hZ0') hC)
    rw [← Real.norm_eq_abs]
    linarith
  rw [Real.norm_eq_abs]
  unfold brkF
  calc _ ≤ |cp.l x w - cp.l x v| + |lX cp x v ⬝ᵥ (a + b)|
        + |(1 / 2 : ℝ) * d2 (fun x => cp.l x v) x a| := abs_add_three _ _ _
    _ ≤ (2 * |cp.l x v| + |cp.l 0 v0| + cC h3 * (Z * Z)) + 2 * n * cC h3 * (Z * Z)
        + cC h3 * (Z * Z) := add_le_add (add_le_add hl hlx) hd
    _ = _ := by ring

theorem bnd_Er (x : Fin n → ℝ) (v w : Fin k → ℝ) (a p : Fin n → ℝ) (K : Fin d → Fin n → ℝ)
    (Pm : Matrix (Fin n) (Fin n) ℝ) (Qm : Fin d → Matrix (Fin n) (Fin n) ℝ) (G Pn : ℝ)
    (hv : 1 + ‖x‖ + ‖v‖ ≤ G) (hw : 1 + ‖x‖ + ‖w‖ ≤ G) (hp : ‖p‖ ≤ Pn) (hK : ∀ j, ‖K j‖ ≤ Pn)
    (hP : ‖matEntries Pm‖ ≤ Pn) (hQ : ∀ j, ‖matEntries (Qm j)‖ ≤ Pn) :
    |ErF cp x v w a p K Pm Qm| ≤
      (3 + 3 * d) * (n ^ 2 * (2 * cC h3 + 1) ^ 2) * (Pn * (‖a‖ * G)) := by
  have hC := cC_nonneg h3
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set c0 := 2 * cC h3 + 1 with hc0_def
  have hc0 : 1 ≤ c0 := by linarith
  have hG1 : 1 ≤ G := by linarith [norm_nonneg x, norm_nonneg v]
  have hPn : 0 ≤ Pn := (norm_nonneg _).trans hp
  have hna := norm_nonneg a
  set U := (n : ℝ) ^ 2 * c0 ^ 2 * (Pn * (‖a‖ * G)) with hU
  have he0 : ‖cp.g x w - cp.g x v‖ ≤ c0 * G := by
    refine (norm_sub_le _ _).trans ?_
    have := (b_g h3 x w).trans (mul_le_mul_of_nonneg_left hw hC)
    have := (b_g h3 x v).trans (mul_le_mul_of_nonneg_left hv hC)
    nlinarith
  have he : ∀ j, ‖cp.σ j x w - cp.σ j x v‖ ≤ c0 * G := by
    intro j
    refine (norm_sub_le _ _).trans ?_
    have := (b_σ h3 j x w).trans (mul_le_mul_of_nonneg_left hw hC)
    have := (b_σ h3 j x v).trans (mul_le_mul_of_nonneg_left hv hC)
    nlinarith
  have hSa : ∀ j, ‖σX cp j x v *ᵥ a‖ ≤ c0 * ‖a‖ := fun j =>
    (b_σX h3 j x v a).trans (mul_le_mul_of_nonneg_right (by linarith) hna)
  have ha' : ‖a‖ ≤ c0 * ‖a‖ := le_mul_of_one_le_left hna hc0
  have hMg : ‖(gX cp x w - gX cp x v) *ᵥ a‖ ≤ c0 * ‖a‖ := by
    rw [Matrix.sub_mulVec]
    refine (norm_sub_le _ _).trans ?_
    have := b_gX h3 x w a
    have := b_gX h3 x v a
    nlinarith
  have hMs : ∀ j, ‖(σX cp j x w - σX cp j x v) *ᵥ a‖ ≤ c0 * ‖a‖ := by
    intro j
    rw [Matrix.sub_mulVec]
    refine (norm_sub_le _ _).trans ?_
    have := b_σX h3 j x w a
    have := b_σX h3 j x v a
    nlinarith
  have key : ∀ (x' w' : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (X W : ℝ), ‖x'‖ ≤ X →
      ‖matEntries M‖ ≤ Pn → ‖w'‖ ≤ W → X * W = c0 * ‖a‖ * (c0 * G) →
      |x' ⬝ᵥ (M *ᵥ w')| ≤ U := by
    intro x' w' M X W hx hM hw' hXW
    have hX : 0 ≤ X := (norm_nonneg _).trans hx
    refine (abs_dot_le _ _).trans ?_
    calc (n : ℝ) * (‖x'‖ * ‖M *ᵥ w'‖) ≤ n * (X * (n * (Pn * W))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hx ?_ (norm_nonneg _) hX) hn
          refine (norm_mulVec_le _ _).trans (mul_le_mul_of_nonneg_left ?_ hn)
          exact mul_le_mul hM hw' (norm_nonneg _) hPn
      _ = n ^ 2 * Pn * (X * W) := by ring
      _ = U := by rw [hXW, hU]; ring
  have hnn : (n : ℝ) ≤ n ^ 2 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith
  have hcc : c0 ≤ c0 ^ 2 := by nlinarith
  have key2 : ∀ (x' p' : Fin n → ℝ), ‖x'‖ ≤ c0 * ‖a‖ → ‖p'‖ ≤ Pn → |x' ⬝ᵥ p'| ≤ U := by
    intro x' p' hx hp'
    refine (abs_dot_le _ _).trans ?_
    calc (n : ℝ) * (‖x'‖ * ‖p'‖) ≤ n * (c0 * ‖a‖ * Pn) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hx hp' (norm_nonneg _) (by positivity)) hn
      _ = n * c0 * (Pn * ‖a‖) * 1 := by ring
      _ ≤ n ^ 2 * c0 ^ 2 * (Pn * ‖a‖) * G :=
          mul4_le hnn hcc le_rfl hG1 hn (by linarith) (by positivity) zero_le_one
      _ = U := by rw [hU]; ring
  have hrest : |restF a (cp.g x w - cp.g x v) Pm (fun j => σX cp j x v) Qm
      (fun j => cp.σ j x w - cp.σ j x v)| ≤ (2 + 4 * d) * U := by
    unfold restF
    have r1 := key a (cp.g x w - cp.g x v) Pm _ _ ha' hP he0 rfl
    have r2 := key (cp.g x w - cp.g x v) a Pm _ _ he0 hP ha' (by ring)
    have r3 : ∀ j, |(σX cp j x v *ᵥ a) ⬝ᵥ (Pm *ᵥ (cp.σ j x w - cp.σ j x v))
        + (cp.σ j x w - cp.σ j x v) ⬝ᵥ (Pm *ᵥ (σX cp j x v *ᵥ a))
        + a ⬝ᵥ (Qm j *ᵥ (cp.σ j x w - cp.σ j x v))
        + (cp.σ j x w - cp.σ j x v) ⬝ᵥ (Qm j *ᵥ a)| ≤ 4 * U := by
      intro j
      have s1 := key _ _ Pm _ _ (hSa j) hP (he j) rfl
      have s2 := key _ _ Pm _ _ (he j) hP (hSa j) (by ring)
      have s3 := key _ _ (Qm j) _ _ ha' (hQ j) (he j) rfl
      have s4 := key _ _ (Qm j) _ _ (he j) (hQ j) ha' (by ring)
      refine (abs_add4 _ _ _ _).trans ?_
      linarith
    have hs : |∑ j, ((σX cp j x v *ᵥ a) ⬝ᵥ (Pm *ᵥ (cp.σ j x w - cp.σ j x v))
        + (cp.σ j x w - cp.σ j x v) ⬝ᵥ (Pm *ᵥ (σX cp j x v *ᵥ a))
        + a ⬝ᵥ (Qm j *ᵥ (cp.σ j x w - cp.σ j x v))
        + (cp.σ j x w - cp.σ j x v) ⬝ᵥ (Qm j *ᵥ a))| ≤ d * (4 * U) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ => r3 j).trans (le_of_eq ?_)
      simp
    refine (abs_add_three _ _ _).trans ?_
    linarith
  have hU0 : 0 ≤ U := by positivity
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hsK : |∑ j, ((σX cp j x w - σX cp j x v) *ᵥ a) ⬝ᵥ K j| ≤ d * U := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => key2 _ _ (hMs j) (hK j)).trans (le_of_eq ?_)
    simp
  unfold ErF
  have t1 := key2 _ _ hMg hp
  have t3 : |(1 / 2 : ℝ) * restF a (cp.g x w - cp.g x v) Pm (fun j => σX cp j x v) Qm
      (fun j => cp.σ j x w - cp.σ j x v)| ≤ (1 / 2) * ((2 + 4 * d) * U) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left hrest (by norm_num)
  refine (abs_add_three _ _ _).trans ?_
  have : (3 + 3 * (d : ℝ)) * (n ^ 2 * (2 * cC h3 + 1) ^ 2) * (Pn * (‖a‖ * G)) =
      (3 + 3 * d) * U := by rw [hU]; ring
  rw [this]
  nlinarith

end bnds

end Dual

namespace Dual

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k d : ℕ}

section procs
variable (cp : ControlProblem n k d) (y : ℝ≥0 → Ω → Fin n → ℝ) (u w : ℝ≥0 → Ω → Fin k → ℝ)
  (a b p : ℝ≥0 → Ω → Fin n → ℝ) (K : Fin d → ℝ≥0 → Ω → Fin n → ℝ)
  (Pm : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ) (Q : Fin d → ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ)

noncomputable def dr1 : ℝ≥0 → Ω → Fin n → ℝ := fun s ω =>
  gX cp (y s ω) (u s ω) *ᵥ a s ω + (cp.g (y s ω) (w s ω) - cp.g (y s ω) (u s ω))
noncomputable def df1 : Fin d → ℝ≥0 → Ω → Fin n → ℝ := fun j s ω =>
  σX cp j (y s ω) (u s ω) *ᵥ a s ω + (cp.σ j (y s ω) (w s ω) - cp.σ j (y s ω) (u s ω))
noncomputable def dr2 : ℝ≥0 → Ω → Fin n → ℝ := fun s ω =>
  gX cp (y s ω) (u s ω) *ᵥ b s ω + (1 / 2 : ℝ) • d2 (fun x => cp.g x (u s ω)) (y s ω) (a s ω)
    + (gX cp (y s ω) (w s ω) - gX cp (y s ω) (u s ω)) *ᵥ a s ω
noncomputable def df2 : Fin d → ℝ≥0 → Ω → Fin n → ℝ := fun j s ω =>
  σX cp j (y s ω) (u s ω) *ᵥ b s ω
    + (1 / 2 : ℝ) • d2 (fun x => cp.σ j x (u s ω)) (y s ω) (a s ω)
    + (σX cp j (y s ω) (w s ω) - σX cp j (y s ω) (u s ω)) *ᵥ a s ω
noncomputable def F1 : ℝ≥0 → Ω → Fin n → ℝ := fun s ω =>
  (gX cp (y s ω) (u s ω))ᵀ *ᵥ p s ω + ∑ j, (σX cp j (y s ω) (u s ω))ᵀ *ᵥ K j s ω
    + lX cp (y s ω) (u s ω)
noncomputable def F2 : ℝ≥0 → Ω → Fin n × Fin n → ℝ := fun s ω => matEntries
  ((gX cp (y s ω) (u s ω))ᵀ * entriesMat (matEntries (Pm s ω))
    + entriesMat (matEntries (Pm s ω)) * gX cp (y s ω) (u s ω)
    + ∑ j, (σX cp j (y s ω) (u s ω))ᵀ * entriesMat (matEntries (Pm s ω)) * σX cp j (y s ω) (u s ω)
    + ∑ j, (σX cp j (y s ω) (u s ω))ᵀ * entriesMat (matEntries (Q j s ω))
    + ∑ j, entriesMat (matEntries (Q j s ω)) * σX cp j (y s ω) (u s ω)
    + hamXX cp (y s ω) (u s ω) (p s ω) (fun j => K j s ω))

end procs

structure Hyp {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsStdBrownian P B) (cp : ControlProblem n k d) (y : ℝ≥0 → Ω → Fin n → ℝ)
    (u : ℝ≥0 → Ω → Fin k → ℝ) (D : Set (ℝ≥0 × Ω)) (τ : ℝ≥0) (v0 : Fin k → ℝ)
    (xε y1 y2 : ℝ → ℝ≥0 → Ω → Fin n → ℝ) (p : ℝ≥0 → Ω → Fin n → ℝ)
    (K : Fin d → ℝ≥0 → Ω → Fin n → ℝ) (Pm : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ)
    (Q : Fin d → ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ) : Prop where
  h3 : Assumption3 cp
  hu : IsAdmissible cp (brownianFiltration hB) P u
  hy : SolvesState cp (brownianFiltration hB) P B u y
  hc : CostIntegrable cp P y u
  hv0 : v0 ∈ cp.U
  hD : ProgSet (brownianFiltration hB) D
  hτ : τ < cp.T
  hV : VarData cp (brownianFiltration hB) P B y u D τ v0 xε y1 y2
  h1 : SolvesFirstAdjoint cp (brownianFiltration hB) P B y u p K
  h2 : SolvesSecondAdjoint cp (brownianFiltration hB) P B y u p K Pm Q

section hyp
variable {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ}
  {hB : IsStdBrownian P B} {cp : ControlProblem n k d} {y : ℝ≥0 → Ω → Fin n → ℝ}
  {u : ℝ≥0 → Ω → Fin k → ℝ} {D : Set (ℝ≥0 × Ω)} {τ : ℝ≥0} {v0 : Fin k → ℝ}
  {xε y1 y2 : ℝ → ℝ≥0 → Ω → Fin n → ℝ} {p : ℝ≥0 → Ω → Fin n → ℝ}
  {K : Fin d → ℝ≥0 → Ω → Fin n → ℝ} {Pm : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ}
  {Q : Fin d → ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ}

theorem Hyp.ptup (H : Hyp hB cp y u D τ v0 xε y1 y2 p K Pm Q) (ε : ℝ) (hε : 0 < ε) :
    IsStronglyProgressive (brownianFiltration hB)
      (tup y u (perturb u D τ ε v0) (y1 ε) (y2 ε) p K Pm Q) :=
  prog_tup H.hy.1 H.hu.1 (perturb_admissible H.hu H.hv0 H.hD τ ε).1 (H.hV.first ε hε).1
    (H.hV.second ε hε).1 H.h1.1.1 (fun j => (H.h1.2.1 j).1) H.h2.1.1 (fun j => (H.h2.2.1 j).1)

theorem Hyp.mG4 (H : Hyp hB cp y u D τ v0 xε y1 y2 p K Pm Q) :
    MemLp (Gf y u v0) (4 : ℕ) (μT P cp.T) := by
  have hy4 := memLp_of_momBdd H.hy.1 P cp.T 4 (by norm_num) (state_allMom hB H.h3 H.hu H.hy 4)
  have hu4 := memLp_of_momBdd H.hu.1 P cp.T 4 (by norm_num) (H.hu.2.2 4 (by norm_num))
  exact (((memLp_const (1 : ℝ)).add hy4.norm).add hu4.norm).add (memLp_const ‖v0‖)

theorem Hyp.mR4 (H : Hyp hB cp y u D τ v0 xε y1 y2 p K Pm Q) (ε : ℝ) (hε : 0 < ε) :
    MemLp (Rf y u v0 (y1 ε) (y2 ε)) (4 : ℕ) (μT P cp.T) := by
  have ha := memLp_of_momBdd (H.hV.first ε hε).1 P cp.T 4 (by norm_num) (H.hV.mom1 ε hε 4)
  have hb := memLp_of_momBdd (H.hV.second ε hε).1 P cp.T 4 (by norm_num) (H.hV.mom2 ε hε 4)
  exact (H.mG4.add ha.norm).add hb.norm

theorem Hyp.mPf (H : Hyp hB cp y u D τ v0 xε y1 y2 p K Pm Q) :
    MemLp (Pf p K Pm Q) 2 (μT P cp.T) := by
  have hp := (memLp_iff_L2F H.h1.1.1 P cp.T).2 H.h1.1
  have hK := fun j => (memLp_iff_L2F (H.h1.2.1 j).1 P cp.T).2 (H.h1.2.1 j)
  have hP := (memLp_iff_L2F H.h2.1.1 P cp.T).2 H.h2.1
  have hQ := fun j => (memLp_iff_L2F (H.h2.2.1 j).1 P cp.T).2 (H.h2.2.1 j)
  exact ((hp.norm.add (memLp_finsetSum _ fun j _ => (hK j).norm)).add hP.norm).add
    (memLp_finsetSum _ fun j _ => (hQ j).norm)

theorem Hyp.pT (H : Hyp hB cp y u D τ v0 xε y1 y2 p K Pm Q) :
    ∀ᵐ ω ∂P, ∀ i, p cp.T ω i = grad cp.h (y cp.T ω) i := by
  obtain ⟨-, -, J, -, hrep⟩ := H.h1
  filter_upwards [hrep cp.T le_rfl] with ω hω
  intro i
  rw [hω.2 i]
  have h0 : (volume.restrict (Set.Icc (cp.T : ℝ) cp.T)) = 0 := by
    rw [Measure.restrict_eq_zero, Set.Icc_self]; exact Real.volume_singleton
  simp [h0]

theorem Hyp.PT (H : Hyp hB cp y u D τ v0 xε y1 y2 p K Pm Q) :
    ∀ᵐ ω ∂P, ∀ r, matEntries (Pm cp.T ω) r = matEntries (hess cp.h (y cp.T ω)) r := by
  obtain ⟨-, -, J, -, hrep⟩ := H.h2
  filter_upwards [hrep cp.T le_rfl] with ω hω
  intro r
  rw [hω.2 r]
  have h0 : (volume.restrict (Set.Icc (cp.T : ℝ) cp.T)) = 0 := by
    rw [Measure.restrict_eq_zero, Set.Icc_self]; exact Real.volume_singleton
  simp [h0]

theorem Hyp.yT (H : Hyp hB cp y u D τ v0 xε y1 y2 p K Pm Q) : MemLp (y cp.T) 2 P := by
  have := memLp_at H.hy.1 2 (by norm_num) (state_allMom hB H.h3 H.hu H.hy 2) (le_refl cp.T)
  exact_mod_cast this

theorem cpr : Continuous (fun z : Tup n k d => z.1) ∧ Continuous (fun z : Tup n k d => z.2.1) ∧
    Continuous (fun z : Tup n k d => z.2.2.1) ∧ Continuous (fun z : Tup n k d => z.2.2.2.1) ∧
    Continuous (fun z : Tup n k d => z.2.2.2.2.1) ∧
    Continuous (fun z : Tup n k d => z.2.2.2.2.2.1) ∧
    Continuous (fun z : Tup n k d => z.2.2.2.2.2.2.1) ∧
    Continuous (fun z : Tup n k d => z.2.2.2.2.2.2.2.1) ∧
    Continuous (fun z : Tup n k d => z.2.2.2.2.2.2.2.2) :=
  ⟨continuous_fst, continuous_snd.fst, continuous_snd.snd.fst, continuous_snd.snd.snd.fst,
    continuous_snd.snd.snd.snd.fst, continuous_snd.snd.snd.snd.snd.fst,
    continuous_snd.snd.snd.snd.snd.snd.fst, continuous_snd.snd.snd.snd.snd.snd.snd.fst,
    continuous_snd.snd.snd.snd.snd.snd.snd.snd⟩

theorem Hyp.first_data (H : Hyp hB cp y u D τ v0 xε y1 y2 p K Pm Q) (ε : ℝ) (hε : 0 < ε) :
    (∀ i, LmF (brownianFiltration hB) P cp.T 4
      (fun s ω => dr1 cp y u (perturb u D τ ε v0) (y1 ε) s ω i)) ∧
    (∀ j i, LmF (brownianFiltration hB) P cp.T 4
      (fun s ω => df1 cp y u (perturb u D τ ε v0) (y1 ε) j s ω i)) ∧
    (∀ i, L2F (brownianFiltration hB) P cp.T
      (fun s ω => dr2 cp y u (perturb u D τ ε v0) (y1 ε) (y2 ε) s ω i)) ∧
    (∀ j i, L2F (brownianFiltration hB) P cp.T
      (fun s ω => df2 cp y u (perturb u D τ ε v0) (y1 ε) (y2 ε) j s ω i)) := by
  set w := perturb u D τ ε v0 with hw_def
  have h3 := H.h3
  have hT := H.ptup ε hε
  obtain ⟨c1, c2, c3, c4, c5, -, -, -, -⟩ := (cpr : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    Continuous (fun z : Tup n k d => z.2.2.2.2.2.2.2.2))
  set R := Rf y u v0 (y1 ε) (y2 ε)
  have hR4 := H.mR4 ε hε
  have hR4' : MemLp R 4 (μT P cp.T) := by rw [← cast4]; exact hR4
  have hRR : MemLp (fun q => R q * R q) 2 (μT P cp.T) := memLp_mul44 hR4' hR4'
  have hv : ∀ q, 1 + ‖ts y q‖ + ‖ts u q‖ ≤ R q := fun q => (yu_le_Gf q).trans (Gf_le_Rf q)
  have hw : ∀ q, 1 + ‖ts y q‖ + ‖ts w q‖ ≤ R q := fun q =>
    (yw_le_Gf q D τ ε).trans (Gf_le_Rf q)
  refine ⟨fun i => ?_, fun j i => ?_, fun i => ?_, fun j i => ?_⟩
  · have hp : IsStronglyProgressive (brownianFiltration hB) (dr1 cp y u w (y1 ε)) :=
      prog_of hT ((c_gX h3 c1 c2).matrix_mulVec c4 |>.add ((c_g h3 c1 c3).sub (c_g h3 c1 c2)))
    exact LmF_comp hp 4 (by norm_num) hR4 (3 * cC h3)
      (fun q => bnd_dr1 h3 _ _ _ _ _ (hv q) (hw q) (a_le_Rf q)) i
  · have hp : IsStronglyProgressive (brownianFiltration hB) (df1 cp y u w (y1 ε) j) :=
      prog_of hT ((c_σX h3 c1 c2 j).matrix_mulVec c4 |>.add
        ((c_σ h3 c1 c3 j).sub (c_σ h3 c1 c2 j)))
    exact LmF_comp hp 4 (by norm_num) hR4 (3 * cC h3)
      (fun q => bnd_df1 h3 j _ _ _ _ _ (hv q) (hw q) (a_le_Rf q)) i
  · have hp : IsStronglyProgressive (brownianFiltration hB) (dr2 cp y u w (y1 ε) (y2 ε)) :=
      prog_of hT (((c_gX h3 c1 c2).matrix_mulVec c5 |>.add
        ((continuous_const (y := (1 / 2 : ℝ))).smul (c_d2g h3 c1 c2 c4))).add
        (((c_gX h3 c1 c3).sub (c_gX h3 c1 c2)).matrix_mulVec c4))
    exact L2F_comp hp hRR (4 * cC h3)
      (fun q => bnd_dr2 h3 _ _ _ _ _ _ (Rf_ge q) (a_le_Rf q) (b_le_Rf q)) i
  · have hp : IsStronglyProgressive (brownianFiltration hB) (df2 cp y u w (y1 ε) (y2 ε) j) :=
      prog_of hT (((c_σX h3 c1 c2 j).matrix_mulVec c5 |>.add
        ((continuous_const (y := (1 / 2 : ℝ))).smul (c_d2σ h3 c1 c2 j c4))).add
        (((c_σX h3 c1 c3 j).sub (c_σX h3 c1 c2 j)).matrix_mulVec c4))
    exact L2F_comp hp hRR (4 * cC h3)
      (fun q => bnd_df2 h3 j _ _ _ _ _ _ (Rf_ge q) (a_le_Rf q) (b_le_Rf q)) i

theorem Hyp.adj_data (H : Hyp hB cp y u D τ v0 xε y1 y2 p K Pm Q) :
    (∀ i, L2F (brownianFiltration hB) P cp.T (fun s ω => F1 cp y u p K s ω i)) ∧
    (∀ r, L2F (brownianFiltration hB) P cp.T (fun s ω => F2 cp y u p K Pm Q s ω r)) ∧
    (∀ i, MemLp (fun ω => grad cp.h (y cp.T ω) i) 2 P) ∧
    (∀ r, MemLp (fun ω => matEntries (hess cp.h (y cp.T ω)) r) 2 P) := by
  have h3 := H.h3
  have hT := H.ptup 1 one_pos
  obtain ⟨c1, c2, -, -, -, c6, c7, c8, c9⟩ := (cpr : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    Continuous (fun z : Tup n k d => z.2.2.2.2.2.2.2.2))
  set G := Gf y u v0
  have hG2 : MemLp G 2 (μT P cp.T) := by
    have := H.mG4; rw [cast4] at this; exact this.mono_exponent (by norm_num)
  have hZ : MemLp (fun q => Pf p K Pm Q q + G q) 2 (μT P cp.T) := H.mPf.add hG2
  have hyT := H.yT
  refine ⟨fun i => ?_, fun r => ?_, fun i => ?_, fun r => ?_⟩
  · have hp : IsStronglyProgressive (brownianFiltration hB) (F1 cp y u p K) :=
      prog_of hT ((((c_gX h3 c1 c2).matrix_transpose.matrix_mulVec c6).add
        (continuous_finset_sum _ fun j _ => (c_σX h3 c1 c2 j).matrix_transpose.matrix_mulVec
          ((continuous_apply j).comp c7))).add (c_lX h3 c1 c2))
    refine L2F_comp hp hZ ((n + d * n + 1) * cC h3) (fun q => ?_) i
    have h1 := Pf_nonneg (p := p) (K := K) (Pm := Pm) (Q := Q) q
    exact bnd_F1 h3 _ _ _ _ _ ((yu_le_Gf q).trans (by linarith))
      ((p_le_Pf q).trans (by linarith [Gf_ge (y := y) (u := u) (v0 := v0) q]))
      (fun j => (K_le_Pf q j).trans (by linarith [Gf_ge (y := y) (u := u) (v0 := v0) q]))
  · have hp : IsStronglyProgressive (brownianFiltration hB) (F2 cp y u p K Pm Q) :=
      prog_of hT (c_me (((((((c_gX h3 c1 c2).matrix_transpose.matrix_mul (c_em c8)).add
        ((c_em c8).matrix_mul (c_gX h3 c1 c2))).add
        (continuous_finset_sum _ fun j _ =>
          ((c_σX h3 c1 c2 j).matrix_transpose.matrix_mul (c_em c8)).matrix_mul
            (c_σX h3 c1 c2 j))).add
        (continuous_finset_sum _ fun j _ => (c_σX h3 c1 c2 j).matrix_transpose.matrix_mul
          (c_em ((continuous_apply j).comp c9)))).add
        (continuous_finset_sum _ fun j _ => (c_em ((continuous_apply j).comp c9)).matrix_mul
          (c_σX h3 c1 c2 j))).add (c_hamXX h3 c1 c2 c6 c7)))
    refine L2F_comp hp hZ (cF2 h3) (fun q => ?_) r
    have h1 := Pf_nonneg (p := p) (K := K) (Pm := Pm) (Q := Q) q
    have h2 := Gf_ge (y := y) (u := u) (v0 := v0) q
    exact bnd_F2 h3 _ _ _ _ _ _ _ (by linarith) ((p_le_Pf q).trans (by linarith))
      (fun j => (K_le_Pf q j).trans (by linarith)) ((P_le_Pf q).trans (by linarith))
      (fun j => (Q_le_Pf q j).trans (by linarith))
  · exact memLp_bnd ((memLp_const (1 : ℝ)).add hyT.norm)
      (((continuous_apply i).comp (c_gradh h3)).comp_aestronglyMeasurable hyT.1) (cC h3)
      (fun ω => (norm_le_pi_norm (grad cp.h (y cp.T ω)) i).trans (b_gradh h3 _))
  · exact MemLp.of_bound (((continuous_apply r).comp (c_hessh h3)).comp_aestronglyMeasurable
      hyT.1) (cC h3) (Eventually.of_forall fun ω =>
        (norm_le_pi_norm (matEntries (hess cp.h (y cp.T ω))) r).trans (b_hess h3 _))

end hyp

end Dual

namespace Dual

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k d : ℕ}

theorem L2F_of_LmF4 {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0}
    {E : Type*} [NormedAddCommGroup E] {φ : ℝ≥0 → Ω → E} (h : LmF 𝓕 P T 4 φ) : L2F 𝓕 P T φ :=
  (memLp_iff_L2F h.1 P T).1 (((memLp_iff_LmF h.1 P T 4 (by norm_num)).2 h).mono_exponent
    (by norm_num))

section hyp2
variable {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ}
  {hB : IsStdBrownian P B} {cp : ControlProblem n k d} {y : ℝ≥0 → Ω → Fin n → ℝ}
  {u : ℝ≥0 → Ω → Fin k → ℝ} {D : Set (ℝ≥0 × Ω)} {τ : ℝ≥0} {v0 : Fin k → ℝ}
  {xε y1 y2 : ℝ → ℝ≥0 → Ω → Fin n → ℝ} {p : ℝ≥0 → Ω → Fin n → ℝ}
  {K : Fin d → ℝ≥0 → Ω → Fin n → ℝ} {Pm : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ}
  {Q : Fin d → ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ}

theorem Hyp.first_dual (H : Hyp hB cp y u D τ v0 xε y1 y2 p K Pm Q) (ε : ℝ) (hε : 0 < ε) :
    Integrable (fun ω => grad cp.h (y cp.T ω) ⬝ᵥ (y1 ε cp.T ω + y2 ε cp.T ω)) P ∧
    Integrable (fun q => I1F cp (ts y q) (ts u q) (ts (perturb u D τ ε v0) q) (ts (y1 ε) q)
      (ts (y2 ε) q) (ts p q) (fun j => ts (K j) q)) (μT P cp.T) ∧
    ∫ ω, grad cp.h (y cp.T ω) ⬝ᵥ (y1 ε cp.T ω + y2 ε cp.T ω) ∂P =
      ∫ q, I1F cp (ts y q) (ts u q) (ts (perturb u D τ ε v0) q) (ts (y1 ε) q)
        (ts (y2 ε) q) (ts p q) (fun j => ts (K j) q) ∂(μT P cp.T) := by
  set w := perturb u D τ ε v0 with hw_def
  obtain ⟨ha1, -, ha2, -⟩ := H.first_data ε hε
  obtain ⟨hF, -, hξ, -⟩ := H.adj_data
  have hx1 : IsItoProcess (brownianFiltration hB) P cp.T B 0 (dr1 cp y u w (y1 ε))
      (df1 cp y u w (y1 ε)) (y1 ε) := H.hV.first ε hε
  have hx2 : IsItoProcess (brownianFiltration hB) P cp.T B 0 (dr2 cp y u w (y1 ε) (y2 ε))
      (df2 cp y u w (y1 ε) (y2 ε)) (y2 ε) := H.hV.second ε hε
  have hz := fun i => semimart_add hB
    (semimart_of_itoProcess hB hx1 (fun i => L2F_of_LmF4 (ha1 i)) i)
    (semimart_of_itoProcess hB hx2 ha2 i) 1
  have hp := fun i => semimart_of_bsde hB H.h1 hξ hF i
  have E := fun i => semimart_expect_mul hB (hz i) (hp i) (le_refl cp.T)
  have hint := fun i => semimart_expect_mul_integrable hB (hz i) (hp i) (le_refl cp.T)
  have hmz := fun i => semimart_memLp hB (hz i) (le_refl cp.T)
  have hmp := fun i => semimart_memLp hB (hp i) (le_refl cp.T)
  have hid := fun q : ℝ × Ω =>
    (sum3 (fun i => ts (y1 ε) q i + 1 * ts (y2 ε) q i) (fun i => -(ts (F1 cp y u p K) q i))
      (fun i => ts (dr1 cp y u w (y1 ε)) q i + 1 * ts (dr2 cp y u w (y1 ε) (y2 ε)) q i) (ts p q)
      (fun j i => ts (df1 cp y u w (y1 ε) j) q i + 1 * ts (df2 cp y u w (y1 ε) (y2 ε) j) q i)
      (fun j => ts (K j) q)).trans
    (alg1 (ts (y1 ε) q) (ts (y2 ε) q) (ts p q) (lX cp (ts y q) (ts u q))
      (cp.g (ts y q) (ts w q) - cp.g (ts y q) (ts u q))
      ((1 / 2 : ℝ) • d2 (fun x => cp.g x (ts u q)) (ts y q) (ts (y1 ε) q))
      (gX cp (ts y q) (ts u q)) (gX cp (ts y q) (ts w q) - gX cp (ts y q) (ts u q))
      (fun j => σX cp j (ts y q) (ts u q))
      (fun j => σX cp j (ts y q) (ts w q) - σX cp j (ts y q) (ts u q))
      (fun j => ts (K j) q) (fun j => cp.σ j (ts y q) (ts w q) - cp.σ j (ts y q) (ts u q))
      (fun j => (1 / 2 : ℝ) • d2 (fun x => cp.σ j x (ts u q)) (ts y q) (ts (y1 ε) q)))
  have hsumI : Integrable (fun ω => ∑ i, (y1 ε cp.T ω i + 1 * y2 ε cp.T ω i) * p cp.T ω i) P :=
    integrable_finsetSum _ fun i _ => (hmz i).integrable_mul (hmp i)
  have hae : (fun ω => grad cp.h (y cp.T ω) ⬝ᵥ (y1 ε cp.T ω + y2 ε cp.T ω)) =ᵐ[P]
      fun ω => ∑ i, (y1 ε cp.T ω i + 1 * y2 ε cp.T ω i) * p cp.T ω i := by
    filter_upwards [H.pT] with ω hω
    simp only [dotProduct, Pi.add_apply, one_mul, hω]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨hsumI.congr hae.symm, (integrable_finsetSum _ fun i _ => hint i).congr
    (Eventually.of_forall hid), ?_⟩
  rw [integral_congr_ae hae, integral_finsetSum _
    (f := fun i ω => (y1 ε cp.T ω i + 1 * y2 ε cp.T ω i) * p cp.T ω i)
    fun i _ => (hmz i).integrable_mul (hmp i)]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans
    ((integral_finsetSum _ fun i _ => hint i).symm.trans
      (integral_congr_ae (Eventually.of_forall hid)))
  rw [E i]
  simp only [Pi.zero_apply, mul_zero, add_zero, zero_mul, integral_zero, zero_add]
  exact (integral_prod_symm _ (hint i)).symm

theorem Hyp.second_dual (H : Hyp hB cp y u D τ v0 xε y1 y2 p K Pm Q) (ε : ℝ) (hε : 0 < ε) :
    Integrable (fun ω => d2 cp.h (y cp.T ω) (y1 ε cp.T ω)) P ∧
    Integrable (fun q => I2F cp (ts y q) (ts u q) (ts (perturb u D τ ε v0) q) (ts (y1 ε) q)
      (ts p q) (fun j => ts (K j) q) (ts Pm q) (fun j => ts (Q j) q)) (μT P cp.T) ∧
    ∫ ω, d2 cp.h (y cp.T ω) (y1 ε cp.T ω) ∂P =
      ∫ q, I2F cp (ts y q) (ts u q) (ts (perturb u D τ ε v0) q) (ts (y1 ε) q)
        (ts p q) (fun j => ts (K j) q) (ts Pm q) (fun j => ts (Q j) q) ∂(μT P cp.T) := by
  set w := perturb u D τ ε v0 with hw_def
  obtain ⟨ha1, hg1, -, -⟩ := H.first_data ε hε
  obtain ⟨-, hF2, -, hξ2⟩ := H.adj_data
  have hx1 : IsItoProcess (brownianFiltration hB) P cp.T B 0 (dr1 cp y u w (y1 ε))
      (df1 cp y u w (y1 ε)) (y1 ε) := H.hV.first ε hε
  have hy1 := fun i => semimart_of_itoProcess hB hx1 (fun i => L2F_of_LmF4 (ha1 i)) i
  have hZ := fun r : Fin n × Fin n => semimart_mul hB (hy1 r.1) (hy1 r.2) (memLp_const _)
    (memLp_const _) (ha1 r.1) (ha1 r.2) (fun j => hg1 j r.1) (fun j => hg1 j r.2)
  have hPq := fun r => semimart_of_bsde hB H.h2 hξ2 hF2 r
  have E := fun r => semimart_expect_mul hB (hZ r) (hPq r) (le_refl cp.T)
  have hint := fun r => semimart_expect_mul_integrable hB (hZ r) (hPq r) (le_refl cp.T)
  have hmZ := fun r => semimart_memLp hB (hZ r) (le_refl cp.T)
  have hmP := fun r => semimart_memLp hB (hPq r) (le_refl cp.T)
  have hid := fun q : ℝ × Ω =>
    (sum3 (fun r : Fin n × Fin n => ts (y1 ε) q r.1 * ts (y1 ε) q r.2)
      (fun r => -(ts (F2 cp y u p K Pm Q) q r))
      (fun r => ts (y1 ε) q r.1 * ts (dr1 cp y u w (y1 ε)) q r.2
        + ts (dr1 cp y u w (y1 ε)) q r.1 * ts (y1 ε) q r.2
        + ∑ j, ts (df1 cp y u w (y1 ε) j) q r.1 * ts (df1 cp y u w (y1 ε) j) q r.2)
      (matEntries (ts Pm q))
      (fun j r => ts (y1 ε) q r.1 * ts (df1 cp y u w (y1 ε) j) q r.2
        + ts (df1 cp y u w (y1 ε) j) q r.1 * ts (y1 ε) q r.2)
      (fun j => matEntries (ts (Q j) q))).trans
    (alg2' (ts (y1 ε) q) (cp.g (ts y q) (ts w q) - cp.g (ts y q) (ts u q))
      (gX cp (ts y q) (ts u q)) (ts Pm q)
      (hamXX cp (ts y q) (ts u q) (ts p q) (fun j => ts (K j) q))
      (fun j => σX cp j (ts y q) (ts u q)) (fun j => ts (Q j) q)
      (fun j => cp.σ j (ts y q) (ts w q) - cp.σ j (ts y q) (ts u q)))
  have hsumI : Integrable (fun ω => ∑ r : Fin n × Fin n,
      (y1 ε cp.T ω r.1 * y1 ε cp.T ω r.2) * matEntries (Pm cp.T ω) r) P :=
    integrable_finsetSum _ fun r _ => (hmZ r).integrable_mul (hmP r)
  have hae : (fun ω => d2 cp.h (y cp.T ω) (y1 ε cp.T ω)) =ᵐ[P]
      fun ω => ∑ r : Fin n × Fin n,
        (y1 ε cp.T ω r.1 * y1 ε cp.T ω r.2) * matEntries (Pm cp.T ω) r := by
    filter_upwards [H.PT] with ω hω
    rw [d2_bil]
    simp only [dotProduct, hω]
  refine ⟨hsumI.congr hae.symm, (integrable_finsetSum _ fun r _ => hint r).congr
    (Eventually.of_forall hid), ?_⟩
  rw [integral_congr_ae hae, integral_finsetSum _
    (f := fun r ω => (y1 ε cp.T ω r.1 * y1 ε cp.T ω r.2) * matEntries (Pm cp.T ω) r)
    fun r _ => (hmZ r).integrable_mul (hmP r)]
  refine (Finset.sum_congr rfl fun r _ => ?_).trans
    ((integral_finsetSum _ fun r _ => hint r).symm.trans
      (integral_congr_ae (Eventually.of_forall hid)))
  rw [E r]
  simp only [Pi.zero_apply, mul_zero, zero_mul, integral_zero, zero_add]
  exact (integral_prod_symm _ (hint r)).symm

end hyp2

end Dual

namespace Dual

variable {n k d : ℕ}

section cont2
variable {cp : ControlProblem n k d} (h3 : Assumption3 cp) {X : Type*} [TopologicalSpace X]
include h3

theorem c_brkF {x : X → Fin n → ℝ} {v w : X → Fin k → ℝ} {a b : X → Fin n → ℝ}
    (hx : Continuous x) (hv : Continuous v) (hw : Continuous w) (ha : Continuous a)
    (hb : Continuous b) : Continuous fun z => brkF cp (x z) (v z) (w z) (a z) (b z) := by
  unfold brkF
  exact (((c_l h3 hx hw).sub (c_l h3 hx hv)).add ((c_lX h3 hx hv).dotProduct (ha.add hb))).add
    (continuous_const.mul (c_d2l h3 hx hv ha))

theorem c_ErF {x : X → Fin n → ℝ} {v w : X → Fin k → ℝ} {a p : X → Fin n → ℝ}
    {K : X → Fin d → Fin n → ℝ} {Pm : X → Matrix (Fin n) (Fin n) ℝ}
    {Qm : X → Fin d → Matrix (Fin n) (Fin n) ℝ}
    (hx : Continuous x) (hv : Continuous v) (hw : Continuous w) (ha : Continuous a)
    (hp : Continuous p) (hK : Continuous K) (hP : Continuous Pm) (hQ : Continuous Qm) :
    Continuous fun z => ErF cp (x z) (v z) (w z) (a z) (p z) (K z) (Pm z) (Qm z) := by
  have hKj : ∀ j, Continuous fun z => K z j := fun j => (continuous_apply j).comp hK
  have hQj : ∀ j, Continuous fun z => Qm z j := fun j => (continuous_apply j).comp hQ
  have he0 := (c_g h3 hx hw).sub (c_g h3 hx hv)
  have hej : ∀ j, Continuous fun z => cp.σ j (x z) (w z) - cp.σ j (x z) (v z) := fun j =>
    (c_σ h3 hx hw j).sub (c_σ h3 hx hv j)
  have hSa : ∀ j, Continuous fun z => σX cp j (x z) (v z) *ᵥ a z := fun j =>
    (c_σX h3 hx hv j).matrix_mulVec ha
  unfold ErF restF
  refine (((((c_gX h3 hx hw).sub (c_gX h3 hx hv)).matrix_mulVec ha).dotProduct hp).add
    (continuous_finset_sum _ fun j _ =>
      (((c_σX h3 hx hw j).sub (c_σX h3 hx hv j)).matrix_mulVec ha).dotProduct (hKj j))).add
    (continuous_const.mul ?_)
  exact ((ha.dotProduct (hP.matrix_mulVec he0)).add (he0.dotProduct (hP.matrix_mulVec ha))).add
    (continuous_finset_sum _ fun j _ => ((((hSa j).dotProduct (hP.matrix_mulVec (hej j))).add
      ((hej j).dotProduct (hP.matrix_mulVec (hSa j)))).add
      (ha.dotProduct ((hQj j).matrix_mulVec (hej j)))).add
      ((hej j).dotProduct ((hQj j).matrix_mulVec ha)))

end cont2

noncomputable def cE {cp : ControlProblem n k d} (h3 : Assumption3 cp) : ℝ :=
  (3 + 3 * d) * (n ^ 2 * (2 * cC h3 + 1) ^ 2)

theorem cE_nonneg {cp : ControlProblem n k d} (h3 : Assumption3 cp) : 0 ≤ cE h3 := by
  unfold cE; have := cC_nonneg h3; positivity

theorem amgm3 {x a G t ε : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hG : 0 ≤ G) (ht : 0 < t)
    (hε : 0 < ε) :
    x * (a * G) ≤ t / 2 * x ^ 2 + 1 / (4 * t) * (a ^ 4 / ε + ε * G ^ 4) := by
  have h1 : x * (a * G) ≤ (t * x ^ 2 + (a * G) ^ 2 / t) / 2 := by
    have h0 : 0 ≤ (t * x - a * G) ^ 2 / t := by positivity
    have e : (t * x - a * G) ^ 2 / t = t * x ^ 2 - 2 * (x * (a * G)) + (a * G) ^ 2 / t := by
      field_simp; ring
    linarith
  have h2 : (a * G) ^ 2 ≤ (a ^ 4 / ε + ε * G ^ 4) / 2 := by
    have h0 : 0 ≤ (a ^ 2 - ε * G ^ 2) ^ 2 / ε := by positivity
    have e : (a ^ 2 - ε * G ^ 2) ^ 2 / ε = a ^ 4 / ε - 2 * (a * G) ^ 2 + ε * G ^ 4 := by
      field_simp; ring
    linarith
  have h3 : (a * G) ^ 2 / t ≤ (a ^ 4 / ε + ε * G ^ 4) / 2 / t :=
    div_le_div_of_nonneg_right h2 ht.le
  calc x * (a * G) ≤ (t * x ^ 2 + (a * G) ^ 2 / t) / 2 := h1
    _ ≤ (t * x ^ 2 + (a ^ 4 / ε + ε * G ^ 4) / 2 / t) / 2 := by linarith
    _ = _ := by field_simp; ring

theorem pow4_sum {w x y z : ℝ} (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (w + x + y + z) ^ 4 ≤ 64 * (w ^ 4 + x ^ 4 + y ^ 4 + z ^ 4) := by
  have h1 : (w + x + y + z) ^ 2 ≤ 4 * (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) := by
    nlinarith [sq_nonneg (w - x), sq_nonneg (w - y), sq_nonneg (w - z), sq_nonneg (x - y),
      sq_nonneg (x - z), sq_nonneg (y - z)]
  have h2 : (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) ^ 2 ≤ 4 * (w ^ 4 + x ^ 4 + y ^ 4 + z ^ 4) := by
    nlinarith [sq_nonneg (w ^ 2 - x ^ 2), sq_nonneg (w ^ 2 - y ^ 2), sq_nonneg (w ^ 2 - z ^ 2),
      sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (x ^ 2 - z ^ 2), sq_nonneg (y ^ 2 - z ^ 2)]
  have h3 : ((w + x + y + z) ^ 2) ^ 2 ≤ (4 * (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  calc (w + x + y + z) ^ 4 = ((w + x + y + z) ^ 2) ^ 2 := by ring
    _ ≤ (4 * (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2)) ^ 2 := h3
    _ = 16 * (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) ^ 2 := by ring
    _ ≤ 16 * (4 * (w ^ 4 + x ^ 4 + y ^ 4 + z ^ 4)) := by linarith
    _ = _ := by ring

theorem final_alg {cE A Y Gm C M ε δ c : ℝ} (hcE : 0 ≤ cE) (hε : 0 < ε) (hδ : 0 < δ)
    (hY : Y ≤ C * ε ^ 2 * ε) (hG : Gm ≤ M * ε) (h1 : cE * δ * (C + M) / 4 ≤ c / 2)
    (h2 : cE * A / (2 * δ) ≤ c / 2) :
    cE * ((ε / δ) / 2 * A + 1 / (4 * (ε / δ)) * (Y / ε + ε * Gm)) ≤ c * ε := by
  have e1 : (ε / δ) / 2 * A = ε * (A / (2 * δ)) := by field_simp
  have e2 : 1 / (4 * (ε / δ)) = δ / (4 * ε) := by field_simp
  have hYe : Y / ε ≤ C * ε ^ 2 := by rw [div_le_iff₀ hε]; linarith
  have hX : Y / ε + ε * Gm ≤ (C + M) * ε ^ 2 := by nlinarith
  have hq : δ / (4 * ε) * (Y / ε + ε * Gm) ≤ ε * (δ * (C + M) / 4) := by
    calc δ / (4 * ε) * (Y / ε + ε * Gm) ≤ δ / (4 * ε) * ((C + M) * ε ^ 2) :=
          mul_le_mul_of_nonneg_left hX (by positivity)
      _ = ε * (δ * (C + M) / 4) := by field_simp
  rw [e1, e2]
  have h2' : cE * (A / (2 * δ)) ≤ c / 2 := by rw [← mul_div_assoc]; exact h2
  have h1' : cE * (δ * (C + M) / 4) ≤ c / 2 := by
    calc cE * (δ * (C + M) / 4) = cE * δ * (C + M) / 4 := by ring
      _ ≤ c / 2 := h1
  calc cE * (ε * (A / (2 * δ)) + δ / (4 * ε) * (Y / ε + ε * Gm))
      ≤ cE * (ε * (A / (2 * δ)) + ε * (δ * (C + M) / 4)) := by gcongr
    _ = ε * (cE * (A / (2 * δ)) + cE * (δ * (C + M) / 4)) := by ring
    _ ≤ ε * (c / 2 + c / 2) := by gcongr
    _ = c * ε := by ring

end Dual

namespace Dual

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem strip_le {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0} {f : ℝ × Ω → ℝ}
    (hf : Integrable f (μT P T)) (hf0 : ∀ q, 0 ≤ f q) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ s ∈ Set.Icc (0 : ℝ) T, ∫ ω, f (s, ω) ∂P ≤ M) (τ ε : ℝ) (hε : 0 ≤ ε) :
    ∫ q in Prod.fst ⁻¹' Set.Icc τ (τ + ε), f q ∂(μT P T) ≤ M * ε := by
  have hS : (Prod.fst ⁻¹' Set.Icc τ (τ + ε) : Set (ℝ × Ω)) = Set.Icc τ (τ + ε) ×ˢ Set.univ := by
    ext; simp
  have hfi : Integrable f (((volume.restrict (Set.Icc (0 : ℝ) T)).restrict
      (Set.Icc τ (τ + ε))).prod (P.restrict Set.univ)) := by
    rw [Measure.prod_restrict]; exact hf.restrict
  have hle : ((volume.restrict (Set.Icc (0 : ℝ) T)).real (Set.Icc τ (τ + ε))) ≤ ε := by
    rw [measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal hε ?_
    rw [Measure.restrict_apply measurableSet_Icc]
    refine (measure_mono Set.inter_subset_left).trans ?_
    rw [Real.volume_Icc]; simp
  calc ∫ q in Prod.fst ⁻¹' Set.Icc τ (τ + ε), f q ∂(μT P T)
      = ∫ q, f q ∂(((volume.restrict (Set.Icc (0 : ℝ) T)).restrict
          (Set.Icc τ (τ + ε))).prod (P.restrict Set.univ)) := by rw [hS, Measure.prod_restrict]
    _ = ∫ s, ∫ ω, f (s, ω) ∂(P.restrict Set.univ) ∂((volume.restrict (Set.Icc (0 : ℝ) T)).restrict
          (Set.Icc τ (τ + ε))) := integral_prod _ hfi
    _ ≤ ∫ s, M ∂((volume.restrict (Set.Icc (0 : ℝ) T)).restrict (Set.Icc τ (τ + ε))) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun s => integral_nonneg fun ω => hf0 _)
          (integrable_const M) ?_
        refine ae_restrict_of_ae ((ae_restrict_mem measurableSet_Icc).mono fun s hs => ?_)
        rw [Measure.restrict_univ]; exact hM s hs
    _ ≤ M * ε := by
        rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
        nlinarith

theorem strip_tendsto (P : Measure Ω) [IsProbabilityMeasure P] (T : ℝ≥0) (τ : ℝ) :
    Tendsto (fun ε => μT P T (Prod.fst ⁻¹' Set.Icc τ (τ + ε))) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝[>] (0 : ℝ)) |>.mono_right
      nhdsWithin_le_nhds)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun ε => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hS : (Prod.fst ⁻¹' Set.Icc τ (τ + ε) : Set (ℝ × Ω)) = Set.Icc τ (τ + ε) ×ˢ Set.univ := by
    ext; simp
  rw [hS, Measure.prod_prod, measure_univ, mul_one, Measure.restrict_apply measurableSet_Icc]
  refine (measure_mono Set.inter_subset_left).trans ?_
  rw [Real.volume_Icc]; simp

end Dual

namespace Dual

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k d : ℕ}

section hyp3
variable {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ}
  {hB : IsStdBrownian P B} {cp : ControlProblem n k d} {y : ℝ≥0 → Ω → Fin n → ℝ}
  {u : ℝ≥0 → Ω → Fin k → ℝ} {D : Set (ℝ≥0 × Ω)} {τ : ℝ≥0} {v0 : Fin k → ℝ}
  {xε y1 y2 : ℝ → ℝ≥0 → Ω → Fin n → ℝ} {p : ℝ≥0 → Ω → Fin n → ℝ}
  {K : Fin d → ℝ≥0 → Ω → Fin n → ℝ} {Pm : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ}
  {Q : Fin d → ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ}

theorem Hyp.brk_int (H : Hyp hB cp y u D τ v0 xε y1 y2 p K Pm Q) (ε : ℝ) (hε : 0 < ε) :
    Integrable (fun q => brkF cp (ts y q) (ts u q) (ts (perturb u D τ ε v0) q) (ts (y1 ε) q)
      (ts (y2 ε) q)) (μT P cp.T) := by
  have h3 := H.h3
  obtain ⟨c1, c2, c3, c4, c5, -, -, -, -⟩ := (cpr : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    Continuous (fun z : Tup n k d => z.2.2.2.2.2.2.2.2))
  have hae : AEStronglyMeasurable (fun q => brkF cp (ts y q) (ts u q)
      (ts (perturb u D τ ε v0) q) (ts (y1 ε) q) (ts (y2 ε) q)) (μT P cp.T) :=
    prog_aesm (prog_of (H.ptup ε hε) (c_brkF h3 c1 c2 c3 c4 c5)) P cp.T
  set R := Rf y u v0 (y1 ε) (y2 ε)
  have hR2 : MemLp R 2 (μT P cp.T) := by
    have := H.mR4 ε hε; rw [cast4] at this; exact this.mono_exponent (by norm_num)
  have hdom : Integrable (fun q => 2 * |cp.l (ts y q) (ts u q)| + |cp.l 0 v0|
      + (2 + 2 * n) * cC h3 * (R q * R q)) (μT P cp.T) :=
    ((H.hc.1.abs.const_mul 2).add (integrable_const _)).add
      ((integrable_mul22 hR2 hR2).const_mul _)
  refine hdom.mono' hae (Eventually.of_forall fun q => ?_)
  have hw : ts (perturb u D τ ε v0) q = ts u q ∨ ts (perturb u D τ ε v0) q = v0 :=
    (perturb_cases u D τ ε v0 q.1.toNNReal q.2).imp id And.left
  exact bnd_brk h3 _ _ _ v0 _ _ (R q) hw ((v0_le_Gf q).trans (Gf_le_Rf q))
    ((yu_le_Gf q).trans (Gf_le_Rf q)) (a_le_Rf q) (b_le_Rf q)

theorem Hyp.Er_bnd (H : Hyp hB cp y u D τ v0 xε y1 y2 p K Pm Q) (ε : ℝ) :
    ∀ᵐ q ∂(μT P cp.T), |ErF cp (ts y q) (ts u q) (ts (perturb u D τ ε v0) q) (ts (y1 ε) q)
      (ts p q) (fun j => ts (K j) q) (ts Pm q) (fun j => ts (Q j) q)| ≤
      (Prod.fst ⁻¹' Set.Icc (τ : ℝ) (τ + ε)).indicator
        (fun q => cE H.h3 * (Pf p K Pm Q q * (‖ts (y1 ε) q‖ * Gf y u v0 q))) q := by
  filter_upwards [ae_mem P cp.T] with q hq
  by_cases hS : q ∈ Prod.fst ⁻¹' Set.Icc (τ : ℝ) (τ + ε)
  · rw [Set.indicator_of_mem hS]
    exact bnd_Er H.h3 _ _ _ _ _ _ _ _ _ _ (yu_le_Gf q) (yw_le_Gf q D τ ε) (p_le_Pf q)
      (K_le_Pf q) (P_le_Pf q) (Q_le_Pf q)
  · rw [Set.indicator_of_notMem hS]
    have hq1 : ((q.1.toNNReal : ℝ≥0) : ℝ) = q.1 := Real.coe_toNNReal _ hq.1
    have hw : ts (perturb u D τ ε v0) q = ts u q := by
      simp only [ts]
      unfold perturb
      rw [if_neg]
      rintro ⟨h1, h2, -⟩
      apply hS
      refine ⟨?_, ?_⟩
      · rw [← hq1]; exact_mod_cast h1
      · rw [← hq1]; exact h2
    rw [hw, ErF_self, abs_zero]

theorem Hyp.Er_int (H : Hyp hB cp y u D τ v0 xε y1 y2 p K Pm Q) (ε : ℝ) (hε : 0 < ε) :
    Integrable (fun q => ErF cp (ts y q) (ts u q) (ts (perturb u D τ ε v0) q) (ts (y1 ε) q)
      (ts p q) (fun j => ts (K j) q) (ts Pm q) (fun j => ts (Q j) q)) (μT P cp.T) := by
  have h3 := H.h3
  obtain ⟨c1, c2, c3, c4, -, c6, c7, c8, c9⟩ := (cpr : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    Continuous (fun z : Tup n k d => z.2.2.2.2.2.2.2.2))
  have hc := c_ErF h3 c1 c2 c3 c4 c6 c7 (c_em c8)
    (continuous_pi fun j => c_em ((continuous_apply j).comp c9))
  have hae : AEStronglyMeasurable (fun q => ErF cp (ts y q) (ts u q) (ts (perturb u D τ ε v0) q)
      (ts (y1 ε) q) (ts p q) (fun j => ts (K j) q) (ts Pm q) (fun j => ts (Q j) q))
      (μT P cp.T) :=
    (prog_aesm (prog_of (H.ptup ε hε) hc) P cp.T).congr
      (Eventually.of_forall fun q => by simp only [ts, tup, em_me, Function.comp_apply])
  have ha4 := memLp_of_momBdd (H.hV.first ε hε).1 P cp.T 4 (by norm_num) (H.hV.mom1 ε hε 4)
  have hG4 := H.mG4
  rw [cast4] at ha4 hG4
  have hdom : Integrable (fun q => cE h3 * (Pf p K Pm Q q * (‖ts (y1 ε) q‖ * Gf y u v0 q)))
      (μT P cp.T) := (integrable_mul22 H.mPf (memLp_mul44 ha4.norm hG4)).const_mul _
  refine hdom.mono' hae ?_
  filter_upwards [H.Er_bnd ε] with q hq
  rw [Real.norm_eq_abs]
  refine hq.trans (Set.indicator_le_self' (fun q _ => ?_) q)
  have := cE_nonneg h3
  have := Pf_nonneg (p := p) (K := K) (Pm := Pm) (Q := Q) q
  have := Gf_ge (y := y) (u := u) (v0 := v0) q
  positivity

theorem Hyp.main_eq (H : Hyp hB cp y u D τ v0 xε y1 y2 p K Pm Q) (ε : ℝ) (hε : 0 < ε)
    (hεT : (τ : ℝ) + ε ≤ cp.T)
    (hMn : Integrable (fun q => MnF cp (ts y q) (ts u q) (ts (perturb u D τ ε v0) q) (ts p q)
      (fun j => ts (K j) q) (ts Pm q)) (μT P cp.T)) :
    ∫ s in Set.Icc (τ : ℝ) (τ + ε), ∫ ω, D.indicator (fun _ => (1 : ℝ)) (s.toNNReal, ω) *
        deltaH cp (y s.toNNReal ω) (u s.toNNReal ω) v0 (p s.toNNReal ω)
          (fun j => K j s.toNNReal ω) (Pm s.toNNReal ω) ∂P =
      ∫ q, MnF cp (ts y q) (ts u q) (ts (perturb u D τ ε v0) q) (ts p q)
        (fun j => ts (K j) q) (ts Pm q) ∂(μT P cp.T) := by
  set S := Set.Icc (τ : ℝ) (τ + ε)
  set g : ℝ → ℝ := fun s => ∫ ω, D.indicator (fun _ => (1 : ℝ)) (s.toNNReal, ω) *
        deltaH cp (y s.toNNReal ω) (u s.toNNReal ω) v0 (p s.toNNReal ω)
          (fun j => K j s.toNNReal ω) (Pm s.toNNReal ω) ∂P with hg
  have hsub : S ⊆ Set.Icc (0 : ℝ) cp.T := fun s hs =>
    ⟨le_trans (NNReal.coe_nonneg τ) hs.1, hs.2.trans hεT⟩
  have hpt : Set.EqOn (fun s => ∫ ω, MnF cp (ts y (s, ω)) (ts u (s, ω))
      (ts (perturb u D τ ε v0) (s, ω)) (ts p (s, ω)) (fun j => ts (K j) (s, ω)) (ts Pm (s, ω)) ∂P)
      (S.indicator g) (Set.Icc (0 : ℝ) cp.T) := by
    intro s hs
    have hs1 : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal _ hs.1
    by_cases hS : s ∈ S
    · rw [Set.indicator_of_mem hS]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      by_cases hD : (s.toNNReal, ω) ∈ D
      · have hw : perturb u D τ ε v0 s.toNNReal ω = v0 := by
          unfold perturb
          rw [if_pos]
          refine ⟨?_, ?_, hD⟩
          · rw [← NNReal.coe_le_coe, hs1]; exact hS.1
          · rw [hs1]; exact hS.2
        simp only [ts]
        rw [hw, MnF_deltaH, Set.indicator_of_mem hD, one_mul]
      · have hw : perturb u D τ ε v0 s.toNNReal ω = u s.toNNReal ω := by
          unfold perturb
          rw [if_neg]
          rintro ⟨-, -, h⟩; exact hD h
        simp only [ts]
        rw [hw, MnF_self, Set.indicator_of_notMem hD, zero_mul]
    · rw [Set.indicator_of_notMem hS]
      refine (integral_congr_ae (g := fun _ => (0 : ℝ))
        (Eventually.of_forall fun ω => ?_)).trans (integral_zero _ _)
      have hw : perturb u D τ ε v0 s.toNNReal ω = u s.toNNReal ω := by
        unfold perturb
        rw [if_neg]
        rintro ⟨h1, h2, -⟩
        apply hS
        refine ⟨?_, ?_⟩
        · rw [← hs1]; exact_mod_cast h1
        · rw [← hs1]; exact h2
      simp only [ts]
      rw [hw, MnF_self]
  rw [integral_prod _ hMn, setIntegral_congr_fun measurableSet_Icc hpt,
    integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_left.mpr hsub]

end hyp3

end Dual

namespace Dual

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k d : ℕ}

theorem int_combo {α : Type*} [MeasurableSpace α] {μ : Measure α} {b i1 i2 e m : α → ℝ}
    (hb : Integrable b μ) (hi1 : Integrable i1 μ) (hi2 : Integrable i2 μ) (he : Integrable e μ)
    (hm : ∀ x, m x = b x + i1 x + 1 / 2 * i2 x - e x) :
    ∫ x, m x ∂μ = ∫ x, b x ∂μ + ∫ x, i1 x ∂μ + 1 / 2 * ∫ x, i2 x ∂μ - ∫ x, e x ∂μ := by
  have h1 : Integrable (fun x => b x + i1 x) μ := hb.add hi1
  have h2 : Integrable (fun x => 1 / 2 * i2 x) μ := hi2.const_mul _
  have h3 : Integrable (fun x => b x + i1 x + 1 / 2 * i2 x) μ := h1.add h2
  rw [integral_congr_ae (Eventually.of_forall hm), integral_sub h3 he, integral_add h1 h2,
    integral_add hb hi1, integral_const_mul]

section hyp4
variable {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ}
  {hB : IsStdBrownian P B} {cp : ControlProblem n k d} {y : ℝ≥0 → Ω → Fin n → ℝ}
  {u : ℝ≥0 → Ω → Fin k → ℝ} {D : Set (ℝ≥0 × Ω)} {τ : ℝ≥0} {v0 : Fin k → ℝ}
  {xε y1 y2 : ℝ → ℝ≥0 → Ω → Fin n → ℝ} {p : ℝ≥0 → Ω → Fin n → ℝ}
  {K : Fin d → ℝ≥0 → Ω → Fin n → ℝ} {Pm : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ}
  {Q : Fin d → ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ}

theorem Hyp.expand (H : Hyp hB cp y u D τ v0 xε y1 y2 p K Pm Q) (ε : ℝ) (hε : 0 < ε)
    (hεT : (τ : ℝ) + ε ≤ cp.T) :
    costLin cp P y u (perturb u D τ ε v0) (y1 ε) (y2 ε)
      - ∫ s in Set.Icc (τ : ℝ) (τ + ε), ∫ ω, D.indicator (fun _ => (1 : ℝ)) (s.toNNReal, ω) *
          deltaH cp (y s.toNNReal ω) (u s.toNNReal ω) v0 (p s.toNNReal ω)
            (fun j => K j s.toNNReal ω) (Pm s.toNNReal ω) ∂P =
      ∫ q, ErF cp (ts y q) (ts u q) (ts (perturb u D τ ε v0) q) (ts (y1 ε) q)
        (ts p q) (fun j => ts (K j) q) (ts Pm q) (fun j => ts (Q j) q) ∂(μT P cp.T) := by
  obtain ⟨hgi, hI1i, hI1⟩ := H.first_dual ε hε
  obtain ⟨hdi, hI2i, hI2⟩ := H.second_dual ε hε
  have hbrk := H.brk_int ε hε
  have hEr := H.Er_int ε hε
  have hkey : ∀ q : ℝ × Ω,
      MnF cp (ts y q) (ts u q) (ts (perturb u D τ ε v0) q) (ts p q) (fun j => ts (K j) q)
        (ts Pm q) =
      brkF cp (ts y q) (ts u q) (ts (perturb u D τ ε v0) q) (ts (y1 ε) q) (ts (y2 ε) q)
        + I1F cp (ts y q) (ts u q) (ts (perturb u D τ ε v0) q) (ts (y1 ε) q) (ts (y2 ε) q)
          (ts p q) (fun j => ts (K j) q)
        + 1 / 2 * I2F cp (ts y q) (ts u q) (ts (perturb u D τ ε v0) q) (ts (y1 ε) q) (ts p q)
          (fun j => ts (K j) q) (ts Pm q) (fun j => ts (Q j) q)
        - ErF cp (ts y q) (ts u q) (ts (perturb u D τ ε v0) q) (ts (y1 ε) q)
          (ts p q) (fun j => ts (K j) q) (ts Pm q) (fun j => ts (Q j) q) := fun q => by
    linarith [key_identity H.h3 (ts y q) (ts u q) (ts (perturb u D τ ε v0) q) (ts (y1 ε) q)
      (ts (y2 ε) q) (ts p q) (fun j => ts (K j) q) (ts Pm q) (fun j => ts (Q j) q)]
  have hsum := (hbrk.add hI1i).add (hI2i.const_mul (1 / 2))
  have hMn := (hsum.sub hEr).congr (Eventually.of_forall fun q => (hkey q).symm)
  have e1 : (∫ ω, ∫ t in Set.Icc (0 : ℝ) cp.T,
      ((cp.l (y t.toNNReal ω) (perturb u D τ ε v0 t.toNNReal ω)
          - cp.l (y t.toNNReal ω) (u t.toNNReal ω))
        + lX cp (y t.toNNReal ω) (u t.toNNReal ω) ⬝ᵥ (y1 ε t.toNNReal ω + y2 ε t.toNNReal ω)
        + (1 / 2 : ℝ) * d2 (fun x => cp.l x (u t.toNNReal ω)) (y t.toNNReal ω)
          (y1 ε t.toNNReal ω)) ∂volume ∂P) =
      ∫ q, brkF cp (ts y q) (ts u q) (ts (perturb u D τ ε v0) q) (ts (y1 ε) q) (ts (y2 ε) q)
        ∂(μT P cp.T) := (integral_prod_symm _ hbrk).symm
  rw [H.main_eq ε hε hεT hMn, int_combo hbrk hI1i hI2i hEr hkey, ← hI1, ← hI2]
  unfold costLin
  rw [e1, integral_add hgi (hdi.const_mul _), integral_const_mul]
  ring

theorem Hyp.G4_int (H : Hyp hB cp y u D τ v0 xε y1 y2 p K Pm Q) :
    Integrable (fun q => Gf y u v0 q ^ 4) (μT P cp.T) :=
  (H.mG4.integrable_norm_pow (by norm_num)).congr (Eventually.of_forall fun q => by
    have h := Gf_ge (y := y) (u := u) (v0 := v0) q
    show ‖Gf y u v0 q‖ ^ 4 = Gf y u v0 q ^ 4
    rw [Real.norm_of_nonneg (by linarith)])

theorem Hyp.y1_int (H : Hyp hB cp y u D τ v0 xε y1 y2 p K Pm Q) (ε : ℝ) (hε : 0 < ε) :
    Integrable (fun q => ‖ts (y1 ε) q‖ ^ 4) (μT P cp.T) :=
  (memLp_of_momBdd (H.hV.first ε hε).1 P cp.T 4 (by norm_num)
    (H.hV.mom1 ε hε 4)).integrable_norm_pow (by norm_num)

theorem Hyp.G4_bound (H : Hyp hB cp y u D τ v0 xε y1 y2 p K Pm Q) :
    ∃ M, 0 ≤ M ∧ ∀ s ∈ Set.Icc (0 : ℝ) cp.T, ∫ ω, Gf y u v0 (s, ω) ^ 4 ∂P ≤ M := by
  obtain ⟨My, hMy0, hMy⟩ := momBdd_real H.hy.1 4 (state_allMom hB H.h3 H.hu H.hy 4)
  obtain ⟨Mu, hMu0, hMu⟩ := momBdd_real H.hu.1 4 (H.hu.2.2 4 (by norm_num))
  refine ⟨64 * (1 + My + Mu + ‖v0‖ ^ 4), by positivity, fun s hs => ?_⟩
  have hsT : s.toNNReal ≤ cp.T := Real.toNNReal_le_iff_le_coe.mpr hs.2
  have hyi : Integrable (fun ω => ‖y s.toNNReal ω‖ ^ 4) P :=
    (memLp_at H.hy.1 4 (by norm_num) (state_allMom hB H.h3 H.hu H.hy 4) hsT).integrable_norm_pow
      (by norm_num)
  have hui : Integrable (fun ω => ‖u s.toNNReal ω‖ ^ 4) P :=
    (memLp_at H.hu.1 4 (by norm_num) (H.hu.2.2 4 (by norm_num)) hsT).integrable_norm_pow
      (by norm_num)
  have hint : Integrable (fun ω => 64 * (1 + ‖y s.toNNReal ω‖ ^ 4 + ‖u s.toNNReal ω‖ ^ 4
      + ‖v0‖ ^ 4)) P :=
    ((((integrable_const 1).add hyi).add hui).add (integrable_const _)).const_mul 64
  refine (integral_mono_of_nonneg (Eventually.of_forall fun ω => by positivity) hint
    (Eventually.of_forall fun ω => ?_)).trans ?_
  · have := pow4_sum zero_le_one (norm_nonneg (y s.toNNReal ω)) (norm_nonneg (u s.toNNReal ω))
      (norm_nonneg v0)
    simpa [Gf, ts] using this
  · have i1 : Integrable (fun ω => (1 : ℝ) + ‖y s.toNNReal ω‖ ^ 4) P :=
      (integrable_const 1).add hyi
    have i2 : Integrable (fun ω => (1 : ℝ) + ‖y s.toNNReal ω‖ ^ 4 + ‖u s.toNNReal ω‖ ^ 4) P :=
      i1.add hui
    rw [integral_const_mul, integral_add i2 (integrable_const _), integral_add i1 hui,
      integral_add (integrable_const 1) hyi]
    have e1 : ∫ ω, (1 : ℝ) ∂P = 1 := by simp
    have e2 : ∫ ω, ‖v0‖ ^ 4 ∂P = ‖v0‖ ^ 4 := by simp
    rw [e1, e2]
    nlinarith [hMy s.toNNReal hsT, hMu s.toNNReal hsT]

theorem Hyp.Er_est (H : Hyp hB cp y u D τ v0 xε y1 y2 p K Pm Q) (ε : ℝ) (hε : 0 < ε) (t : ℝ)
    (ht : 0 < t) :
    |∫ q, ErF cp (ts y q) (ts u q) (ts (perturb u D τ ε v0) q) (ts (y1 ε) q)
        (ts p q) (fun j => ts (K j) q) (ts Pm q) (fun j => ts (Q j) q) ∂(μT P cp.T)| ≤
      cE H.h3 * (t / 2 * ∫ q in Prod.fst ⁻¹' Set.Icc (τ : ℝ) (τ + ε), Pf p K Pm Q q ^ 2
          ∂(μT P cp.T)
        + 1 / (4 * t) * ((∫ q in Prod.fst ⁻¹' Set.Icc (τ : ℝ) (τ + ε), ‖ts (y1 ε) q‖ ^ 4
            ∂(μT P cp.T)) / ε
          + ε * ∫ q in Prod.fst ⁻¹' Set.Icc (τ : ℝ) (τ + ε), Gf y u v0 q ^ 4 ∂(μT P cp.T))) := by
  have hSm : MeasurableSet (Prod.fst ⁻¹' Set.Icc (τ : ℝ) (τ + ε) : Set (ℝ × Ω)) :=
    measurable_fst measurableSet_Icc
  have hP2 : Integrable (fun q => Pf p K Pm Q q ^ 2) (μT P cp.T) := H.mPf.integrable_sq
  have hA4 := H.y1_int ε hε
  have hG4 := H.G4_int
  have hF : Integrable (fun q => cE H.h3 * (t / 2 * Pf p K Pm Q q ^ 2
      + 1 / (4 * t) * (‖ts (y1 ε) q‖ ^ 4 / ε + ε * Gf y u v0 q ^ 4))) (μT P cp.T) :=
    ((hP2.const_mul _).add (((hA4.div_const ε).add (hG4.const_mul ε)).const_mul _)).const_mul _
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hF.indicator hSm) ?_).trans_eq ?_
  · filter_upwards [H.Er_bnd ε] with q hq
    rw [Real.norm_eq_abs]
    refine hq.trans ?_
    by_cases hS : q ∈ Prod.fst ⁻¹' Set.Icc (τ : ℝ) (τ + ε)
    · rw [Set.indicator_of_mem hS, Set.indicator_of_mem hS]
      exact mul_le_mul_of_nonneg_left (amgm3 (Pf_nonneg q) (norm_nonneg _)
        (by linarith [Gf_ge (y := y) (u := u) (v0 := v0) q]) ht hε) (cE_nonneg _)
    · rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem hS]
  · have j1 : Integrable (fun q => t / 2 * Pf p K Pm Q q ^ 2) (μT P cp.T) := hP2.const_mul _
    have j2 : Integrable (fun q => ‖ts (y1 ε) q‖ ^ 4 / ε) (μT P cp.T) := hA4.div_const ε
    have j3 : Integrable (fun q => ε * Gf y u v0 q ^ 4) (μT P cp.T) := hG4.const_mul ε
    have j23 : Integrable (fun q => ‖ts (y1 ε) q‖ ^ 4 / ε + ε * Gf y u v0 q ^ 4) (μT P cp.T) :=
      j2.add j3
    have j4 : Integrable (fun q => 1 / (4 * t) * (‖ts (y1 ε) q‖ ^ 4 / ε + ε * Gf y u v0 q ^ 4))
      (μT P cp.T) := j23.const_mul _
    rw [integral_indicator hSm, integral_const_mul, integral_add j1.integrableOn j4.integrableOn,
      integral_const_mul, integral_const_mul, integral_add j2.integrableOn j3.integrableOn,
      integral_div, integral_const_mul]

end hyp4

end Dual

theorem costLin_expansion (hB : IsStdBrownian P B) (h3 : Assumption3 cp)
    (hu : IsAdmissible cp (brownianFiltration hB) P u)
    (hy : SolvesState cp (brownianFiltration hB) P B u y) (hc : CostIntegrable cp P y u)
    (hv0 : v0 ∈ cp.U) (hD : ProgSet (brownianFiltration hB) D) (τ : ℝ≥0) (hτ : τ < cp.T)
    {xε y1 y2 : ℝ → ℝ≥0 → Ω → Fin n → ℝ}
    (hV : VarData cp (brownianFiltration hB) P B y u D τ v0 xε y1 y2)
    {p : ℝ≥0 → Ω → Fin n → ℝ} {K : Fin d → ℝ≥0 → Ω → Fin n → ℝ}
    {Pm : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ} {Q : Fin d → ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ}
    (h1 : SolvesFirstAdjoint cp (brownianFiltration hB) P B y u p K)
    (h2 : SolvesSecondAdjoint cp (brownianFiltration hB) P B y u p K Pm Q)
    (hsym : ∀ t ≤ cp.T, ∀ ω, (Pm t ω).IsSymm) :
    (fun ε => costLin cp P y u (perturb u D τ ε v0) (y1 ε) (y2 ε)
      - ∫ s in Set.Icc (τ : ℝ) (τ + ε), ∫ ω, D.indicator (fun _ => (1 : ℝ)) (s.toNNReal, ω) *
          deltaH cp (y s.toNNReal ω) (u s.toNNReal ω) v0 (p s.toNNReal ω)
            (fun j => K j s.toNNReal ω) (Pm s.toNNReal ω) ∂P) =o[𝓝[>] 0] (fun ε => ε) := by
  have H : Dual.Hyp hB cp y u D τ v0 xε y1 y2 p K Pm Q := ⟨h3, hu, hy, hc, hv0, hD, hτ, hV, h1, h2⟩
  obtain ⟨C₂, hC₂⟩ := hV.bd 2
  obtain ⟨M, hM0, hM⟩ := H.G4_bound
  rw [isLittleO_iff]
  intro c hc
  have hcE := Dual.cE_nonneg h3
  set L := Dual.cE h3 + 1 with hL
  have hL0 : 0 < L := by linarith
  set C := |C₂| with hC
  have hC0 : 0 ≤ C := abs_nonneg _
  have hCM : 0 ≤ C + M := by linarith
  set δ := 2 * c / (L * (C + M + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hA := (H.mPf.integrable_sq).tendsto_setIntegral_nhds_zero (Dual.strip_tendsto P cp.T τ)
  have hA' := hA (Iic_mem_nhds (show (0 : ℝ) < c * δ / L by positivity))
  have hev := Ioo_mem_nhdsGT (show (0 : ℝ) < min 1 ((cp.T : ℝ) - τ) from
    lt_min one_pos (sub_pos.mpr (by exact_mod_cast hτ)))
  filter_upwards [hev, hA'] with ε hε hAε
  simp only [Set.mem_preimage, Set.mem_Iic] at hAε
  have hε0 : 0 < ε := hε.1
  have hε1 : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
  have hεT : (τ : ℝ) + ε ≤ cp.T := by
    have := hε.2.trans_le (min_le_right _ _); linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε0, H.expand ε hε0 hεT]
  refine (H.Er_est ε hε0 (ε / δ) (div_pos hε0 hδ0)).trans ?_
  have hY := Dual.strip_le (H.y1_int ε hε0) (fun q => by positivity) (M := C * ε ^ 2)
    (by positivity) (fun s hs => by
      have := (hC₂ ε hε0 hε1 s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)).1
      norm_num at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) τ ε hε0.le
  have hG := Dual.strip_le H.G4_int (fun q => by
    have := Dual.Gf_ge (y := y) (u := u) (v0 := v0) q; positivity) hM0 hM τ ε hε0.le
  have hA0 : 0 ≤ ∫ q in Prod.fst ⁻¹' Set.Icc (τ : ℝ) (τ + ε), Dual.Pf p K Pm Q q ^ 2
      ∂(Dual.μT P cp.T) :=
    setIntegral_nonneg (measurable_fst measurableSet_Icc) fun q _ => sq_nonneg _
  refine Dual.final_alg hcE hε0 hδ0 hY hG ?_ ?_
  · have hδL : δ * (L * (C + M + 1)) = 2 * c := div_mul_cancel₀ _ (by positivity)
    have h1' : Dual.cE h3 * δ * (C + M) ≤ L * δ * (C + M + 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hδ0.le) (by linarith) hCM
        (by positivity)
    have h2' : L * δ * (C + M + 1) = 2 * c := by rw [← hδL]; ring
    linarith
  · rw [div_le_iff₀ (by positivity)]
    have e1 : Dual.cE h3 * _ ≤ L * _ := mul_le_mul_of_nonneg_right (by linarith) hA0
    have e2 := mul_le_mul_of_nonneg_left hAε hL0.le
    have e3 : L * (c * δ / L) = c * δ := by field_simp
    nlinarith

end Peng1990.SMP
end

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {cp : Peng1990.SMP.ControlProblem n k d} {y : ℝ≥0 → Ω → Fin n → ℝ}
  {u : ℝ≥0 → Ω → Fin k → ℝ} {D : Set (ℝ≥0 × Ω)} {v0 : Fin k → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B)
  (h3 : Peng1990.SMP.Assumption3 cp) (hu : Peng1990.SMP.IsAdmissible cp (Peng1990.SMP.brownianFiltration hB) P u)
  (hy : Peng1990.SMP.SolvesState cp (Peng1990.SMP.brownianFiltration hB) P B u y)
  (hc : Peng1990.SMP.CostIntegrable cp P y u) (hv0 : v0 ∈ cp.U)
  (hD : Peng1990.SMP.ProgSet (Peng1990.SMP.brownianFiltration hB) D) (τ : ℝ≥0) (hτ : τ < cp.T)
  {xε y1 y2 : ℝ → ℝ≥0 → Ω → Fin n → ℝ}
  (hV : Peng1990.SMP.VarData cp (Peng1990.SMP.brownianFiltration hB) P B y u D τ v0 xε y1 y2) {p : ℝ≥0 → Ω → Fin n → ℝ}
  {K : Fin d → ℝ≥0 → Ω → Fin n → ℝ} {Pm : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ}
  {Q : Fin d → ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ}
  (h1 : Peng1990.SMP.SolvesFirstAdjoint cp (Peng1990.SMP.brownianFiltration hB) P B y u p K)
  (h2 : Peng1990.SMP.SolvesSecondAdjoint cp (Peng1990.SMP.brownianFiltration hB) P B y u p K Pm Q)
  (hsym : ∀ t ≤ cp.T, ∀ (ω : Ω), (Pm t ω).IsSymm) :
    (fun ε => costLin cp P y u (perturb u D τ ε v0) (y1 ε) (y2 ε)
      - ∫ s in Set.Icc (τ : ℝ) (τ + ε), ∫ ω, D.indicator (fun _ => (1 : ℝ)) (s.toNNReal, ω) *
          deltaH cp (y s.toNNReal ω) (u s.toNNReal ω) v0 (p s.toNNReal ω)
            (fun j => K j s.toNNReal ω) (Pm s.toNNReal ω) ∂P) =o[𝓝[>] 0] (fun ε => ε) := by
  apply Peng1990.SMP.costLin_expansion <;> assumption

