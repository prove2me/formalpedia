-- Prove2me | Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
-- name    : RequestProject_MainSpectral
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T19:00:16.172179+00:00
-- url     : https://prove2.me/theorems/ba0c1e36-06fd-5262-8579-1a20ac064d57
-- title:
--   Main Spectral
-- statement:
--   Definitions and structural lemmas for Main Spectral, from Quanyu Tang and Zuoqin Wang (QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version; see pinned Apache-2.0 LICENSE and README.md)'s pinned Strict Dirichlet Pólya inequality for bounded simply connected planar domains development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_a4.hex_db.Thm_DiskNice_add
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_99.hex_e4.Thm_P2M_enorm_sq_eq_ofReal__b0c36de69ca4
public import Theorems.hex_02.hex_2a.Thm_dirichletEnergy_pullback_le
public import Theorems.hex_52.hex_bc.Thm_enorm_sq_eq_ofReal
public import Theorems.hex_92.hex_18.Thm_lintegral_image_holomorphic
public import Theorems.hex_14.hex_86.Thm_norm_clm_sq
public import Theorems.hex_7f.hex_f2.Thm_poincare_inequality
public import Theorems.hex_18.hex_d4.Thm_pullbackLin_apply
public import Theorems.hex_18.hex_29.Thm_pullback_test

set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
end
section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
end
section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
def gramE {j : ℕ} (ψ : Fin j → ℂ → ℝ) (i l : Fin j) : ℝ :=
  ∫ x in ball (0 : ℂ) 1, gradInner (fderiv ℝ (ψ i) x) (fderiv ℝ (ψ l) x)
def gramM (a : ℂ → ℝ) {j : ℕ} (ψ : Fin j → ℂ → ℝ) (i l : Fin j) : ℝ :=
  ∫ x in ball (0 : ℂ) 1, a x ^ 2 * ψ i x * ψ l x
def gramConst (A : ℝ) : ℝ :=
  √(volume.real (ball (0 : ℂ) 1)) * √greenL2Const * (√(2 * A ^ 2 + 2) + A) +
    (A * √(volume.real (ball (0 : ℂ) 1)) * √greenL2Const) ^ 2 * (√(2 * A ^ 2 + 2) + A)
end
section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
open Classical in
/-- Extension by zero of a function on the closed disk. -/
def extDisk (φ : closedBall (0 : ℂ) 1 → ℝ) (z : ℂ) : ℝ :=
  if hz : z ∈ closedBall (0 : ℂ) 1 then φ ⟨z, hz⟩ else 0
lemma extDisk_continuousOn (φ : BoundedContinuousFunction (closedBall (0 : ℂ) 1) ℝ) :
    ContinuousOn (extDisk φ) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (closedBall (0 : ℂ) 1).domRestrict (extDisk φ) = φ := by
    funext x
    change extDisk φ x = φ x
    simp [extDisk, x.2]
  rw [this]; exact φ.continuous
lemma abs_extDisk_le (φ : BoundedContinuousFunction (closedBall (0 : ℂ) 1) ℝ) (z : ℂ) :
    |extDisk φ z| ≤ ‖φ‖ := by
  unfold extDisk
  split_ifs with hz
  · simpa using φ.norm_coe_le_norm ⟨z, hz⟩
  · simp
lemma memLp_weight_extDisk (ha : Measurable a) (hA : ∀ η ∈ ball (0 : ℂ) 1, |a η| ≤ A)
    (φ : BoundedContinuousFunction (closedBall (0 : ℂ) 1) ℝ) :
    MemLp (fun z => a z * extDisk φ z) 2 (volume.restrict (ball (0 : ℂ) 1)) := by
  haveI : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) 1)) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  refine MemLp.of_bound (ha.aestronglyMeasurable.mul (((extDisk_continuousOn φ).mono
    ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)) (A * ‖φ‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hA z hz) (abs_extDisk_le φ z) (abs_nonneg _)
    ((abs_nonneg _).trans (hA z hz))
def weightMapLin (ha : Measurable a) (hA : ∀ η ∈ ball (0 : ℂ) 1, |a η| ≤ A) :
    BoundedContinuousFunction (closedBall (0 : ℂ) 1) ℝ →ₗ[ℝ] Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1)) where
  toFun φ := (memLp_weight_extDisk ha hA φ).toLp _
  map_add' φ ψ := by
    rw [← MemLp.toLp_add]
    congr 1; funext z; simp only [Pi.add_apply, extDisk]; split_ifs <;> simp [mul_add]
  map_smul' c φ := by
    rw [← MemLp.toLp_const_smul]
    congr 1; funext z; simp only [Pi.smul_apply, extDisk, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp; ring
end
section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
variable {R0 : ℝ} {G : ℂ → ℂ}
end
section
open MeasureTheory Set Real Metric Filter Topology
end
section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
end
section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
def qform {m : ℕ} (A : Fin m → Fin m → ℂ) (c : Fin m → ℂ) : ℝ :=
  (∑ i, ∑ j, conj (c i) * A i j * c j).re
def bdMat {m : ℕ} (h d : Fin m → ℝ → ℂ) (C : ℝ) : Fin m → Fin m → ℂ := fun i j =>
  ∫ θ in (0 : ℝ)..(2 * π), (-(conj (h i θ) * d j θ) - C * (conj (h i θ) * h j θ))
def trc (F g : ℂ → ℂ) (r θ : ℝ) : ℂ := g (F (r * exp (θ * I)))
def bdDer (F g : ℂ → ℂ) (r θ : ℝ) : ℂ :=
  fderiv ℝ g (F (r * exp (θ * I))) (-I * dAng F r θ) -
    I * fderiv ℝ g (F (r * exp (θ * I))) (dAng F r θ)
end
section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
end
section
open MeasureTheory Set Metric Filter Topology
end
section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
end
section
open MeasureTheory Set Real Metric
end
section
open MeasureTheory Set Real Metric
end
section
open MeasureTheory Real Metric
end
section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable {G : ℂ → ℂ} (k : ℝ)
end
section
open MeasureTheory Set Real Metric
end
section
open MeasureTheory Real
end
end
noncomputable section
namespace DirichletBridge
open MeasureTheory Set Real
def countingSet (eig : ℕ → ℝ) (E : ℝ) : Set ℕ := {j | 1 ≤ j ∧ eig j ≤ E}
def count (eig : ℕ → ℝ) (E : ℝ) : ℕ := (countingSet eig E).ncard
def variationalEigenvalue (Ω : Set ℂ) (j : ℕ) : ℝ :=
  (dirichletEigenvalue Ω j).toReal
def variationalCountingFunction (Ω : Set ℂ) (E : ℝ) : ℕ :=
  count (variationalEigenvalue Ω) E
end DirichletBridge
noncomputable section
namespace DirichletBridge
open MeasureTheory Set Topology
open scoped InnerProductSpace
abbrev RealL2 := Lp ℝ 2 (volume : Measure ℂ)
abbrev JetL2 := PiLp 2 (fun _ : Fin 3 => RealL2)
abbrev SmoothCore (Ω : Set ℂ) := testFunctions Ω
lemma core_memLp (Ω : Set ℂ) (u : SmoothCore Ω) :
    MemLp (u : ℂ → ℝ) 2 volume :=
  u.property.1.continuous.memLp_of_hasCompactSupport u.property.2.1
lemma core_deriv_continuous (Ω : Set ℂ) (u : SmoothCore Ω) (v : ℂ) :
    Continuous (fun z => fderiv ℝ (u : ℂ → ℝ) z v) :=
  (u.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
lemma core_deriv_hasCompactSupport (Ω : Set ℂ) (u : SmoothCore Ω) (v : ℂ) :
    HasCompactSupport (fun z => fderiv ℝ (u : ℂ → ℝ) z v) :=
  (u.property.2.1.fderiv (𝕜 := ℝ)).comp_left
    (g := fun T : ℂ →L[ℝ] ℝ => T v) (by simp)
lemma core_deriv_memLp (Ω : Set ℂ) (u : SmoothCore Ω) (v : ℂ) :
    MemLp (fun z => fderiv ℝ (u : ℂ → ℝ) z v) 2 volume :=
  (core_deriv_continuous Ω u v).memLp_of_hasCompactSupport
    (core_deriv_hasCompactSupport Ω u v)
def coreValue (Ω : Set ℂ) : SmoothCore Ω →ₗ[ℝ] RealL2 where
  toFun u := (core_memLp Ω u).toLp (u : ℂ → ℝ)
  map_add' u w := by
    exact MemLp.toLp_add (core_memLp Ω u) (core_memLp Ω w)
  map_smul' c u := by
    exact MemLp.toLp_const_smul c (core_memLp Ω u)
def coreDeriv (Ω : Set ℂ) (v : ℂ) : SmoothCore Ω →ₗ[ℝ] RealL2 where
  toFun u := (core_deriv_memLp Ω u v).toLp _
  map_add' u w := by
    apply Lp.ext
    filter_upwards [(core_deriv_memLp Ω (u + w) v).coeFn_toLp,
      Lp.coeFn_add ((core_deriv_memLp Ω u v).toLp _)
        ((core_deriv_memLp Ω w v).toLp _),
      (core_deriv_memLp Ω u v).coeFn_toLp,
      (core_deriv_memLp Ω w v).coeFn_toLp] with z huw hadd hu hw
    rw [huw, hadd]
    simp only [Pi.add_apply]
    rw [hu, hw]
    change fderiv ℝ ((u : ℂ → ℝ) + (w : ℂ → ℝ)) z v = _
    rw [fderiv_add (u.property.1.differentiable (by simp) z)
      (w.property.1.differentiable (by simp) z)]
    rfl
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(core_deriv_memLp Ω (c • u) v).coeFn_toLp,
      Lp.coeFn_smul c ((core_deriv_memLp Ω u v).toLp _),
      (core_deriv_memLp Ω u v).coeFn_toLp] with z hcu hsmul hu
    simp only [RingHom.id_apply]
    rw [hcu, hsmul]
    simp only [Pi.smul_apply]
    rw [hu]
    change fderiv ℝ (c • (u : ℂ → ℝ)) z v = _
    rw [fderiv_const_smul (u.property.1.differentiable (by simp) z) c]
    rfl
def coreJet (Ω : Set ℂ) : SmoothCore Ω →ₗ[ℝ] JetL2 where
  toFun u := WithLp.toLp 2 ![coreValue Ω u, coreDeriv Ω 1 u, coreDeriv Ω Complex.I u]
  map_add' u w := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [map_add]
  map_smul' c u := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [map_smul]
def H01Subspace (Ω : Set ℂ) : Submodule ℝ JetL2 :=
  (coreJet Ω).range.topologicalClosure
abbrev H01 (Ω : Set ℂ) := H01Subspace Ω
instance (Ω : Set ℂ) : CompleteSpace (H01 Ω) :=
  inferInstanceAs (CompleteSpace (coreJet Ω).range.topologicalClosure)
def coreToH01 (Ω : Set ℂ) : SmoothCore Ω →ₗ[ℝ] H01 Ω :=
  (coreJet Ω).codRestrict (H01Subspace Ω)
    (fun u => (coreJet Ω).range.le_topologicalClosure ⟨u, rfl⟩)
lemma coreToH01_dense (Ω : Set ℂ) : DenseRange (coreToH01 Ω) := by
  intro u
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hu : (u : JetL2) ∈ closure ((coreJet Ω).range : Set JetL2) := u.property
  obtain ⟨x, hx, hdist⟩ := Metric.mem_closure_iff.1 hu ε hε
  obtain ⟨w, rfl⟩ := hx
  exact ⟨coreToH01 Ω w, ⟨w, rfl⟩, hdist⟩
def value (Ω : Set ℂ) : H01 Ω →L[ℝ] RealL2 :=
  (PiLp.proj 2 (fun _ : Fin 3 => RealL2) 0).comp (H01Subspace Ω).subtypeL
def direction (i : Fin 2) : ℂ := ![1, Complex.I] i
def gradient (Ω : Set ℂ) (i : Fin 2) : H01 Ω →L[ℝ] RealL2 :=
  (PiLp.proj 2 (fun _ : Fin 3 => RealL2) i.succ).comp (H01Subspace Ω).subtypeL
@[simp] lemma value_coreToH01 (Ω : Set ℂ) (u : SmoothCore Ω) :
    value Ω (coreToH01 Ω u) = coreValue Ω u := rfl
@[simp] lemma gradient_coreToH01 (Ω : Set ℂ) (i : Fin 2) (u : SmoothCore Ω) :
    gradient Ω i (coreToH01 Ω u) = coreDeriv Ω (direction i) u := by
  fin_cases i <;> rfl
lemma inner_realL2 (f g : RealL2) :
    ⟪f, g⟫_ℝ = ∫ z, f z * g z := by
  rw [L2.inner_def]
  simp [mul_comm]
def weakTestFunctional (i : Fin 2) (φ : SmoothCore Set.univ) : JetL2 →L[ℝ] ℝ :=
  (innerSL ℝ (coreValue Set.univ φ)).comp
      (PiLp.proj 2 (fun _ : Fin 3 => RealL2) i.succ) +
    (innerSL ℝ (coreDeriv Set.univ (direction i) φ)).comp
      (PiLp.proj 2 (fun _ : Fin 3 => RealL2) 0)
abbrev DomainL2 (Ω : Set ℂ) := Lp ℝ 2 (volume.restrict Ω)
def restrictL2Linear (Ω : Set ℂ) : RealL2 →ₗ[ℝ] DomainL2 Ω where
  toFun f := ((Lp.memLp f).restrict Ω).toLp (f : ℂ → ℝ)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [((Lp.memLp (f + g)).restrict Ω).coeFn_toLp,
      Lp.coeFn_add (((Lp.memLp f).restrict Ω).toLp _)
        (((Lp.memLp g).restrict Ω).toLp _),
      ((Lp.memLp f).restrict Ω).coeFn_toLp,
      ((Lp.memLp g).restrict Ω).coeFn_toLp,
      ae_restrict_of_ae (Lp.coeFn_add f g)] with z hfg hadd hf hg hsum
    rw [hfg, hadd, hsum]
    simp only [Pi.add_apply, hf, hg]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [((Lp.memLp (c • f)).restrict Ω).coeFn_toLp,
      Lp.coeFn_smul c (((Lp.memLp f).restrict Ω).toLp _),
      ((Lp.memLp f).restrict Ω).coeFn_toLp,
      ae_restrict_of_ae (Lp.coeFn_smul c f)] with z hcf hsmul hf hscalar
    simp only [RingHom.id_apply]
    rw [hcf, hsmul, hscalar]
    simp only [Pi.smul_apply, hf]
lemma restrictL2Linear_norm_le (Ω : Set ℂ) (f : RealL2) :
    ‖restrictL2Linear Ω f‖ ≤ ‖f‖ := by
  change ‖((Lp.memLp f).restrict Ω).toLp (f : ℂ → ℝ)‖ ≤ ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_mono_measure (f : ℂ → ℝ) Measure.restrict_le_self)
def restrictL2 (Ω : Set ℂ) : RealL2 →L[ℝ] DomainL2 Ω :=
  (restrictL2Linear Ω).mkContinuous 1 (by
    intro f
    simpa using restrictL2Linear_norm_le Ω f)
lemma restrictL2_coeFn (Ω : Set ℂ) (f : RealL2) :
    (restrictL2 Ω f : ℂ → ℝ) =ᵐ[volume.restrict Ω] f :=
  ((Lp.memLp f).restrict Ω).coeFn_toLp
lemma core_zero_outside (Ω : Set ℂ) (u : SmoothCore Ω) {z : ℂ} (hz : z ∉ Ω) :
    (u : ℂ → ℝ) z = 0 := by
  by_contra h
  exact hz (u.property.2.2 (subset_closure h))
lemma restrictL2_compl_coreValue_zero (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (u : SmoothCore Ω) : restrictL2 Ωᶜ (coreValue Ω u) = 0 := by
  apply (Lp.eq_zero_iff_ae_eq_zero).2
  filter_upwards [restrictL2_coeFn Ωᶜ (coreValue Ω u),
    ae_restrict_of_ae (core_memLp Ω u).coeFn_toLp,
    ae_restrict_mem hΩ.compl] with z hrestrict hcore hz
  rw [hrestrict]
  change (core_memLp Ω u).toLp _ z = 0
  rw [hcore]
  exact core_zero_outside Ω u hz
lemma restrictL2_compl_value_zero (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (u : H01 Ω) : restrictL2 Ωᶜ (value Ω u) = 0 := by
  let F : JetL2 →L[ℝ] DomainL2 Ωᶜ :=
    (restrictL2 Ωᶜ).comp (PiLp.proj 2 (fun _ : Fin 3 => RealL2) 0)
  have hcore : (coreJet Ω).range ≤ F.ker := by
    rintro x ⟨w, rfl⟩
    exact restrictL2_compl_coreValue_zero Ω hΩ w
  exact (coreJet Ω).range.topologicalClosure_minimal hcore F.isClosed_ker u.property
def inclusion (Ω : Set ℂ) : H01 Ω →L[ℝ] DomainL2 Ω :=
  (restrictL2 Ω).comp (value Ω)
lemma norm_coreValue_sq (Ω : Set ℂ) (u : SmoothCore Ω) :
    ‖coreValue Ω u‖ ^ 2 = ∫ z, (u : ℂ → ℝ) z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_realL2]
  apply integral_congr_ae
  filter_upwards [(core_memLp Ω u).coeFn_toLp] with z hz
  change (core_memLp Ω u).toLp _ z * (core_memLp Ω u).toLp _ z = (u : ℂ → ℝ) z ^ 2
  rw [hz, pow_two]
lemma norm_coreDeriv_sq (Ω : Set ℂ) (v : ℂ) (u : SmoothCore Ω) :
    ‖coreDeriv Ω v u‖ ^ 2 = ∫ z, (fderiv ℝ (u : ℂ → ℝ) z v) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_realL2]
  apply integral_congr_ae
  filter_upwards [(core_deriv_memLp Ω u v).coeFn_toLp] with z hz
  change (core_deriv_memLp Ω u v).toLp _ z *
    (core_deriv_memLp Ω u v).toLp _ z = (fderiv ℝ (u : ℂ → ℝ) z v) ^ 2
  rw [hz, pow_two]
lemma l2NormSq_core (Ω : Set ℂ) (u : SmoothCore Ω) :
    l2NormSq (u : ℂ → ℝ) = ENNReal.ofReal (‖coreValue Ω u‖ ^ 2) := by
  unfold l2NormSq
  simp_rw [enorm_sq_eq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal (core_memLp Ω u).integrable_sq
    (Filter.Eventually.of_forall fun z => sq_nonneg ((u : ℂ → ℝ) z)), norm_coreValue_sq]
lemma dirichletEnergy_core (Ω : Set ℂ) (u : SmoothCore Ω) :
    dirichletEnergy (u : ℂ → ℝ) =
      ENNReal.ofReal (‖coreDeriv Ω 1 u‖ ^ 2 + ‖coreDeriv Ω Complex.I u‖ ^ 2) := by
  unfold dirichletEnergy
  simp_rw [enorm_sq_eq_ofReal', norm_clm_sq]
  have h1 := (core_deriv_memLp Ω u 1).integrable_sq
  have hI := (core_deriv_memLp Ω u Complex.I).integrable_sq
  have hi : Integrable (fun z => fderiv ℝ (u : ℂ → ℝ) z 1 ^ 2 +
      fderiv ℝ (u : ℂ → ℝ) z Complex.I ^ 2) volume := h1.add hI
  have hsplit : (∫ z, fderiv ℝ (u : ℂ → ℝ) z 1 ^ 2 +
      fderiv ℝ (u : ℂ → ℝ) z Complex.I ^ 2) =
      (∫ z, fderiv ℝ (u : ℂ → ℝ) z 1 ^ 2) +
      ∫ z, fderiv ℝ (u : ℂ → ℝ) z Complex.I ^ 2 := integral_add h1 hI
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun z => add_nonneg (sq_nonneg _) (sq_nonneg _)),
    hsplit, norm_coreDeriv_sq, norm_coreDeriv_sq]
lemma poincare_core (Ω : Set ℂ) (hΩ : Bornology.IsBounded Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SmoothCore Ω,
      ‖coreValue Ω u‖ ^ 2 ≤ C *
        (‖coreDeriv Ω 1 u‖ ^ 2 + ‖coreDeriv Ω Complex.I u‖ ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := poincare_inequality Ω hΩ
  refine ⟨C, hC, fun u => ?_⟩
  have h := hbound (u : ℂ → ℝ) u.property
  rw [l2NormSq_core Ω u, dirichletEnergy_core Ω u] at h
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
def energy (Ω : Set ℂ) (u : H01 Ω) : ℝ :=
  ‖gradient Ω 0 u‖ ^ 2 + ‖gradient Ω 1 u‖ ^ 2
lemma norm_H01_sq (Ω : Set ℂ) (u : H01 Ω) :
    ‖u‖ ^ 2 = ‖value Ω u‖ ^ 2 + energy Ω u := by
  change ‖(u : JetL2)‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_succ, value, gradient, energy]
lemma poincare_H01 (Ω : Set ℂ) (hΩ : Bornology.IsBounded Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H01 Ω, ‖value Ω u‖ ^ 2 ≤ C * energy Ω u := by
  obtain ⟨C, hC, hbound⟩ := poincare_core Ω hΩ
  refine ⟨C, hC, fun u => ?_⟩
  let S : Set JetL2 := {x | ‖x 0‖ ^ 2 ≤ C * (‖x 1‖ ^ 2 + ‖x 2‖ ^ 2)}
  have h0 : Continuous (fun x : JetL2 => ‖x 0‖ ^ 2) :=
    ((PiLp.proj 2 (fun _ : Fin 3 => RealL2) 0 : JetL2 →L[ℝ] RealL2).continuous.norm).pow 2
  have h1 : Continuous (fun x : JetL2 => ‖x 1‖ ^ 2) :=
    ((PiLp.proj 2 (fun _ : Fin 3 => RealL2) 1 : JetL2 →L[ℝ] RealL2).continuous.norm).pow 2
  have h2 : Continuous (fun x : JetL2 => ‖x 2‖ ^ 2) :=
    ((PiLp.proj 2 (fun _ : Fin 3 => RealL2) 2 : JetL2 →L[ℝ] RealL2).continuous.norm).pow 2
  have hS : IsClosed S := isClosed_le h0 (continuous_const.mul (h1.add h2))
  have hcore : ((coreJet Ω).range : Set JetL2) ⊆ S := by
    rintro x ⟨w, rfl⟩
    exact hbound w
  exact closure_minimal hcore hS u.property
lemma energy_controls_H01_norm (Ω : Set ℂ) (hΩ : Bornology.IsBounded Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H01 Ω, ‖u‖ ^ 2 ≤ C * energy Ω u := by
  obtain ⟨C, hC, hbound⟩ := poincare_H01 Ω hΩ
  refine ⟨C + 1, by linarith, fun u => ?_⟩
  rw [norm_H01_sq]
  calc ‖value Ω u‖ ^ 2 + energy Ω u ≤ C * energy Ω u + energy Ω u :=
      add_le_add (hbound u) le_rfl
    _ = (C + 1) * energy Ω u := by ring
def energyForm (Ω : Set ℂ) : H01 Ω →L[ℝ] H01 Ω →L[ℝ] ℝ :=
  (innerSL ℝ (E := RealL2)).bilinearComp (gradient Ω 0) (gradient Ω 0) +
    (innerSL ℝ (E := RealL2)).bilinearComp (gradient Ω 1) (gradient Ω 1)
@[simp] lemma energyForm_apply (Ω : Set ℂ) (u v : H01 Ω) :
    energyForm Ω u v = ⟪gradient Ω 0 u, gradient Ω 0 v⟫_ℝ +
      ⟪gradient Ω 1 u, gradient Ω 1 v⟫_ℝ := rfl
@[simp] lemma energyForm_self (Ω : Set ℂ) (u : H01 Ω) :
    energyForm Ω u u = energy Ω u := by
  simp [energy]
lemma energyForm_coercive (Ω : Set ℂ) (hΩ : Bornology.IsBounded Ω) :
    IsCoercive (energyForm Ω) := by
  obtain ⟨C, hC, hbound⟩ := energy_controls_H01_norm Ω hΩ
  refine ⟨C⁻¹, inv_pos.mpr hC, fun u => ?_⟩
  rw [energyForm_self]
  have h := mul_le_mul_of_nonneg_left (hbound u) (inv_nonneg.mpr hC.le)
  calc C⁻¹ * ‖u‖ * ‖u‖ = C⁻¹ * ‖u‖ ^ 2 := by ring
    _ ≤ C⁻¹ * (C * energy Ω u) := h
    _ = energy Ω u := by rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
lemma norm_restrictL2_eq_of_compl_zero (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (f : RealL2) (hf : restrictL2 Ωᶜ f = 0) : ‖restrictL2 Ω f‖ = ‖f‖ := by
  have hzero : (f : ℂ → ℝ) =ᵐ[volume.restrict Ωᶜ] 0 :=
    (restrictL2_coeFn Ωᶜ f).symm.trans ((Lp.eq_zero_iff_ae_eq_zero).1 hf)
  have hind : Ω.indicator (f : ℂ → ℝ) =ᵐ[volume] f :=
    indicator_ae_eq_of_restrict_compl_ae_eq_zero hΩ hzero
  change ‖((Lp.memLp f).restrict Ω).toLp (f : ℂ → ℝ)‖ = ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def]
  have he : eLpNorm (f : ℂ → ℝ) 2 (volume.restrict Ω) =
      eLpNorm (f : ℂ → ℝ) 2 volume := by
    calc eLpNorm (f : ℂ → ℝ) 2 (volume.restrict Ω) =
        eLpNorm (Ω.indicator (f : ℂ → ℝ)) 2 volume :=
          (eLpNorm_indicator_eq_eLpNorm_restrict hΩ).symm
      _ = eLpNorm (f : ℂ → ℝ) 2 volume := eLpNorm_congr_ae hind
  rw [he]
lemma norm_inclusion_eq_value (Ω : Set ℂ) (hΩ : MeasurableSet Ω) (u : H01 Ω) :
    ‖inclusion Ω u‖ = ‖value Ω u‖ :=
  norm_restrictL2_eq_of_compl_zero Ω hΩ (value Ω u) (restrictL2_compl_value_zero Ω hΩ u)
lemma core_fderiv_zero_outside (Ω : Set ℂ) (u : SmoothCore Ω) {z : ℂ}
    (hz : z ∉ Ω) : fderiv ℝ (u : ℂ → ℝ) z = 0 := by
  by_contra h
  exact hz (u.property.2.2 (support_fderiv_subset ℝ h))
lemma restrictL2_compl_coreDeriv_zero (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (v : ℂ) (u : SmoothCore Ω) : restrictL2 Ωᶜ (coreDeriv Ω v u) = 0 := by
  apply (Lp.eq_zero_iff_ae_eq_zero).2
  filter_upwards [restrictL2_coeFn Ωᶜ (coreDeriv Ω v u),
    ae_restrict_of_ae (core_deriv_memLp Ω u v).coeFn_toLp,
    ae_restrict_mem hΩ.compl] with z hrestrict hcore hz
  rw [hrestrict]
  change (core_deriv_memLp Ω u v).toLp _ z = 0
  rw [hcore, core_fderiv_zero_outside Ω u hz]
  simp
lemma restrictL2_compl_gradient_zero (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (i : Fin 2) (u : H01 Ω) : restrictL2 Ωᶜ (gradient Ω i u) = 0 := by
  let F : JetL2 →L[ℝ] DomainL2 Ωᶜ :=
    (restrictL2 Ωᶜ).comp (PiLp.proj 2 (fun _ : Fin 3 => RealL2) i.succ)
  have hcore : (coreJet Ω).range ≤ F.ker := by
    rintro x ⟨w, rfl⟩
    change restrictL2 Ωᶜ (gradient Ω i (coreToH01 Ω w)) = 0
    rw [gradient_coreToH01]
    exact restrictL2_compl_coreDeriv_zero Ω hΩ (direction i) w
  exact (coreJet Ω).range.topologicalClosure_minimal hcore F.isClosed_ker u.property
def domainGradient (Ω : Set ℂ) (i : Fin 2) : H01 Ω →L[ℝ] DomainL2 Ω :=
  (restrictL2 Ω).comp (gradient Ω i)
lemma norm_domainGradient_eq_gradient (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (i : Fin 2) (u : H01 Ω) : ‖domainGradient Ω i u‖ = ‖gradient Ω i u‖ :=
  norm_restrictL2_eq_of_compl_zero Ω hΩ (gradient Ω i u)
    (restrictL2_compl_gradient_zero Ω hΩ i u)
end DirichletBridge
namespace PolyaBridge.CompactSpectral
open Set
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
structure PositiveEigenFamily (T : H →L[ℝ] H) (n : ℕ) where
  vectors : ℕ → H
  values : ℕ → ℝ
  orthogonal : ∀ i < n, ∀ l < n,
    ⟪vectors i, vectors l⟫_ℝ = if i = l then 1 else 0
  eigenvector : ∀ i < n, T (vectors i) = values i • vectors i
  positive : ∀ i < n, 0 < values i
  maximal : ∀ i < n, ∀ x,
    (∀ l < i, ⟪vectors l, x⟫_ℝ = 0) →
      ⟪T x, x⟫_ℝ ≤ values i * ‖x‖ ^ 2
namespace PositiveEigenFamily
variable {T : H →L[ℝ] H} {n : ℕ}
end PositiveEigenFamily
def SpectralThreshold (T : H →L[ℝ] H) (j : ℕ) : Set ℝ :=
  {s | 0 < s ∧ ∃ e : Fin j → H, Orthonormal ℝ e ∧
    ∃ ν : Fin j → ℝ, ∀ i, T (e i) = ν i • e i ∧ s ≤ ν i}
noncomputable def spectralEigenvalue (T : H →L[ℝ] H) (j : ℕ) : ℝ :=
  sSup (SpectralThreshold T j)
noncomputable def inverseSpectralEigenvalue (T : H →L[ℝ] H) (j : ℕ) : ENNReal :=
  ENNReal.ofReal (1 / spectralEigenvalue T j)
namespace PositiveEigenFamily
variable {T : H →L[ℝ] H} {j : ℕ}
end PositiveEigenFamily
end PolyaBridge.CompactSpectral
noncomputable section
open scoped Topology
namespace PolyaBridge.AbstractForm
open scoped InnerProductSpace
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
end PolyaBridge.AbstractForm
namespace PolyaBridge.InverseOperator
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]
def operator (K : H →L[ℝ] H) : H →ₗ.[ℝ] H :=
  (K.toLinearMap.toPMap ⊤).inverse
omit [CompleteSpace H] in
theorem domain (K : H →L[ℝ] H) : (operator K).domain = K.range := by
  rw [operator, LinearPMap.inverse_domain]
  ext f
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨(v : H), hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨⟨v, Submodule.mem_top⟩, hv⟩
def domainVector (K : H →L[ℝ] H) (f : H) : (operator K).domain :=
  ⟨K f, by rw [domain]; exact ⟨f, rfl⟩⟩
omit [CompleteSpace H] in
@[simp] theorem domainVector_coe (K : H →L[ℝ] H) (f : H) :
    (domainVector K f : H) = K f := rfl
omit [CompleteSpace H] in
theorem partial_ker_eq_bot (K : H →L[ℝ] H) (hKinj : Function.Injective K) :
    (K.toLinearMap.toPMap ⊤).toFun.ker = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro f hf
  apply Subtype.ext
  apply hKinj
  change K (f : H) = 0 at hf
  simpa using hf
omit [CompleteSpace H] in
@[simp] theorem apply_vector (K : H →L[ℝ] H) (hKinj : Function.Injective K)
    (f : H) : operator K (domainVector K f) = f := by
  change (K.toLinearMap.toPMap ⊤).inverse ⟨K f, _⟩ = (f : H)
  simpa using (LinearPMap.inverse_apply_eq (f := K.toLinearMap.toPMap ⊤)
    (partial_ker_eq_bot K hKinj) (x := ⟨f, Submodule.mem_top⟩) rfl)
omit [CompleteSpace H] in
theorem eigenvector_mem_domain (K : H →L[ℝ] H) (μ : ℝ) (hμ : μ ≠ 0)
    (f : H) (hf : K f = μ • f) : f ∈ (operator K).domain := by
  rw [domain]
  refine ⟨μ⁻¹ • f, ?_⟩
  change K (μ⁻¹ • f) = f
  rw [map_smul]
  change μ⁻¹ • K f = f
  rw [hf, smul_smul, inv_mul_cancel₀ hμ, one_smul]
end PolyaBridge.InverseOperator
namespace PolyaBridge.CoerciveForm
open scoped InnerProductSpace
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
def solution (J : V →L[ℝ] H) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : IsCoercive B) : H →L[ℝ] V :=
  hB.continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.adjoint J)
def formInverse (J : V →L[ℝ] H) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : IsCoercive B) : H →L[ℝ] H :=
  J.comp (solution J B hB)
@[simp] theorem formInverse_apply (J : V →L[ℝ] H) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : IsCoercive B) (f : H) :
    formInverse J B hB f = J (solution J B hB f) := rfl
def associatedOperator (J : V →L[ℝ] H) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : IsCoercive B) : H →ₗ.[ℝ] H :=
  InverseOperator.operator (formInverse J B hB)
end PolyaBridge.CoerciveForm
namespace PolyaBridge.CoreMinmax
open Set Filter Topology
open scoped InnerProductSpace
variable {V H : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def synthesis {n : ℕ} (u : Fin n → V) : (Fin n → ℝ) →ₗ[ℝ] V :=
  Fintype.linearCombination ℝ u
@[simp] theorem synthesis_apply {n : ℕ} (u : Fin n → V) (c : Fin n → ℝ) :
    synthesis u c = ∑ i, c i • u i :=
  rfl
def formRayleigh (B : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] H) (v : V) : ENNReal :=
  ENNReal.ofReal (B v v) / ENNReal.ofReal (‖J v‖ ^ 2)
def formMinmaxOn (B : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] H)
    (S : Submodule ℝ V) (j : ℕ) : ENNReal :=
  ⨅ (W : Submodule ℝ V) (_ : W ≤ S) (_ : Module.finrank ℝ W = j),
    ⨆ (v : V) (_ : v ∈ W) (_ : v ≠ 0), formRayleigh B J v
def formTrialSup (B : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] H)
    (W : Submodule ℝ V) : ENNReal :=
  ⨆ (v : V) (_ : v ∈ W) (_ : v ≠ 0), formRayleigh B J v
end PolyaBridge.CoreMinmax
noncomputable section
namespace DirichletBridge.MinmaxTransport
variable {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
def minmax (S : Submodule ℝ U) (R : U → ENNReal) (j : ℕ) : ENNReal :=
  ⨅ (V : Submodule ℝ U) (_ : V ≤ S) (_ : Module.finrank ℝ V = j),
    ⨆ (u : U) (_ : u ∈ V) (_ : u ≠ 0), R u
end DirichletBridge.MinmaxTransport
namespace DirichletBridge
open MeasureTheory Set
open scoped InnerProductSpace
def sobolevEigenvalue (Ω : Set ℂ) (j : ℕ) : ENNReal :=
  PolyaBridge.CoreMinmax.formMinmaxOn (energyForm Ω) (value Ω) ⊤ j
end DirichletBridge
noncomputable section
namespace DirichletBridge
open scoped InnerProductSpace
def dirichletResolventZero (Ω : Set ℂ) (hbdd : Bornology.IsBounded Ω) :
    DomainL2 Ω →L[ℝ] DomainL2 Ω :=
  PolyaBridge.CoerciveForm.formInverse (inclusion Ω) (energyForm Ω)
    (energyForm_coercive Ω hbdd)
def dirichletOperator (Ω : Set ℂ) (hbdd : Bornology.IsBounded Ω) :
    DomainL2 Ω →ₗ.[ℝ] DomainL2 Ω :=
  PolyaBridge.CoerciveForm.associatedOperator (inclusion Ω) (energyForm Ω)
    (energyForm_coercive Ω hbdd)
end DirichletBridge
noncomputable section
namespace DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
section CompactTransfer
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
end CompactTransfer
section NormControlTransfer
variable {V W₁ W₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [CompleteSpace W₁]
  [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
end NormControlTransfer
abbrev unitDisk : Set ℂ := ball 0 1
def unitDiskWeight : WeightOK (fun _ : ℂ => (1 : ℝ)) 1 where
  meas := measurable_const
  bound := by simp
  pos := by simp
  smooth := contDiff_const.contDiffOn
def diskGreen : DomainL2 unitDisk →L[ℝ] DomainL2 unitDisk :=
  greenOp unitDiskWeight.meas unitDiskWeight.bound
end DirichletBridge
namespace PolyaBridge.SpectralMinmax
open Set
open scoped InnerProductSpace
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
end PolyaBridge.SpectralMinmax
noncomputable section
namespace DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
def dilate (R : ℝ) (z : ℂ) : ℂ := (R : ℂ) * z
lemma norm_dilate (R : ℝ) (hR : 0 < R) (z : ℂ) :
    ‖dilate R z‖ = R * ‖z‖ := by
  rw [dilate, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
lemma dilate_hasDerivAt (R : ℝ) (z : ℂ) : HasDerivAt (dilate R) (R : ℂ) z := by
  change HasDerivAt (fun y : ℂ => (R : ℂ) * y) (R : ℂ) z
  simpa using (hasDerivAt_const_mul (R : ℂ) (x := z))
lemma dilate_injective (R : ℝ) (hR : 0 < R) : Function.Injective (dilate R) := by
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  intro z w h
  exact mul_left_cancel₀ hRC h
lemma dilate_image_univ (R : ℝ) (hR : 0 < R) : dilate R '' univ = univ := by
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  ext w
  constructor
  · intro _
    exact mem_univ _
  · intro _
    exact ⟨(R : ℂ)⁻¹ * w, mem_univ _, by simp [dilate, hRC]⟩
lemma dilate_inv_dilate (R : ℝ) (hR : 0 < R) (z : ℂ) :
    dilate R⁻¹ (dilate R z) = z := by
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  simp [dilate, Complex.ofReal_inv, hRC]
lemma dilate_dilate_inv (R : ℝ) (hR : 0 < R) (z : ℂ) :
    dilate R (dilate R⁻¹ z) = z := by
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  simp [dilate, Complex.ofReal_inv, hRC]
def dilateFunction (R : ℝ) : (ℂ → ℝ) →ₗ[ℝ] (ℂ → ℝ) where
  toFun u := fun z => u (dilate R z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma dilate_test_ball (R : ℝ) (hR : 0 < R) {u : ℂ → ℝ}
    (hu : u ∈ testFunctions (ball (0 : ℂ) R)) :
    dilateFunction R u ∈ testFunctions unitDisk := by
  have hPhi : DifferentiableOn ℂ (dilate R) unitDisk :=
    fun z _ => (dilate_hasDerivAt R z).differentiableAt.differentiableWithinAt
  have hPsi : ContinuousOn (dilate R⁻¹) (ball (0 : ℂ) R) := by
    unfold dilate
    fun_prop
  have hPsiMaps : MapsTo (dilate R⁻¹) (ball (0 : ℂ) R) unitDisk := by
    intro w hw
    rw [mem_ball, dist_zero_right] at hw ⊢
    rw [norm_dilate R⁻¹ (inv_pos.mpr hR)]
    calc R⁻¹ * ‖w‖ < R⁻¹ * R := mul_lt_mul_of_pos_left hw (inv_pos.mpr hR)
      _ = 1 := inv_mul_cancel₀ hR.ne'
  have hPsiPhi : ∀ z ∈ unitDisk,
      dilate R z ∈ ball (0 : ℂ) R ∧ dilate R⁻¹ (dilate R z) = z := by
    intro z hz
    refine ⟨?_, dilate_inv_dilate R hR z⟩
    rw [mem_ball, dist_zero_right] at hz ⊢
    rw [norm_dilate R hR]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hz hR
  have htest := (pullback_test (Ω := unitDisk) (Ω' := ball (0 : ℂ) R)
    isOpen_ball hPhi hPsi hPsiMaps hPsiPhi hu).1
  have heq : pullbackLin unitDisk (dilate R) u = dilateFunction R u := by
    funext z
    rw [pullbackLin_apply]
    by_cases hz : z ∈ unitDisk
    · rw [indicator_of_mem hz]
      rfl
    · have hzero : u (dilate R z) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hsupport
        have hnorm := hu.2.2 hsupport
        rw [mem_ball, dist_zero_right, norm_dilate R hR] at hnorm
        have hzNorm : 1 ≤ ‖z‖ := by
          apply le_of_not_gt
          intro h
          exact hz (by simpa only [unitDisk, mem_ball, dist_zero_right] using h)
        nlinarith
      rw [indicator_of_notMem hz]
      exact hzero.symm
  rwa [heq] at htest
def dilateCore (Ω : Set ℂ) (R : ℝ) (hR : 0 < R)
    (hΩ : Ω ⊆ ball (0 : ℂ) R) : SmoothCore Ω →ₗ[ℝ] SmoothCore unitDisk :=
  ((dilateFunction R).domRestrict (testFunctions Ω)).codRestrict (testFunctions unitDisk)
    (fun u => dilate_test_ball R hR
      ⟨u.property.1, u.property.2.1, u.property.2.2.trans hΩ⟩)
@[simp] lemma dilateCore_apply (Ω : Set ℂ) (R : ℝ) (hR : 0 < R)
    (hΩ : Ω ⊆ ball (0 : ℂ) R) (u : SmoothCore Ω) (z : ℂ) :
    (dilateCore Ω R hR hΩ u : ℂ → ℝ) z = (u : ℂ → ℝ) (dilate R z) := rfl
lemma l2NormSq_dilate (R : ℝ) (hR : 0 < R) (u : ℂ → ℝ) :
    l2NormSq u = ENNReal.ofReal (R ^ 2) * l2NormSq (dilateFunction R u) := by
  have hPhi : DifferentiableOn ℂ (dilate R) univ :=
    fun z _ => (dilate_hasDerivAt R z).differentiableAt.differentiableWithinAt
  have h := lintegral_image_holomorphic isOpen_univ hPhi
    (dilate_injective R hR).injOn (fun z => ‖u z‖ₑ ^ 2)
  simp only [dilate_image_univ R hR, Measure.restrict_univ] at h
  have hJac : ∀ z, ENNReal.ofReal (‖deriv (dilate R) z‖ ^ 2) =
      ENNReal.ofReal (R ^ 2) := by
    intro z
    rw [(dilate_hasDerivAt R z).deriv, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
  simp_rw [hJac] at h
  change l2NormSq u = ∫⁻ z, ENNReal.ofReal (R ^ 2) *
    ‖(dilateFunction R u) z‖ₑ ^ 2 at h
  exact h.trans (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
lemma dirichletEnergy_dilate_le (R : ℝ) (hR : 0 < R) {u : ℂ → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    dirichletEnergy (dilateFunction R u) ≤ dirichletEnergy u := by
  have hPhi : DifferentiableOn ℂ (dilate R) univ :=
    fun z _ => (dilate_hasDerivAt R z).differentiableAt.differentiableWithinAt
  have h := dirichletEnergy_pullback_le isOpen_univ hPhi
    (dilate_injective R hR).injOn hu
    (fun z hz => (hz (mem_univ z)).elim)
  have hdilate : (dilateFunction R u : ℂ → ℝ) = (fun z => u (dilate R z)) := rfl
  rw [hdilate]
  simpa only [Set.indicator_univ] using h
lemma dirichletEnergy_dilate (R : ℝ) (hR : 0 < R) {u : ℂ → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    dirichletEnergy (dilateFunction R u) = dirichletEnergy u := by
  apply le_antisymm (dirichletEnergy_dilate_le R hR hu)
  have hv : ContDiff ℝ (⊤ : ℕ∞) (dilateFunction R u) :=
    hu.comp (contDiff_const.mul contDiff_id)
  have h := dirichletEnergy_dilate_le R⁻¹ (inv_pos.mpr hR) hv
  have heq : dilateFunction R⁻¹ (dilateFunction R u) = u := by
    funext z
    exact congrArg u (dilate_dilate_inv R hR z)
  rwa [heq] at h
def coreDilationH01 (Ω : Set ℂ) (R : ℝ) (hR : 0 < R)
    (hΩ : Ω ⊆ ball (0 : ℂ) R) : SmoothCore Ω →ₗ[ℝ] H01 unitDisk :=
  (coreToH01 unitDisk).comp (dilateCore Ω R hR hΩ)
lemma coreDilation_mass (Ω : Set ℂ) (R : ℝ) (hR : 0 < R)
    (hΩ : Ω ⊆ ball (0 : ℂ) R) (u : SmoothCore Ω) :
    ‖coreValue Ω u‖ ^ 2 = R ^ 2 *
      ‖value unitDisk (coreDilationH01 Ω R hR hΩ u)‖ ^ 2 := by
  have h := l2NormSq_dilate R hR (u : ℂ → ℝ)
  change l2NormSq (u : ℂ → ℝ) = ENNReal.ofReal (R ^ 2) *
    l2NormSq (dilateCore Ω R hR hΩ u : ℂ → ℝ) at h
  rw [l2NormSq_core Ω u, l2NormSq_core unitDisk] at h
  have ht := congrArg ENNReal.toReal h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at ht
  exact ht
lemma coreDilation_energy (Ω : Set ℂ) (R : ℝ) (hR : 0 < R)
    (hΩ : Ω ⊆ ball (0 : ℂ) R) (u : SmoothCore Ω) :
    energy unitDisk (coreDilationH01 Ω R hR hΩ u) = energy Ω (coreToH01 Ω u) := by
  have h := dirichletEnergy_dilate R hR u.property.1
  change dirichletEnergy (dilateCore Ω R hR hΩ u : ℂ → ℝ) =
    dirichletEnergy (u : ℂ → ℝ) at h
  rw [dirichletEnergy_core unitDisk, dirichletEnergy_core Ω u] at h
  have ht := congrArg ENNReal.toReal h
  simp only [ENNReal.toReal_ofReal (add_nonneg (sq_nonneg _) (sq_nonneg _))] at ht
  simpa only [energy, coreDilationH01, LinearMap.comp_apply,
    gradient_coreToH01, direction, Matrix.cons_val_zero, Matrix.cons_val_one] using ht
lemma coreDilation_bound (Ω : Set ℂ) (R : ℝ) (hR : 0 < R)
    (hΩ : Ω ⊆ ball (0 : ℂ) R) (u : SmoothCore Ω) :
    ‖coreDilationH01 Ω R hR hΩ u‖ ≤ (R⁻¹ + 1) * ‖coreToH01 Ω u‖ := by
  have hMass := coreDilation_mass Ω R hR hΩ u
  have hMassInv : ‖value unitDisk (coreDilationH01 Ω R hR hΩ u)‖ ^ 2 =
      R⁻¹ ^ 2 * ‖coreValue Ω u‖ ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hR.ne')
    calc
      R ^ 2 * ‖value unitDisk (coreDilationH01 Ω R hR hΩ u)‖ ^ 2 =
          ‖coreValue Ω u‖ ^ 2 := hMass.symm
      _ = R ^ 2 * (R⁻¹ ^ 2 * ‖coreValue Ω u‖ ^ 2) := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hR.ne']
        simp
  have hEpos : 0 ≤ energy Ω (coreToH01 Ω u) := by unfold energy; positivity
  have hMbound : ‖coreValue Ω u‖ ^ 2 ≤ ‖coreToH01 Ω u‖ ^ 2 := by
    rw [norm_H01_sq, value_coreToH01]
    exact le_add_of_nonneg_right hEpos
  have hEbound : energy Ω (coreToH01 Ω u) ≤ ‖coreToH01 Ω u‖ ^ 2 := by
    rw [norm_H01_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hC : 0 ≤ R⁻¹ + 1 := by positivity
  have hCsq : R⁻¹ ^ 2 + 1 ≤ (R⁻¹ + 1) ^ 2 := by
    nlinarith [inv_nonneg.mpr hR.le]
  have hsq : ‖coreDilationH01 Ω R hR hΩ u‖ ^ 2 ≤
      ((R⁻¹ + 1) * ‖coreToH01 Ω u‖) ^ 2 := by
    rw [norm_H01_sq, hMassInv, coreDilation_energy]
    calc
      R⁻¹ ^ 2 * ‖coreValue Ω u‖ ^ 2 + energy Ω (coreToH01 Ω u) ≤
          (R⁻¹ ^ 2 + 1) * ‖coreToH01 Ω u‖ ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hMbound (sq_nonneg R⁻¹)]
      _ ≤ (R⁻¹ + 1) ^ 2 * ‖coreToH01 Ω u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hCsq (sq_nonneg _)
      _ = ((R⁻¹ + 1) * ‖coreToH01 Ω u‖) ^ 2 := (mul_pow _ _ _).symm
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hsq
def dilationH01 (Ω : Set ℂ) (R : ℝ) (hR : 0 < R)
    (hΩ : Ω ⊆ ball (0 : ℂ) R) : H01 Ω →L[ℝ] H01 unitDisk :=
  (coreDilationH01 Ω R hR hΩ).extendOfNorm (coreToH01 Ω)
@[simp] lemma dilationH01_core (Ω : Set ℂ) (R : ℝ) (hR : 0 < R)
    (hΩ : Ω ⊆ ball (0 : ℂ) R) (u : SmoothCore Ω) :
    dilationH01 Ω R hR hΩ (coreToH01 Ω u) = coreDilationH01 Ω R hR hΩ u := by
  exact LinearMap.extendOfNorm_eq (coreToH01_dense Ω)
    ⟨R⁻¹ + 1, coreDilation_bound Ω R hR hΩ⟩ u
end DirichletBridge
noncomputable section
namespace DirichletBridge
open MeasureTheory Set Real
open scoped InnerProductSpace
def spectralDirichletEigenvalue (Ω : Set ℂ) (hbdd : Bornology.IsBounded Ω)
    (j : ℕ) : ℝ :=
  if j = 0 then 0 else
    (PolyaBridge.CompactSpectral.spectralEigenvalue (dirichletResolventZero Ω hbdd) j)⁻¹
def spectralDirichletCountingFunction (Ω : Set ℂ) (hbdd : Bornology.IsBounded Ω)
    (E : ℝ) : ℕ := count (spectralDirichletEigenvalue Ω hbdd) E
end DirichletBridge
namespace PolyaBridge.SpectralDiscrete
open Set Filter
open scoped InnerProductSpace Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {T : H →L[ℝ] H}
  (hCompact : IsCompactOperator T)
  (hSymmetric : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
  (hPositive : ∀ x : H, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ)
  (hInfinite : ¬ Module.Finite ℝ H)
include hCompact hSymmetric hPositive hInfinite
end PolyaBridge.SpectralDiscrete
noncomputable section
namespace DirichletBridge
open MeasureTheory Set Filter
open scoped Topology
end DirichletBridge
noncomputable section
namespace DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
abbrev ComplexDomainL2 (Ω : Set ℂ) := Lp ℂ 2 (volume.restrict Ω)
def reL2 (Ω : Set ℂ) : ComplexDomainL2 Ω →L[ℝ] DomainL2 Ω :=
  Complex.reCLM.compLpL 2 (volume.restrict Ω)
def imL2 (Ω : Set ℂ) : ComplexDomainL2 Ω →L[ℝ] DomainL2 Ω :=
  Complex.imCLM.compLpL 2 (volume.restrict Ω)
def ofRealL2 (Ω : Set ℂ) : DomainL2 Ω →L[ℝ] ComplexDomainL2 Ω :=
  Complex.ofRealCLM.compLpL 2 (volume.restrict Ω)
lemma reL2_coeFn (Ω : Set ℂ) (f : ComplexDomainL2 Ω) :
    reL2 Ω f =ᵐ[volume.restrict Ω] fun z => (f z).re :=
  Complex.reCLM.coeFn_compLpL f
lemma imL2_coeFn (Ω : Set ℂ) (f : ComplexDomainL2 Ω) :
    imL2 Ω f =ᵐ[volume.restrict Ω] fun z => (f z).im :=
  Complex.imCLM.coeFn_compLpL f
lemma ofRealL2_coeFn (Ω : Set ℂ) (f : DomainL2 Ω) :
    ofRealL2 Ω f =ᵐ[volume.restrict Ω] fun z => (f z : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL f
@[simp] lemma reL2_ofRealL2 (Ω : Set ℂ) (f : DomainL2 Ω) :
    reL2 Ω (ofRealL2 Ω f) = f := by
  apply Lp.ext
  filter_upwards [reL2_coeFn Ω (ofRealL2 Ω f), ofRealL2_coeFn Ω f] with z hre hof
  rw [hre, hof]
  simp
@[simp] lemma imL2_ofRealL2 (Ω : Set ℂ) (f : DomainL2 Ω) :
    imL2 Ω (ofRealL2 Ω f) = 0 := by
  apply Lp.ext
  filter_upwards [imL2_coeFn Ω (ofRealL2 Ω f), ofRealL2_coeFn Ω f,
    Lp.coeFn_zero (E := ℝ) (p := 2) (μ := volume.restrict Ω)] with z him hof hzero
  rw [him, hof, hzero]
  simp
lemma reL2_smul_complex (Ω : Set ℂ) (c : ℂ) (f : ComplexDomainL2 Ω) :
    reL2 Ω (c • f) = c.re • reL2 Ω f - c.im • imL2 Ω f := by
  apply Lp.ext
  filter_upwards [reL2_coeFn Ω (c • f), reL2_coeFn Ω f, imL2_coeFn Ω f,
    Lp.coeFn_smul c f, Lp.coeFn_smul c.re (reL2 Ω f),
    Lp.coeFn_smul c.im (imL2 Ω f),
    Lp.coeFn_sub (c.re • reL2 Ω f) (c.im • imL2 Ω f)] with z hleft hre him hcf hr hi hsub
  rw [hleft, hcf, hsub]
  simp only [Pi.sub_apply, Pi.smul_apply]
  rw [hr, hi]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re]
  rw [hre, him]
lemma imL2_smul_complex (Ω : Set ℂ) (c : ℂ) (f : ComplexDomainL2 Ω) :
    imL2 Ω (c • f) = c.re • imL2 Ω f + c.im • reL2 Ω f := by
  apply Lp.ext
  filter_upwards [imL2_coeFn Ω (c • f), reL2_coeFn Ω f, imL2_coeFn Ω f,
    Lp.coeFn_smul c f, Lp.coeFn_smul c.re (imL2 Ω f),
    Lp.coeFn_smul c.im (reL2 Ω f),
    Lp.coeFn_add (c.re • imL2 Ω f) (c.im • reL2 Ω f)] with z hleft hre him hcf hr hi hadd
  rw [hleft, hcf, hadd]
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [hr, hi]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_im]
  rw [hre, him]
@[simp] lemma reL2_I_smul (Ω : Set ℂ) (f : ComplexDomainL2 Ω) :
    reL2 Ω (Complex.I • f) = -imL2 Ω f := by
  simp [reL2_smul_complex]
@[simp] lemma imL2_I_smul (Ω : Set ℂ) (f : ComplexDomainL2 Ω) :
    imL2 Ω (Complex.I • f) = reL2 Ω f := by
  simp [imL2_smul_complex]
lemma ofReal_reL2_add_I_imL2 (Ω : Set ℂ) (f : ComplexDomainL2 Ω) :
    ofRealL2 Ω (reL2 Ω f) + Complex.I • ofRealL2 Ω (imL2 Ω f) = f := by
  apply Lp.ext
  filter_upwards [ofRealL2_coeFn Ω (reL2 Ω f), ofRealL2_coeFn Ω (imL2 Ω f),
    reL2_coeFn Ω f, imL2_coeFn Ω f,
    Lp.coeFn_smul Complex.I (ofRealL2 Ω (imL2 Ω f)),
    Lp.coeFn_add (ofRealL2 Ω (reL2 Ω f)) (Complex.I • ofRealL2 Ω (imL2 Ω f))]
      with z hor hoi hre him hsmul hadd
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hsmul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hor, hoi, hre, him]
  simpa only [mul_comm] using Complex.re_add_im (f z)
lemma reL2_imL2_ext (Ω : Set ℂ) {f g : ComplexDomainL2 Ω}
    (hre : reL2 Ω f = reL2 Ω g) (him : imL2 Ω f = imL2 Ω g) : f = g := by
  rw [← ofReal_reL2_add_I_imL2 Ω f, ← ofReal_reL2_add_I_imL2 Ω g, hre, him]
def complexifyReal (Ω : Set ℂ) (T : DomainL2 Ω →L[ℝ] DomainL2 Ω) :
    ComplexDomainL2 Ω →L[ℝ] ComplexDomainL2 Ω :=
  ((ofRealL2 Ω).comp (T.comp (reL2 Ω))) +
    Complex.I • ((ofRealL2 Ω).comp (T.comp (imL2 Ω)))
@[simp] lemma reL2_complexifyReal (Ω : Set ℂ) (T : DomainL2 Ω →L[ℝ] DomainL2 Ω)
    (f : ComplexDomainL2 Ω) : reL2 Ω (complexifyReal Ω T f) = T (reL2 Ω f) := by
  simp [complexifyReal]
@[simp] lemma imL2_complexifyReal (Ω : Set ℂ) (T : DomainL2 Ω →L[ℝ] DomainL2 Ω)
    (f : ComplexDomainL2 Ω) : imL2 Ω (complexifyReal Ω T f) = T (imL2 Ω f) := by
  simp [complexifyReal]
def complexify (Ω : Set ℂ) (T : DomainL2 Ω →L[ℝ] DomainL2 Ω) :
    ComplexDomainL2 Ω →L[ℂ] ComplexDomainL2 Ω where
  toFun := complexifyReal Ω T
  map_add' := (complexifyReal Ω T).map_add
  map_smul' c f := by
    apply reL2_imL2_ext Ω
    · simp [reL2_smul_complex, map_sub, map_smul]
    · simp [imL2_smul_complex, map_add, map_smul]
  cont := (complexifyReal Ω T).continuous
@[simp] lemma reL2_complexify (Ω : Set ℂ) (T : DomainL2 Ω →L[ℝ] DomainL2 Ω)
    (f : ComplexDomainL2 Ω) : reL2 Ω (complexify Ω T f) = T (reL2 Ω f) :=
  reL2_complexifyReal Ω T f
@[simp] lemma imL2_complexify (Ω : Set ℂ) (T : DomainL2 Ω →L[ℝ] DomainL2 Ω)
    (f : ComplexDomainL2 Ω) : imL2 Ω (complexify Ω T f) = T (imL2 Ω f) :=
  imL2_complexifyReal Ω T f
theorem mem_complexified_eigenspace_iff (Ω : Set ℂ)
    (T : DomainL2 Ω →L[ℝ] DomainL2 Ω) (μ : ℝ) (f : ComplexDomainL2 Ω) :
    f ∈ Module.End.eigenspace (complexify Ω T).toLinearMap (μ : ℂ) ↔
      reL2 Ω f ∈ Module.End.eigenspace T.toLinearMap μ ∧
      imL2 Ω f ∈ Module.End.eigenspace T.toLinearMap μ := by
  simp only [Module.End.mem_eigenspace_iff]
  constructor
  · intro h
    constructor
    · have hr := congrArg (reL2 Ω) h
      change reL2 Ω ((complexify Ω T) f) = reL2 Ω ((μ : ℂ) • f) at hr
      rw [reL2_complexify, reL2_smul_complex] at hr
      simpa using hr
    · have hi := congrArg (imL2 Ω) h
      change imL2 Ω ((complexify Ω T) f) = imL2 Ω ((μ : ℂ) • f) at hi
      rw [imL2_complexify, imL2_smul_complex] at hi
      simpa using hi
  · rintro ⟨hr, hi⟩
    apply reL2_imL2_ext Ω
    · change reL2 Ω ((complexify Ω T) f) = reL2 Ω ((μ : ℂ) • f)
      rw [reL2_complexify, reL2_smul_complex]
      simpa using hr
    · change imL2 Ω ((complexify Ω T) f) = imL2 Ω ((μ : ℂ) • f)
      rw [imL2_complexify, imL2_smul_complex]
      simpa using hi
def eigenspaceReImEquiv (Ω : Set ℂ) (T : DomainL2 Ω →L[ℝ] DomainL2 Ω) (μ : ℝ) :
    Module.End.eigenspace (complexify Ω T).toLinearMap (μ : ℂ) ≃ₗ[ℝ]
      (Module.End.eigenspace T.toLinearMap μ × Module.End.eigenspace T.toLinearMap μ) where
  toFun f :=
    (⟨reL2 Ω f, ((mem_complexified_eigenspace_iff Ω T μ f).mp f.property).1⟩,
     ⟨imL2 Ω f, ((mem_complexified_eigenspace_iff Ω T μ f).mp f.property).2⟩)
  invFun p := ⟨ofRealL2 Ω p.1 + Complex.I • ofRealL2 Ω p.2, by
    apply (mem_complexified_eigenspace_iff Ω T μ _).mpr
    simp [p.1.property, p.2.property]⟩
  left_inv f := by
    apply Subtype.ext
    exact ofReal_reL2_add_I_imL2 Ω f
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext <;> simp
  map_add' f g := by
    apply Prod.ext <;> apply Subtype.ext <;> simp
  map_smul' c f := by
    apply Prod.ext <;> apply Subtype.ext <;> simp
def complexDirichletResolventZero (Ω : Set ℂ) (hbdd : Bornology.IsBounded Ω) :
    ComplexDomainL2 Ω →L[ℂ] ComplexDomainL2 Ω :=
  complexify Ω (dirichletResolventZero Ω hbdd)
end DirichletBridge
noncomputable section
set_option synthInstance.maxHeartbeats 200000
namespace DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
abbrev RealDomainJet (Ω : Set ℂ) := PiLp 2 (fun _ : Fin 3 => DomainL2 Ω)
abbrev ComplexDomainJet (Ω : Set ℂ) := PiLp 2 (fun _ : Fin 3 => ComplexDomainL2 Ω)
def realDomainJet (Ω : Set ℂ) : H01 Ω →L[ℝ] RealDomainJet Ω :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => DomainL2 Ω)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![inclusion Ω, domainGradient Ω 0, domainGradient Ω 1])
@[simp] lemma realDomainJet_apply (Ω : Set ℂ) (u : H01 Ω) :
    realDomainJet Ω u = WithLp.toLp 2
      ![inclusion Ω u, domainGradient Ω 0 u, domainGradient Ω 1 u] := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl
lemma norm_realDomainJet (Ω : Set ℂ) (hΩ : MeasurableSet Ω) (u : H01 Ω) :
    ‖realDomainJet Ω u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, norm_H01_sq]
  simp only [realDomainJet_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
    add_zero, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
    norm_inclusion_eq_value Ω hΩ, norm_domainGradient_eq_gradient Ω hΩ, energy]
def realDomainJetIsometry (Ω : Set ℂ) (hΩ : MeasurableSet Ω) :
    H01 Ω →ₗᵢ[ℝ] RealDomainJet Ω where
  toLinearMap := (realDomainJet Ω).toLinearMap
  norm_map' := norm_realDomainJet Ω hΩ
def realJetPart (Ω : Set ℂ) : ComplexDomainJet Ω →L[ℝ] RealDomainJet Ω :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => DomainL2 Ω)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i =>
      (reL2 Ω).comp (PiLp.proj 2 (fun _ : Fin 3 => ComplexDomainL2 Ω) i :
        ComplexDomainJet Ω →L[ℝ] ComplexDomainL2 Ω)))
def imagJetPart (Ω : Set ℂ) : ComplexDomainJet Ω →L[ℝ] RealDomainJet Ω :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => DomainL2 Ω)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i =>
      (imL2 Ω).comp (PiLp.proj 2 (fun _ : Fin 3 => ComplexDomainL2 Ω) i :
        ComplexDomainJet Ω →L[ℝ] ComplexDomainL2 Ω)))
def ofRealJet (Ω : Set ℂ) : RealDomainJet Ω →L[ℝ] ComplexDomainJet Ω :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ComplexDomainL2 Ω)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i =>
      (ofRealL2 Ω).comp (PiLp.proj 2 (fun _ : Fin 3 => DomainL2 Ω) i)))
@[simp] lemma realJetPart_apply (Ω : Set ℂ) (x : ComplexDomainJet Ω) (i : Fin 3) :
    realJetPart Ω x i = reL2 Ω (x i) := rfl
@[simp] lemma imagJetPart_apply (Ω : Set ℂ) (x : ComplexDomainJet Ω) (i : Fin 3) :
    imagJetPart Ω x i = imL2 Ω (x i) := rfl
@[simp] lemma ofRealJet_apply (Ω : Set ℂ) (x : RealDomainJet Ω) (i : Fin 3) :
    ofRealJet Ω x i = ofRealL2 Ω (x i) := rfl
@[simp] lemma realJetPart_ofRealJet (Ω : Set ℂ) (x : RealDomainJet Ω) :
    realJetPart Ω (ofRealJet Ω x) = x := by
  apply PiLp.ext
  intro i
  simp
@[simp] lemma imagJetPart_ofRealJet (Ω : Set ℂ) (x : RealDomainJet Ω) :
    imagJetPart Ω (ofRealJet Ω x) = 0 := by
  apply PiLp.ext
  intro i
  simp
lemma realJetPart_smul_complex (Ω : Set ℂ) (c : ℂ) (x : ComplexDomainJet Ω) :
    realJetPart Ω (c • x) = c.re • realJetPart Ω x - c.im • imagJetPart Ω x := by
  apply PiLp.ext
  intro i
  change reL2 Ω (c • x i) = c.re • reL2 Ω (x i) - c.im • imL2 Ω (x i)
  exact reL2_smul_complex Ω c (x i)
lemma imagJetPart_smul_complex (Ω : Set ℂ) (c : ℂ) (x : ComplexDomainJet Ω) :
    imagJetPart Ω (c • x) = c.re • imagJetPart Ω x + c.im • realJetPart Ω x := by
  apply PiLp.ext
  intro i
  change imL2 Ω (c • x i) = c.re • imL2 Ω (x i) + c.im • reL2 Ω (x i)
  exact imL2_smul_complex Ω c (x i)
@[simp] lemma realJetPart_I_smul (Ω : Set ℂ) (x : ComplexDomainJet Ω) :
    realJetPart Ω (Complex.I • x) = -imagJetPart Ω x := by
  simp only [realJetPart_smul_complex, Complex.I_re, Complex.I_im,
    zero_smul, one_smul, zero_sub]
@[simp] lemma imagJetPart_I_smul (Ω : Set ℂ) (x : ComplexDomainJet Ω) :
    imagJetPart Ω (Complex.I • x) = realJetPart Ω x := by
  simp only [imagJetPart_smul_complex, Complex.I_re, Complex.I_im,
    zero_smul, one_smul, zero_add]
def ComplexH01Subspace (Ω : Set ℂ) : Submodule ℂ (ComplexDomainJet Ω) where
  carrier := {x | realJetPart Ω x ∈ (realDomainJet Ω).range ∧
    imagJetPart Ω x ∈ (realDomainJet Ω).range}
  zero_mem' := by
    change realJetPart Ω 0 ∈ (realDomainJet Ω).range ∧
      imagJetPart Ω 0 ∈ (realDomainJet Ω).range
    simp only [map_zero]
    exact ⟨⟨0, map_zero _⟩, ⟨0, map_zero _⟩⟩
  add_mem' hx hy := by
    change realJetPart Ω (_ + _) ∈ (realDomainJet Ω).range ∧
      imagJetPart Ω (_ + _) ∈ (realDomainJet Ω).range
    simpa only [map_add] using And.intro
      ((realDomainJet Ω).range.add_mem hx.1 hy.1)
      ((realDomainJet Ω).range.add_mem hx.2 hy.2)
  smul_mem' c x hx := by
    constructor
    · rw [realJetPart_smul_complex]
      exact (realDomainJet Ω).range.sub_mem
        ((realDomainJet Ω).range.smul_mem c.re hx.1)
        ((realDomainJet Ω).range.smul_mem c.im hx.2)
    · rw [imagJetPart_smul_complex]
      exact (realDomainJet Ω).range.add_mem
        ((realDomainJet Ω).range.smul_mem c.re hx.2)
        ((realDomainJet Ω).range.smul_mem c.im hx.1)
abbrev ComplexH01 (Ω : Set ℂ) := ComplexH01Subspace Ω
lemma complexH01_isClosed (Ω : Set ℂ) (hΩ : MeasurableSet Ω) :
    IsClosed (ComplexH01Subspace Ω : Set (ComplexDomainJet Ω)) := by
  have hZ : IsClosed ((realDomainJet Ω).range : Set (RealDomainJet Ω)) :=
    (realDomainJetIsometry Ω hΩ).isometry.isClosedEmbedding.isClosed_range
  exact (hZ.preimage (realJetPart Ω).continuous).inter
    (hZ.preimage (imagJetPart Ω).continuous)
def complexH01Complete (Ω : Set ℂ) (hΩ : MeasurableSet Ω) : CompleteSpace (ComplexH01 Ω) :=
  (complexH01_isClosed Ω hΩ).completeSpace_coe
def realH01Part (Ω : Set ℂ) (hΩ : MeasurableSet Ω) : ComplexH01 Ω →L[ℝ] H01 Ω :=
  (realDomainJetIsometry Ω hΩ).equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((realJetPart Ω).comp ((ComplexH01Subspace Ω).subtypeL.restrictScalars ℝ)).codRestrict
      (realDomainJet Ω).range (fun x => x.property.1))
def imagH01Part (Ω : Set ℂ) (hΩ : MeasurableSet Ω) : ComplexH01 Ω →L[ℝ] H01 Ω :=
  (realDomainJetIsometry Ω hΩ).equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((imagJetPart Ω).comp ((ComplexH01Subspace Ω).subtypeL.restrictScalars ℝ)).codRestrict
      (realDomainJet Ω).range (fun x => x.property.2))
@[simp] lemma realDomainJet_realH01Part (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (x : ComplexH01 Ω) :
    realDomainJet Ω (realH01Part Ω hΩ x) = realJetPart Ω (x : ComplexDomainJet Ω) := by
  exact congrArg Subtype.val
    ((realDomainJetIsometry Ω hΩ).equivRange.apply_symm_apply
      ⟨realJetPart Ω (x : ComplexDomainJet Ω), x.property.1⟩)
@[simp] lemma realDomainJet_imagH01Part (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (x : ComplexH01 Ω) :
    realDomainJet Ω (imagH01Part Ω hΩ x) = imagJetPart Ω (x : ComplexDomainJet Ω) := by
  exact congrArg Subtype.val
    ((realDomainJetIsometry Ω hΩ).equivRange.apply_symm_apply
      ⟨imagJetPart Ω (x : ComplexDomainJet Ω), x.property.2⟩)
def assembleComplexH01 (Ω : Set ℂ) (u v : H01 Ω) : ComplexH01 Ω :=
  ⟨ofRealJet Ω (realDomainJet Ω u) + Complex.I • ofRealJet Ω (realDomainJet Ω v), by
    constructor
    · simp only [map_add, realJetPart_ofRealJet, realJetPart_I_smul,
        imagJetPart_ofRealJet, neg_zero, add_zero]
      exact ⟨u, rfl⟩
    · simp only [map_add, imagJetPart_ofRealJet, imagJetPart_I_smul,
        realJetPart_ofRealJet, zero_add]
      exact ⟨v, rfl⟩⟩
@[simp] lemma realH01Part_assemble (Ω : Set ℂ) (hΩ : MeasurableSet Ω) (u v : H01 Ω) :
    realH01Part Ω hΩ (assembleComplexH01 Ω u v) = u := by
  apply (realDomainJetIsometry Ω hΩ).injective
  change realDomainJet Ω (realH01Part Ω hΩ (assembleComplexH01 Ω u v)) = realDomainJet Ω u
  rw [realDomainJet_realH01Part]
  simp only [assembleComplexH01, map_add, realJetPart_ofRealJet,
    realJetPart_I_smul, imagJetPart_ofRealJet, neg_zero, add_zero]
@[simp] lemma imagH01Part_assemble (Ω : Set ℂ) (hΩ : MeasurableSet Ω) (u v : H01 Ω) :
    imagH01Part Ω hΩ (assembleComplexH01 Ω u v) = v := by
  apply (realDomainJetIsometry Ω hΩ).injective
  change realDomainJet Ω (imagH01Part Ω hΩ (assembleComplexH01 Ω u v)) = realDomainJet Ω v
  rw [realDomainJet_imagH01Part]
  simp only [assembleComplexH01, map_add, imagJetPart_ofRealJet,
    imagJetPart_I_smul, realJetPart_ofRealJet, zero_add]
def complexInclusion (Ω : Set ℂ) : ComplexH01 Ω →L[ℂ] ComplexDomainL2 Ω :=
  (PiLp.proj 2 (fun _ : Fin 3 => ComplexDomainL2 Ω) 0).comp (ComplexH01Subspace Ω).subtypeL
def complexGradient (Ω : Set ℂ) (i : Fin 2) : ComplexH01 Ω →L[ℂ] ComplexDomainL2 Ω :=
  (PiLp.proj 2 (fun _ : Fin 3 => ComplexDomainL2 Ω) i.succ).comp (ComplexH01Subspace Ω).subtypeL
@[simp] lemma complexInclusion_assemble (Ω : Set ℂ) (u v : H01 Ω) :
    complexInclusion Ω (assembleComplexH01 Ω u v) =
      ofRealL2 Ω (inclusion Ω u) + Complex.I • ofRealL2 Ω (inclusion Ω v) := rfl
@[simp] lemma complexGradient_assemble (Ω : Set ℂ) (i : Fin 2) (u v : H01 Ω) :
    complexGradient Ω i (assembleComplexH01 Ω u v) =
      ofRealL2 Ω (domainGradient Ω i u) + Complex.I • ofRealL2 Ω (domainGradient Ω i v) := by
  fin_cases i <;> rfl
def complexEnergyForm (Ω : Set ℂ) : ComplexH01 Ω →L⋆[ℂ] ComplexH01 Ω →L[ℂ] ℂ :=
  let B0 : ComplexH01 Ω →L⋆[ℂ] ComplexH01 Ω →L[ℂ] ℂ :=
    (innerSL ℂ (E := ComplexDomainL2 Ω)).bilinearComp (complexGradient Ω 0) (complexGradient Ω 0)
  let B1 : ComplexH01 Ω →L⋆[ℂ] ComplexH01 Ω →L[ℂ] ℂ :=
    (innerSL ℂ (E := ComplexDomainL2 Ω)).bilinearComp (complexGradient Ω 1) (complexGradient Ω 1)
  B0 + B1
@[simp] lemma complexEnergyForm_apply (Ω : Set ℂ) (u v : ComplexH01 Ω) :
    complexEnergyForm Ω u v = ⟪complexGradient Ω 0 u, complexGradient Ω 0 v⟫_ℂ +
      ⟪complexGradient Ω 1 u, complexGradient Ω 1 v⟫_ℂ := rfl
@[simp] lemma reL2_complexInclusion (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (u : ComplexH01 Ω) :
    reL2 Ω (complexInclusion Ω u) = inclusion Ω (realH01Part Ω hΩ u) := by
  change reL2 Ω ((u : ComplexDomainJet Ω) 0) = _
  have h := congrArg (fun x : RealDomainJet Ω => x 0)
    (realDomainJet_realH01Part Ω hΩ u)
  simpa only [realDomainJet_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
    realJetPart_apply] using h.symm
@[simp] lemma imL2_complexInclusion (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (u : ComplexH01 Ω) :
    imL2 Ω (complexInclusion Ω u) = inclusion Ω (imagH01Part Ω hΩ u) := by
  change imL2 Ω ((u : ComplexDomainJet Ω) 0) = _
  have h := congrArg (fun x : RealDomainJet Ω => x 0)
    (realDomainJet_imagH01Part Ω hΩ u)
  simpa only [realDomainJet_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
    imagJetPart_apply] using h.symm
@[simp] lemma reL2_complexGradient (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (i : Fin 2) (u : ComplexH01 Ω) :
    reL2 Ω (complexGradient Ω i u) = domainGradient Ω i (realH01Part Ω hΩ u) := by
  change reL2 Ω ((u : ComplexDomainJet Ω) i.succ) = _
  have h := congrArg (fun x : RealDomainJet Ω => x i.succ)
    (realDomainJet_realH01Part Ω hΩ u)
  fin_cases i <;>
    simpa [realDomainJet_apply, PiLp.toLp_apply, Matrix.cons_val_succ,
      Matrix.cons_val_zero, realJetPart_apply, domainGradient] using h.symm
@[simp] lemma imL2_complexGradient (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (i : Fin 2) (u : ComplexH01 Ω) :
    imL2 Ω (complexGradient Ω i u) = domainGradient Ω i (imagH01Part Ω hΩ u) := by
  change imL2 Ω ((u : ComplexDomainJet Ω) i.succ) = _
  have h := congrArg (fun x : RealDomainJet Ω => x i.succ)
    (realDomainJet_imagH01Part Ω hΩ u)
  fin_cases i <;>
    simpa [realDomainJet_apply, PiLp.toLp_apply, Matrix.cons_val_succ,
      Matrix.cons_val_zero, imagJetPart_apply, domainGradient] using h.symm
def complexFormSolution (Ω : Set ℂ) (hbdd : Bornology.IsBounded Ω)
    (f : ComplexDomainL2 Ω) : ComplexH01 Ω :=
  assembleComplexH01 Ω
    (PolyaBridge.CoerciveForm.solution (inclusion Ω) (energyForm Ω)
      (energyForm_coercive Ω hbdd) (reL2 Ω f))
    (PolyaBridge.CoerciveForm.solution (inclusion Ω) (energyForm Ω)
      (energyForm_coercive Ω hbdd) (imL2 Ω f))
end DirichletBridge
noncomputable section
namespace DirichletBridge
open MeasureTheory Set Topology
open scoped InnerProductSpace
abbrev ComplexSmoothCorePair (Ω : Set ℂ) := SmoothCore Ω × SmoothCore Ω
def complexCoreFunction (Ω : Set ℂ) (p : ComplexSmoothCorePair Ω) (z : ℂ) : ℂ :=
  ((p.1 : ℂ → ℝ) z : ℂ) + Complex.I * ((p.2 : ℂ → ℝ) z : ℂ)
def complexSmoothCoreJet (Ω : Set ℂ) (p : ComplexSmoothCorePair Ω) : ComplexH01 Ω :=
  assembleComplexH01 Ω (coreToH01 Ω p.1) (coreToH01 Ω p.2)
end DirichletBridge
namespace PolyaBridge.SpectralMultiplicity
open Set Filter
open scoped InnerProductSpace Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {T : H →L[ℝ] H}
  (hCompact : IsCompactOperator T)
  (hSymmetric : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
  (hPositive : ∀ x : H, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ)
  (hInfinite : ¬ Module.Finite ℝ H)
include hCompact hSymmetric hPositive hInfinite
end PolyaBridge.SpectralMultiplicity
noncomputable section
namespace PolyaBridge.ComplexInverseOperator
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
def operator (K : H →L[ℂ] H) : H →ₗ.[ℂ] H :=
  (K.toLinearMap.toPMap ⊤).inverse
omit [CompleteSpace H] in
theorem domain (K : H →L[ℂ] H) : (operator K).domain = K.range := by
  rw [operator, LinearPMap.inverse_domain]
  ext f
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨(v : H), hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨⟨v, Submodule.mem_top⟩, hv⟩
def domainVector (K : H →L[ℂ] H) (f : H) : (operator K).domain :=
  ⟨K f, by rw [domain]; exact ⟨f, rfl⟩⟩
omit [CompleteSpace H] in
theorem eigenvector_mem_domain (K : H →L[ℂ] H) (μ : ℂ) (hμ : μ ≠ 0)
    (f : H) (hf : K f = μ • f) : f ∈ (operator K).domain := by
  rw [domain]
  refine ⟨μ⁻¹ • f, ?_⟩
  change K (μ⁻¹ • f) = f
  rw [map_smul]
  change μ⁻¹ • K f = f
  rw [hf, smul_smul, inv_mul_cancel₀ hμ, one_smul]
end PolyaBridge.ComplexInverseOperator
namespace DirichletBridge
open scoped InnerProductSpace
def complexDirichletOperator (Ω : Set ℂ) (hbdd : Bornology.IsBounded Ω) :
    ComplexDomainL2 Ω →ₗ.[ℂ] ComplexDomainL2 Ω :=
  PolyaBridge.ComplexInverseOperator.operator (complexDirichletResolventZero Ω hbdd)
end DirichletBridge
noncomputable section
namespace PolyaBridge
variable {𝕜 H : Type*} [Field 𝕜] [AddCommGroup H] [Module 𝕜 H]
def partialEigenspace (A : H →ₗ.[𝕜] H) (lam : 𝕜) : Submodule 𝕜 H :=
  (A.toFun - lam • A.domain.subtype).ker.map A.domain.subtype
end PolyaBridge
namespace DirichletBridge
open MeasureTheory Set
open scoped InnerProductSpace
end DirichletBridge
noncomputable section
end
end


