-- Prove2me | solution 1 for LeeDeRhamDegreeZero
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T20:18:30.761461+00:00
-- url     : https://prove2.me/submissions/e41219d7-012c-40e6-b8de-05347c8bb6ba

import Definitions.hex_61.hex_9e.Def_LeeFormsZero
noncomputable section
open Filter Topology
open scoped ContDiff
namespace LeeDeRham

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

theorem closedZero_iff (f : M → ℝ) : ClosedZero E f ↔ IsLocallyConstant f := by
  constructor
  · intro h
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    let e := chartAt E x
    have hx : x ∈ e.source := mem_chart_source E x
    have ho := e.open_target.isOpen_inter_preimage_of_fderiv_eq_zero
      ((h x).1.differentiableOn (by simp)) (fun y hy => (h x).2 y hy) {f x}
    have hm : e x ∈ e.target ∩ (f ∘ e.symm) ⁻¹' {f x} :=
      ⟨e.map_source hx, show f (e.symm (e x)) = f x by rw [e.left_inv hx]⟩
    filter_upwards [e.open_source.mem_nhds hx,
      (e.continuousAt hx).preimage_mem_nhds (ho.mem_nhds hm)] with z hz hz'
    have he : f (e.symm (e z)) = f x := hz'.2
    rwa [e.left_inv hz] at he
  · intro h x
    let e := chartAt E x
    have hl (y : E) (hy : y ∈ e.target) :
        (f ∘ e.symm) =ᶠ[𝓝 y] fun _ => f (e.symm y) :=
      (e.continuousAt_symm hy).eventually (h.eventually_eq _)
    exact ⟨fun y hy => (contDiffAt_const.congr_of_eventuallyEq (hl y hy)).contDiffWithinAt,
      fun y hy => (hl y hy).fderiv_eq.trans (fderiv_const_apply _)⟩

/-- A singular zero-cochain vanishes on the boundary of each singular 1-simplex. -/
def SingularZero (f : M → ℝ) : Prop :=
  ∀ x y : M, Path x y → f y - f x = 0

theorem singularZero_iff [LocallyPathConnectedSpace M] (f : M → ℝ) :
    SingularZero f ↔ IsLocallyConstant f := by
  constructor
  · intro h
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(IsOpen.pathComponent x).mem_nhds (mem_pathComponent_self x)]
      with y hy
    exact sub_eq_zero.mp (h x y (Classical.choice hy))
  · intro h x y p
    have he := (h.comp_continuous p.continuous).apply_eq_of_preconnectedSpace 1 0
    simpa using sub_eq_zero.mpr he

theorem deRham_zero (f : M → ℝ) : ClosedZero E f ↔ SingularZero f := by
  let := ChartedSpace.locallyPathConnectedSpace E M
  rw [closedZero_iff E, singularZero_iff]


/-- The subspace of smooth closed functions, using the coordinate criterion. -/
def deRhamH0 (M : Type*) [TopologicalSpace M] [ChartedSpace E M] :
    Submodule ℝ (M → ℝ) where
  carrier := {f | ClosedZero E f}
  zero_mem' := (deRham_zero E _).mpr fun _ _ _ => sub_self _
  add_mem' {f g} hf hg := by
    apply (deRham_zero E _).mpr
    intro x y p
    simp only [Pi.add_apply, sub_eq_zero.mp ((deRham_zero E f).mp hf x y p),
      sub_eq_zero.mp ((deRham_zero E g).mp hg x y p), sub_self]
  smul_mem' r f hf := by
    apply (deRham_zero E _).mpr
    intro x y p
    simp only [Pi.smul_apply, sub_eq_zero.mp ((deRham_zero E f).mp hf x y p), sub_self]

variable (M : Type*) [TopologicalSpace M]

theorem point_eq {x y : M} (p : Path x y) : point M y = point M x := by
  unfold point
  rw [← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.subset_span ⟨x, y, ⟨p⟩, rfl⟩)

variable [ChartedSpace E M]

def integrate (f : deRhamH0 E M) : H0 M →ₗ[ℝ] ℝ :=
  (boundaries M).liftQ (Finsupp.lift ℝ ℝ M f.val) (by
    apply Submodule.span_le.mpr
    rintro c ⟨x, y, ⟨p⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
    simpa using (deRham_zero E f.val).mp f.property x y p)

@[simp] theorem integrate_point (f : deRhamH0 E M) (x : M) :
    integrate E M f (point M x) = f.val x := by
  change (Finsupp.lift ℝ ℝ M f.val) (Finsupp.single x 1) = f.val x
  simp

theorem dual_ext {a b : H0 M →ₗ[ℝ] ℝ} (h : ∀ x, a (point M x) = b (point M x)) :
    a = b := by
  have he : a.comp (boundaries M).mkQ = b.comp (boundaries M).mkQ := by
    apply Finsupp.lhom_ext'
    intro x
    apply LinearMap.ext_ring
    exact h x
  apply LinearMap.ext
  intro z
  obtain ⟨c, rfl⟩ := (boundaries M).mkQ_surjective z
  exact LinearMap.congr_fun he c

/-- The degree-zero de Rham map, with inverse evaluation on point classes. -/
def comparison : deRhamH0 E M ≃ₗ[ℝ] (H0 M →ₗ[ℝ] ℝ) where
  toFun := integrate E M
  invFun a := ⟨fun x => a (point M x), (deRham_zero E _).mpr fun x y p => by
    rw [point_eq M p, sub_self]⟩
  left_inv f := Subtype.ext (funext (integrate_point E M f))
  right_inv a := dual_ext M fun x => integrate_point E M _ x
  map_add' f g := dual_ext M fun x => by simp
  map_smul' r f := dual_ext M fun x => by simp

end LeeDeRham
end

open LeeDeRham
theorem solution (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :
    ∃ (Z : Submodule ℝ (M → ℝ)) (P : Z ≃ₗ[ℝ] (H0 M →ₗ[ℝ] ℝ)),
      (∀ f, f ∈ Z ↔ ClosedZero E f) ∧ ∀ (f : Z) (x : M), P f (point M x) = f.val x := by
  exact ⟨deRhamH0 E M, comparison E M, fun _ => Iff.rfl, integrate_point E M⟩
