-- Prove2me | solution 2 for FiniteEnergyPlane.exists_fredholm_cover_puncturedDisk_of_family
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-13T22:33:41.040862+00:00
-- url     : https://prove2.me/submissions/7ed811d2-6236-4b47-8afa-129e42206c40
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_57.hex_8e.Def_FredholmBanach_Setting
import Theorems.hex_9b.hex_2c.Thm_FiniteEnergyPlane_exists_countable_loopClose_cover_puncturedDisk
import Theorems.hex_d4.hex_d2.Thm_FiniteEnergyPlane_exists_fredholm_chart_loopClose_puncturedDisk



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- A bundled chart: a separable Banach space `E`, a Banach space `Z`, a set `U ⊆ Λ × E`, a map `F`. -/
structure M15LChart (Λ : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] where
  E : Type
  Z : Type
  iE1 : NormedAddCommGroup E
  iE2 : NormedSpace ℝ E
  iE3 : CompleteSpace E
  iE4 : TopologicalSpace.SeparableSpace E
  iZ1 : NormedAddCommGroup Z
  iZ2 : NormedSpace ℝ Z
  iZ3 : CompleteSpace Z
  U : Set (Λ × E)
  F : Λ × E → Z

attribute [instance] M15LChart.iE1 M15LChart.iE2 M15LChart.iE3 M15LChart.iE4 M15LChart.iZ1
  M15LChart.iZ2 M15LChart.iZ3

/-- The chart is open, `C¹`, and regular with negative index at every zero. -/
def M15LChart.Good {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (c : M15LChart Λ) : Prop :=
  IsOpen c.U ∧ ContDiffOn ℝ 1 c.F c.U ∧
    ∀ q ∈ c.U, c.F q = 0 →
      (fderiv ℝ c.F q).range = ⊤ ∧
        ((fderiv ℝ c.F q).comp (ContinuousLinearMap.inr ℝ Λ c.E)).IsFredholm ∧
        FredholmBanach.index ((fderiv ℝ c.F q).comp (ContinuousLinearMap.inr ℝ Λ c.E)) < 0

/-- The empty chart. -/
noncomputable def M15LChart.empty (Λ : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] : M15LChart Λ :=
  ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ∅, fun _ => 0⟩

theorem M15LChart.empty_good (Λ : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] :
    (M15LChart.empty Λ).Good :=
  ⟨isOpen_empty, contDiffOn_empty, fun _ hq => absurd hq (Set.notMem_empty _)⟩

theorem exists_fredholm_cover_puncturedDisk_of_family_aux' (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (hrich : ∀ p : Λ, ‖p‖ < δ → ∀ A : V 1 → V 1 →L[ℝ] V 1, ContDiff ℝ ∞ A →
      (∀ x ∈ energySurface H, ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
        IsInXi H x (A x v) ∧ A x (J p x v) = -(J p x (A x v)) ∧
          omega0 (A x v) (J p x w) + omega0 (J p x v) (A x w) = 0) →
      ∀ ε : ℝ, 0 < ε → ∃ q : Λ, ∀ x ∈ energySurface H, ∀ v : V 1, IsInXi H x v →
        ‖fderiv ℝ (fun p' : Λ => J p' x) p q v - A x v‖ ≤ ε * ‖v‖) :
    ∃ (E Z : ℕ → Type) (_ : ∀ i, NormedAddCommGroup (E i)) (_ : ∀ i, NormedSpace ℝ (E i))
      (_ : ∀ i, CompleteSpace (E i)) (_ : ∀ i, TopologicalSpace.SeparableSpace (E i))
      (_ : ∀ i, NormedAddCommGroup (Z i)) (_ : ∀ i, NormedSpace ℝ (Z i))
      (_ : ∀ i, CompleteSpace (Z i))
      (U : ∀ i, Set (Λ × E i)) (F : ∀ i, Λ × E i → Z i),
      (∀ i, IsOpen (U i)) ∧ (∀ i, ContDiffOn ℝ 1 (F i) (U i)) ∧
      (∀ i, ∀ q ∈ U i, F i q = 0 →
        (fderiv ℝ (F i) q).range = ⊤ ∧
          ((fderiv ℝ (F i) q).comp (ContinuousLinearMap.inr ℝ Λ (E i))).IsFredholm ∧
          FredholmBanach.index ((fderiv ℝ (F i) q).comp (ContinuousLinearMap.inr ℝ Λ (E i)))
            < 0) ∧
      ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1), Γ.Nonempty →
        IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
        0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
        (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
        ∃ i, ∃ x : E i, (p, x) ∈ U i ∧ F i (p, x) = 0 := by
  classical
  -- the punctured disks to be covered
  let B : Set (Λ × Finset ℂ × (ℂ → V 1)) := {b |
    ‖b.1‖ < δ ∧ b.2.1.Nonempty ∧ IsDiskCurve H (J b.1) e z₀ (ball 0 ρ) b.2.1 b.2.2 ∧
      IsEmbeddedOnDisk b.2.1 b.2.2 ∧ 0 < dlambdaEnergy H (ball 0 1 \ b.2.1) b.2.2 ∧
      (∀ z ∈ b.2.1, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H b.2.2 (cylEndAt z) Q (-1))}
  -- a chart and a capture radius at every bad disk
  have hch : ∀ b ∈ B, ∃ c : M15LChart Λ, c.Good ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → η ≤ ε →
      ∀ b' ∈ B, ‖b'.1 - b.1‖ < η →
      (∃ σ : b'.2.1 ≃ b.2.1, (∀ z : b'.2.1, dist (z : ℂ) (σ z : ℂ) < η) ∧
        ∀ z : b'.2.1, ∀ τ t : ℝ, Real.exp (-(2 * π * τ)) < 2 * η →
          dist (aCoord H (b'.2.2 (cylEndAt z τ t)), proj H (b'.2.2 (cylEndAt z τ t)))
            (aCoord H (b.2.2 (cylEndAt (σ z) τ t)), proj H (b.2.2 (cylEndAt (σ z) τ t))) < η) →
      (∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ b'.2.1 ∪ b.2.1, η ≤ dist z w) →
        dist (aCoord H (b'.2.2 z), proj H (b'.2.2 z)) (aCoord H (b.2.2 z), proj H (b.2.2 z)) < η) →
      (∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) b'.2.2 c ∧
        HasDiskBoundary e z₀ (ball 0 ρ) b.2.2 c₀ ∧ ∀ t, dist (c t) (c₀ t) < η) →
      ∃ x : c.E, (b'.1, x) ∈ c.U ∧ c.F (b'.1, x) = 0 := by
    rintro ⟨p₀, Γ₀, u₀⟩ hb₀
    obtain ⟨E, Z, i1, i2, i3, i4, i5, i6, i7, U, F, hU, hF, hz, ε, hε, hcap⟩ :=
      exists_fredholm_chart_loopClose_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth hrich
        p₀ hb₀.1 Γ₀ u₀ hb₀.2.1 hb₀.2.2.1 hb₀.2.2.2.1 hb₀.2.2.2.2.1 hb₀.2.2.2.2.2
    refine ⟨⟨E, Z, i1, i2, i3, i4, i5, i6, i7, U, F⟩, ⟨hU, hF, hz⟩, ε, hε, ?_⟩
    rintro η hη hηε ⟨p, Γ, u⟩ hb hpp hends hfar hloop
    exact hcap η hη hηε p hb.1 Γ u hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2 hpp hends
      hfar hloop
  haveI : Nonempty (M15LChart Λ) := ⟨M15LChart.empty Λ⟩
  choose! ch hchG ε hεpos hcap using hch
  -- the boundary loop of each disk
  let L : Λ × Finset ℂ × (ℂ → V 1) → ℝ → ℂ :=
    fun b => Classical.epsilon (fun c => HasDiskBoundary e z₀ (ball 0 ρ) b.2.2 c)
  have hLb : ∀ b ∈ B, HasDiskBoundary e z₀ (ball 0 ρ) b.2.2 (L b) :=
    fun b hb => Classical.epsilon_spec hb.2.2.1.2.2.2.2.2
  have hL : ∀ b ∈ B, Continuous (L b) ∧ Function.Periodic (L b) 1 := by
    intro b hb
    obtain ⟨hc, hper, -⟩ := (hLb b hb).2
    refine ⟨?_, fun t => ?_⟩
    · have h2 : Continuous (fun t => (L b t - z₀) + z₀) := hc.add continuous_const
      simpa using h2
    simpa using hper t
  -- a countable set of base disks whose capture neighbourhoods cover
  obtain ⟨S, hSB, hSc, hScov⟩ := exists_countable_loopClose_cover_puncturedDisk H hH C
    (fun Q hQT => (hQ Q hQT).1) B
    (fun b hb => ⟨hb.2.2.1.1, hb.2.2.1.2.1.continuousOn, hb.2.2.1.2.2.1, hb.2.2.2.2.2⟩) L hL ε hεpos
  by_cases hS : S.Nonempty
  · obtain ⟨sd, hsd⟩ := hSc.exists_eq_range hS
    have hsdB : ∀ i, sd i ∈ B := fun i => hSB (hsd ▸ Set.mem_range_self i)
    refine ⟨fun i => (ch (sd i)).E, fun i => (ch (sd i)).Z, fun i => (ch (sd i)).iE1,
      fun i => (ch (sd i)).iE2, fun i => (ch (sd i)).iE3, fun i => (ch (sd i)).iE4,
      fun i => (ch (sd i)).iZ1, fun i => (ch (sd i)).iZ2, fun i => (ch (sd i)).iZ3,
      fun i => (ch (sd i)).U, fun i => (ch (sd i)).F, fun i => (hchG _ (hsdB i)).1,
      fun i => (hchG _ (hsdB i)).2.1, fun i => (hchG _ (hsdB i)).2.2, ?_⟩
    intro p hp Γ u hΓ hu hemb hpos hend
    have hb : (p, Γ, u) ∈ B := ⟨hp, hΓ, hu, hemb, hpos, hend⟩
    obtain ⟨s, hs, η, hη, hηε, hpp, hends, hfar, hloop⟩ := hScov _ hb
    rw [hsd] at hs
    obtain ⟨i, rfl⟩ := hs
    exact ⟨i, hcap _ (hsdB i) η hη hηε _ hb hpp hends hfar
      ⟨L (p, Γ, u), L (sd i), hLb _ hb, hLb _ (hsdB i), hloop⟩⟩
  · refine ⟨fun _ => (M15LChart.empty Λ).E, fun _ => (M15LChart.empty Λ).Z,
      fun _ => (M15LChart.empty Λ).iE1, fun _ => (M15LChart.empty Λ).iE2,
      fun _ => (M15LChart.empty Λ).iE3, fun _ => (M15LChart.empty Λ).iE4,
      fun _ => (M15LChart.empty Λ).iZ1, fun _ => (M15LChart.empty Λ).iZ2,
      fun _ => (M15LChart.empty Λ).iZ3, fun _ => (M15LChart.empty Λ).U,
      fun _ => (M15LChart.empty Λ).F, fun _ => (M15LChart.empty_good Λ).1,
      fun _ => (M15LChart.empty_good Λ).2.1, fun _ => (M15LChart.empty_good Λ).2.2, ?_⟩
    intro p hp Γ u hΓ hu hemb hpos hend
    obtain ⟨s, hs, -⟩ := hScov (p, Γ, u) ⟨hp, hΓ, hu, hemb, hpos, hend⟩
    exact absurd ⟨s, hs⟩ hS

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (hrich : ∀ p : Λ, ‖p‖ < δ → ∀ A : V 1 → V 1 →L[ℝ] V 1, ContDiff ℝ ∞ A →
      (∀ x ∈ energySurface H, ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
        IsInXi H x (A x v) ∧ A x (J p x v) = -(J p x (A x v)) ∧
          omega0 (A x v) (J p x w) + omega0 (J p x v) (A x w) = 0) →
      ∀ ε : ℝ, 0 < ε → ∃ q : Λ, ∀ x ∈ energySurface H, ∀ v : V 1, IsInXi H x v →
        ‖fderiv ℝ (fun p' : Λ => J p' x) p q v - A x v‖ ≤ ε * ‖v‖) :
    ∃ (E Z : ℕ → Type) (_ : ∀ i, NormedAddCommGroup (E i)) (_ : ∀ i, NormedSpace ℝ (E i))
      (_ : ∀ i, CompleteSpace (E i)) (_ : ∀ i, TopologicalSpace.SeparableSpace (E i))
      (_ : ∀ i, NormedAddCommGroup (Z i)) (_ : ∀ i, NormedSpace ℝ (Z i))
      (_ : ∀ i, CompleteSpace (Z i))
      (U : ∀ i, Set (Λ × E i)) (F : ∀ i, Λ × E i → Z i),
      (∀ i, IsOpen (U i)) ∧ (∀ i, ContDiffOn ℝ 1 (F i) (U i)) ∧
      (∀ i, ∀ q ∈ U i, F i q = 0 →
        (fderiv ℝ (F i) q).range = ⊤ ∧
          ((fderiv ℝ (F i) q).comp (ContinuousLinearMap.inr ℝ Λ (E i))).IsFredholm ∧
          FredholmBanach.index ((fderiv ℝ (F i) q).comp (ContinuousLinearMap.inr ℝ Λ (E i)))
            < 0) ∧
      ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1), Γ.Nonempty →
        IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
        0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
        (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
        ∃ i, ∃ x : E i, (p, x) ∈ U i ∧ F i (p, x) = 0 :=
  exists_fredholm_cover_puncturedDisk_of_family_aux' H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth hrich
