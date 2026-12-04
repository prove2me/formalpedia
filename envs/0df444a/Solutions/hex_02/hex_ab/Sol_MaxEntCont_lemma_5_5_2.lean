-- Prove2me | solution 1 for MaxEntCont.lemma_5_5_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-03T23:47:48.71104+00:00
-- url     : https://prove2.me/submissions/2b42d955-5d6e-44b9-897c-1646320dcca0

import Mathlib
import Definitions.hex_e7.hex_fd.Def_TriangleFace
import Theorems.hex_04.hex_82.Thm_MaxEntCont_fact_5_3
import Theorems.hex_58.hex_7f.Thm_MaxEntCont_lemma_5_5_1

open OAI.CanonicalFace198 MaxEntCont

private lemma mem_openSegment_of_intrinsicInterior {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {x y : X} (hx : x ∈ intrinsicInterior ℝ S) (hy : y ∈ S) :
    ∃ z ∈ S, x ∈ openSegment ℝ y z := by
  rcases mem_intrinsicInterior.mp hx with ⟨x₀, hx₀, rfl⟩
  have hxS : (x₀ : X) ∈ S := by
    have hmem : x₀ ∈ ((↑) : affineSpan ℝ S → X) ⁻¹' S := interior_subset hx₀
    exact hmem
  have hv : (x₀ : X) -ᵥ y ∈ (affineSpan ℝ S).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ hxS hy
  let γ : ℝ → affineSpan ℝ S := fun t =>
    ⟨t • ((x₀ : X) -ᵥ y) +ᵥ (x₀ : X),
      AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hv) x₀.2⟩
  have hγ_cont : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun t : ℝ => t • ((x₀ : X) -ᵥ y) + (x₀ : X)) :=
      (continuous_id.smul continuous_const).add continuous_const
    simpa [vadd_eq_add] using h1
  have hγ0 : γ 0 = x₀ := by ext; simp [γ]
  have hnhds : ((↑) : affineSpan ℝ S → X) ⁻¹' S ∈ nhds (γ 0) := by
    rw [hγ0]
    exact mem_interior_iff_mem_nhds.mp hx₀
  have hpre : γ ⁻¹' (((↑) : affineSpan ℝ S → X) ⁻¹' S) ∈ nhds (0 : ℝ) :=
    hγ_cont.continuousAt.preimage_mem_nhds hnhds
  rcases Metric.mem_nhds_iff.mp hpre with ⟨ε, hε, hball⟩
  set t : ℝ := ε / 2 with ht_def
  have ht_pos : 0 < t := half_pos hε
  have hzS : (γ t : X) ∈ S := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos, ht_def]
    linarith)
  refine ⟨(γ t : X), hzS, t / (1 + t), 1 / (1 + t), by positivity, by positivity, ?_, ?_⟩
  · field_simp; ring
  · have hγt : (γ t : X) = (1 + t) • (x₀ : X) - t • y := by
      simp only [γ, vadd_eq_add, vsub_eq_sub]
      module
    rw [hγt]
    have h1t : (1 + t : ℝ) ≠ 0 := by linarith
    calc
      (t / (1 + t)) • y + (1 / (1 + t)) • ((1 + t) • (x₀ : X) - t • y)
          = (t / (1 + t) - (1 / (1 + t)) * t) • y + ((1 / (1 + t)) * (1 + t)) • (x₀ : X) := by
              module
      _ = (0 : ℝ) • y + (1 : ℝ) • (x₀ : X) := by
              congr 1
              · congr 1; field_simp; ring
              · congr 1; field_simp
      _ = (x₀ : X) := by simp

theorem solution {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (K : Set X) (hKc : IsCompact K) (hKv : Convex ℝ K) (f : X →ₗ[ℝ] Y)
    (w : Y) (hw : w ∈ f '' K) (v : X) (hv : v ∈ intrinsicInterior ℝ (K ∩ f ⁻¹' {w})) :
    f '' minFace K v = minFace (f '' K) w := by
  have hv_mem : v ∈ K ∩ f ⁻¹' {w} := intrinsicInterior_subset hv
  have hvK : v ∈ K := hv_mem.1
  have hfv : f v = w := hv_mem.2
  apply Set.Subset.antisymm
  · exact MaxEntCont.lemma_5_5_1 K hKc hKv f w hw v hvK hfv
  · intro y' hy'
    have hf53_w := MaxEntCont.fact_5_3 (f '' K) (hKv.linear_image f) w hw
    have hw_ri : w ∈ intrinsicInterior ℝ (minFace (f '' K) w) := hf53_w.2.1
    have hFw_sub : minFace (f '' K) w ⊆ f '' K := hf53_w.1.2.1
    rcases mem_openSegment_of_intrinsicInterior hw_ri hy' with ⟨z', hz', hw_seg⟩
    rcases hFw_sub hy' with ⟨y₀, hy₀K, rfl⟩
    rcases hFw_sub hz' with ⟨z₀, hz₀K, rfl⟩
    rcases hw_seg with ⟨a, b, ha, hb, hab, hw_eq⟩
    set v₀ : X := a • y₀ + b • z₀
    have hv₀K : v₀ ∈ K := hKv hy₀K hz₀K (le_of_lt ha) (le_of_lt hb) hab
    have hfv₀ : f v₀ = w := by
      simp only [v₀, map_add, map_smul, hw_eq]
    have hv₀_fib : v₀ ∈ K ∩ f ⁻¹' {w} := ⟨hv₀K, hfv₀⟩
    rcases mem_openSegment_of_intrinsicInterior hv hv₀_fib with ⟨v₁, hv₁_fib, hv_seg⟩
    have hf53_v := MaxEntCont.fact_5_3 K hKv v hvK
    have hv_ext : IsExtreme ℝ K (minFace K v) := hf53_v.1.2
    have hv_in : v ∈ minFace K v := intrinsicInterior_subset hf53_v.2.1
    have hv₀_in : v₀ ∈ minFace K v := hv_ext.left_mem_of_mem_openSegment hv₀K hv₁_fib.1 hv_in hv_seg
    have hv₀_seg : v₀ ∈ openSegment ℝ y₀ z₀ := ⟨a, b, ha, hb, hab, rfl⟩
    have hy₀_in : y₀ ∈ minFace K v := hv_ext.left_mem_of_mem_openSegment hy₀K hz₀K hv₀_in hv₀_seg
    exact ⟨y₀, hy₀_in, rfl⟩
