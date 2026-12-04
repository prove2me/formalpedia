-- Prove2me | solution 1 for MaxEntCont.fact_5_4
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-03T23:59:34.433099+00:00
-- url     : https://prove2.me/submissions/83cb11f7-576b-423c-93a9-c3e12108373e

import Mathlib
import Definitions.hex_e7.hex_fd.Def_TriangleFace
import Definitions.hex_df.hex_e7.Def_MaxEntCont_faceDim
import Definitions.hex_0c.hex_64.Def_MaxEntCont_IsStable
import Definitions.hex_55.hex_38.Def_MaxEntCont_IsLowerSemicontinuousFaceFunction
import Theorems.hex_04.hex_82.Thm_MaxEntCont_fact_5_3
import Theorems.hex_f2.hex_34.Thm_MaxEntCont_theorem_5_6_two_of_one

open OAI.CanonicalFace198 MaxEntCont Filter Topology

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
    rw [hγ0]; exact mem_interior_iff_mem_nhds.mp hx₀
  have hpre : γ ⁻¹' (((↑) : affineSpan ℝ S → X) ⁻¹' S) ∈ nhds (0 : ℝ) :=
    hγ_cont.continuousAt.preimage_mem_nhds hnhds
  rcases Metric.mem_nhds_iff.mp hpre with ⟨ε, hε, hball⟩
  set t : ℝ := ε / 2 with ht_def
  have ht_pos : 0 < t := half_pos hε
  have hzS : (γ t : X) ∈ S := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos, ht_def]; linarith)
  refine ⟨(γ t : X), hzS, t / (1 + t), 1 / (1 + t), by positivity, by positivity, ?_, ?_⟩
  · field_simp; ring
  · have hγt : (γ t : X) = (1 + t) • (x₀ : X) - t • y := by
      simp only [γ, vadd_eq_add, vsub_eq_sub]; module
    rw [hγt]
    have h1t : (1 + t : ℝ) ≠ 0 := by linarith
    have hc1 : t / (1 + t) - (1 / (1 + t)) * t = 0 := by field_simp; ring
    have hc2 : (1 / (1 + t)) * (1 + t) = 1 := by field_simp
    calc
      (t / (1 + t)) • y + (1 / (1 + t)) • ((1 + t) • (x₀ : X) - t • y)
          = (t / (1 + t) - (1 / (1 + t)) * t) • y + ((1 / (1 + t)) * (1 + t)) • (x₀ : X) := by
              module
      _ = (0 : ℝ) • y + (1 : ℝ) • (x₀ : X) := by rw [hc1, hc2]
      _ = (x₀ : X) := by simp

private lemma midpoint_mem_openSegment' {X : Type*} [AddCommGroup X] [Module ℝ X] (u v : X) :
    midpoint ℝ u v ∈ openSegment ℝ u v := by
  refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
  rw [midpoint_eq_smul_add, invOf_eq_inv]
  module

private lemma implication_1_to_2 {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {C : Set X} (hCv : Convex ℝ C) (hStab : IsStable C) :
    IsLowerSemicontinuousFaceFunction C := by
  have hind : ∀ k : ℕ, ∀ (G : Set X), IsOpen G → ∀ (y : X), y ∈ G ∩ C → ∀ (z : X), z ∈ C →
      ∀ (t : ℝ), 0 < t → t < 1 → (1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ 1 - t →
      ∃ W : Set X, IsOpen W ∧ (1 - t) • y + t • z ∈ W ∧
        ∀ x' ∈ W ∩ C, (G ∩ minFace C x').Nonempty := by
    intro k
    induction k with
    | zero =>
      intro G hG y hy z hz t ht0 ht1 hle
      have ht_half : t ≤ 1 / 2 := by norm_num at hle; linarith
      set z' : X := (1 - 2 * t) • y + (2 * t) • z
      have hz'C : z' ∈ C := hCv hy.2 hz (by linarith) (by linarith) (by ring)
      have hmid : midpoint ℝ y z' = (1 - t) • y + t • z := by
        rw [midpoint_eq_smul_add, invOf_eq_inv]
        dsimp only [z']
        module
      rcases hStab G Set.univ hG isOpen_univ with ⟨W, hW_open, hW_eq⟩
      have hxW : (1 - t) • y + t • z ∈ W ∩ C := by
        rw [← hW_eq]
        exact ⟨(y, z'), ⟨hy, ⟨Set.mem_univ _, hz'C⟩⟩, hmid⟩
      refine ⟨W, hW_open, hxW.1, ?_⟩
      intro x' hx'
      rw [← hW_eq] at hx'
      rcases hx' with ⟨⟨u, v⟩, ⟨hu, ⟨_, hvC⟩⟩, huv⟩
      have hx'C : x' ∈ C := by
        rw [← huv]
        exact hCv.midpoint_mem hu.2 hvC
      have hf53 := MaxEntCont.fact_5_3 C hCv x' hx'C
      have hx'_in : x' ∈ minFace C x' := intrinsicInterior_subset hf53.2.1
      have hu_in : u ∈ minFace C x' :=
        hf53.1.2.left_mem_of_mem_openSegment hu.2 hvC hx'_in (huv ▸ midpoint_mem_openSegment' u v)
      exact ⟨u, hu.1, hu_in⟩
    | succ k ih =>
      intro G hG y hy z hz t ht0 ht1 hle
      by_cases ht_half : t ≤ 1 / 2
      · set z' : X := (1 - 2 * t) • y + (2 * t) • z
        have hz'C : z' ∈ C := hCv hy.2 hz (by linarith) (by linarith) (by ring)
        have hmid : midpoint ℝ y z' = (1 - t) • y + t • z := by
          rw [midpoint_eq_smul_add, invOf_eq_inv]
          dsimp only [z']
          module
        rcases hStab G Set.univ hG isOpen_univ with ⟨W, hW_open, hW_eq⟩
        have hxW : (1 - t) • y + t • z ∈ W ∩ C := by
          rw [← hW_eq]
          exact ⟨(y, z'), ⟨hy, ⟨Set.mem_univ _, hz'C⟩⟩, hmid⟩
        refine ⟨W, hW_open, hxW.1, ?_⟩
        intro x' hx'
        rw [← hW_eq] at hx'
        rcases hx' with ⟨⟨u, v⟩, ⟨hu, ⟨_, hvC⟩⟩, huv⟩
        have hx'C : x' ∈ C := by rw [← huv]; exact hCv.midpoint_mem hu.2 hvC
        have hf53 := MaxEntCont.fact_5_3 C hCv x' hx'C
        have hx'_in : x' ∈ minFace C x' := intrinsicInterior_subset hf53.2.1
        have hu_in : u ∈ minFace C x' :=
          hf53.1.2.left_mem_of_mem_openSegment hu.2 hvC hx'_in (huv ▸ midpoint_mem_openSegment' u v)
        exact ⟨u, hu.1, hu_in⟩
      · push Not at ht_half
        rcases hStab G Set.univ hG isOpen_univ with ⟨G₁, hG₁_open, hG₁_eq⟩
        set y₁ : X := midpoint ℝ y z
        have hy₁ : y₁ ∈ G₁ ∩ C := by
          rw [← hG₁_eq]
          exact ⟨(y, z), ⟨hy, ⟨Set.mem_univ _, hz⟩⟩, rfl⟩
        set t₁ : ℝ := 2 * t - 1
        have ht₁0 : 0 < t₁ := by linarith
        have ht₁1 : t₁ < 1 := by linarith
        have hle₁ : (1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ 1 - t₁ := by
          have hpow : (2 : ℝ) ^ (k + 1 + 1) = (2 : ℝ) ^ (k + 1) * 2 := pow_succ _ _
          have h1 : 1 - t₁ = 2 * (1 - t) := by dsimp only [t₁]; ring
          rw [h1]
          have h2 : (1 : ℝ) / (2 : ℝ) ^ (k + 1) = 2 * ((1 : ℝ) / (2 : ℝ) ^ (k + 1 + 1)) := by
            rw [hpow]; ring
          rw [h2]
          linarith
        have hcomb : (1 - t₁) • y₁ + t₁ • z = (1 - t) • y + t • z := by
          dsimp only [t₁, y₁]
          rw [midpoint_eq_smul_add, invOf_eq_inv]
          module
        rcases ih G₁ hG₁_open y₁ hy₁ z hz t₁ ht₁0 ht₁1 hle₁ with ⟨W, hW_open, hxW, hW_prop⟩
        rw [hcomb] at hxW
        refine ⟨W, hW_open, hxW, ?_⟩
        intro x' hx'
        rcases hW_prop x' hx' with ⟨u₁, hu₁G₁, hu₁F⟩
        have hf53 := MaxEntCont.fact_5_3 C hCv x' hx'.2
        have hu₁C : u₁ ∈ C := hf53.1.2.1 hu₁F
        have hu₁_mem : u₁ ∈ G₁ ∩ C := ⟨hu₁G₁, hu₁C⟩
        rw [← hG₁_eq] at hu₁_mem
        rcases hu₁_mem with ⟨⟨u, v⟩, ⟨hu, ⟨_, hvC⟩⟩, huv⟩
        have hu_in : u ∈ minFace C x' :=
          hf53.1.2.left_mem_of_mem_openSegment hu.2 hvC hu₁F (huv ▸ midpoint_mem_openSegment' u v)
        exact ⟨u, hu.1, hu_in⟩
  intro x hx G hG ⟨y, hyG, hyF⟩
  have hf53 := MaxEntCont.fact_5_3 C hCv x hx
  have hx_ri : x ∈ intrinsicInterior ℝ (minFace C x) := hf53.2.1
  rcases mem_openSegment_of_intrinsicInterior hx_ri hyF with ⟨z, hzF, hx_seg⟩
  rcases hx_seg with ⟨a, b, ha, hb, hab, hx_eq⟩
  have hyC : y ∈ C := hf53.1.2.1 hyF
  have hzC : z ∈ C := hf53.1.2.1 hzF
  rcases exists_pow_lt_of_lt_one ha (by norm_num : (1 / 2 : ℝ) < 1) with ⟨k, hk⟩
  have hle : (1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ 1 - b := by
    have ha_eq : 1 - b = a := by linarith
    rw [ha_eq]
    calc
      (1 : ℝ) / (2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ (k + 1) := by rw [one_div_pow]
      _ = (1 / 2 : ℝ) ^ k * (1 / 2) := pow_succ _ _
      _ ≤ (1 / 2 : ℝ) ^ k := by
        have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
        linarith
      _ ≤ a := le_of_lt hk
  have hx_eq' : (1 - b) • y + b • z = x := by
    rw [show (1 - b : ℝ) = a by linarith]
    exact hx_eq
  rcases hind k G hG y ⟨hyG, hyC⟩ z hzC b hb (by linarith) hle with ⟨W, hW_open, hxW, hW_prop⟩
  rw [hx_eq'] at hxW
  have hmem_nhds : W ∩ C ∈ 𝓝[C] x := mem_nhdsWithin.mpr ⟨W, hW_open, hxW, Set.Subset.rfl⟩
  exact Filter.eventually_of_mem hmem_nhds hW_prop

private lemma implication_2_to_3 {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {C : Set X} (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hlsc : IsLowerSemicontinuousFaceFunction C) :
    LowerSemicontinuousOn (fun x => faceDim C x) C := by
  intro x hx a ha
  dsimp only at ha
  by_contra hnot
  change ¬ ({x' : X | a < faceDim C x'} ∈ 𝓝[C] x) at hnot
  rw [Metric.mem_nhdsWithin_iff] at hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ y ∈ C, dist y x < (1 : ℝ) / (n + 1 : ℝ) ∧ faceDim C y ≤ a := by
    intro n
    rcases Set.not_subset.mp (hnot ((1 : ℝ) / (n + 1 : ℝ)) (by positivity)) with
      ⟨y, ⟨hdist, hyC⟩, hle⟩
    exact ⟨y, hyC, hdist, not_lt.mp hle⟩
  choose xs hxs hdist hle using hex
  have hlim : Tendsto xs atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases exists_nat_one_div_lt hε with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    calc
      dist (xs n) x < (1 : ℝ) / (n + 1 : ℝ) := hdist n
      _ ≤ (1 : ℝ) / (N + 1 : ℝ) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.add_le_add_right hn 1
      _ < ε := hN
  have h1 : ∀ O : Set X, IsOpen O → (O ∩ minFace C x).Nonempty →
      ∀ᶠ i in atTop, (O ∩ minFace C (xs i)).Nonempty := by
    intro O hO hne
    have hnhds := hlsc x hx O hO hne
    have hxs_nhds : Tendsto xs atTop (𝓝[C] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within xs hlim
        (Filter.Eventually.of_forall hxs)
    exact hxs_nhds.eventually hnhds
  have hliminf := MaxEntCont.theorem_5_6_two_of_one C hCc hCv x hx xs hxs hlim h1
  have hupper : Filter.liminf (fun i => (faceDim C (xs i) : ℕ∞)) atTop ≤ (a : ℕ∞) := by
    refine Filter.liminf_le_of_frequently_le' ?_
    exact Filter.Frequently.of_forall (fun i => by exact_mod_cast hle i)
  have hle_a : (faceDim C x : ℕ∞) ≤ (a : ℕ∞) := le_trans hliminf hupper
  have hle_a' : faceDim C x ≤ a := by exact_mod_cast hle_a
  omega

private lemma isClosed_minFace {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {C : Set X} (hCc : IsClosed C) (hCv : Convex ℝ C) {x : X} (hx : x ∈ C) :
    IsClosed (minFace C x) := by
  have hf53 := MaxEntCont.fact_5_3 C hCv x hx
  have hmin_sub : minFace C x ⊆ C := hf53.1.2.1
  have hx_ri : x ∈ intrinsicInterior ℝ (minFace C x) := hf53.2.1
  have hx_min : x ∈ minFace C x := intrinsicInterior_subset hx_ri
  rw [← closure_subset_iff_isClosed]
  intro z hz
  have hzC : z ∈ C := hCc.closure_subset (closure_mono hmin_sub hz)
  have hA_closed : IsClosed (affineSpan ℝ (minFace C x) : Set X) :=
    AffineSubspace.closed_of_finiteDimensional _
  have hzA : z ∈ affineSpan ℝ (minFace C x) :=
    hA_closed.closure_subset (closure_mono (subset_affineSpan ℝ _) hz)
  rcases mem_intrinsicInterior.mp hx_ri with ⟨x₀, hx₀, hx₀_eq⟩
  have hv : z -ᵥ (x₀ : X) ∈ (affineSpan ℝ (minFace C x)).direction :=
    AffineSubspace.vsub_mem_direction hzA x₀.2
  let γ : ℝ → affineSpan ℝ (minFace C x) := fun t =>
    ⟨(-t) • (z -ᵥ (x₀ : X)) +ᵥ (x₀ : X),
      AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ (-t) hv) x₀.2⟩
  have hγ_cont : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun t : ℝ => (-t) • (z -ᵥ (x₀ : X)) + (x₀ : X)) :=
      (continuous_id.neg.smul continuous_const).add continuous_const
    simpa [vadd_eq_add] using h1
  have hγ0 : γ 0 = x₀ := by ext; simp [γ]
  have hpre : γ ⁻¹' (((↑) : affineSpan ℝ (minFace C x) → X) ⁻¹' minFace C x) ∈ nhds (0 : ℝ) :=
    hγ_cont.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact mem_interior_iff_mem_nhds.mp hx₀)
  rcases Metric.mem_nhds_iff.mp hpre with ⟨ε, hε, hball⟩
  set t : ℝ := ε / 2 with ht_def
  have ht_pos : 0 < t := half_pos hε
  have hwF : (γ t : X) ∈ minFace C x := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos, ht_def]; linarith)
  have hwC : (γ t : X) ∈ C := hmin_sub hwF
  have hx_seg : x ∈ openSegment ℝ (γ t : X) z := by
    refine ⟨1 / (1 + t), t / (1 + t), by positivity, by positivity, ?_, ?_⟩
    · field_simp
    · have hγt : (γ t : X) = (1 + t) • x - t • z := by
        simp only [γ, hx₀_eq, vadd_eq_add, vsub_eq_sub]; module
      rw [hγt]
      have h1t : (1 + t : ℝ) ≠ 0 := by linarith
      have hc1 : (1 / (1 + t)) * (1 + t) = 1 := by field_simp
      have hc2 : t / (1 + t) - (1 / (1 + t)) * t = 0 := by field_simp; ring
      calc
        (1 / (1 + t)) • ((1 + t) • x - t • z) + (t / (1 + t)) • z
            = ((1 / (1 + t)) * (1 + t)) • x + (t / (1 + t) - (1 / (1 + t)) * t) • z := by module
        _ = (1 : ℝ) • x + (0 : ℝ) • z := by rw [hc1, hc2]
        _ = x := by simp
  exact hf53.1.2.right_mem_of_mem_openSegment hwC hzC hx_min hx_seg

private lemma intrinsicInterior_mono_of_affineSpan_eq {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S₁ S₂ : Set X} (hsub : S₁ ⊆ S₂) (hA : affineSpan ℝ S₁ = affineSpan ℝ S₂) :
    intrinsicInterior ℝ S₁ ⊆ intrinsicInterior ℝ S₂ := by
  intro x hx
  rcases mem_intrinsicInterior.mp hx with ⟨x₀, hx₀, rfl⟩
  let e : affineSpan ℝ S₁ ≃ₜ affineSpan ℝ S₂ := Homeomorph.setCongr (congrArg SetLike.coe hA)
  refine mem_intrinsicInterior.mpr ⟨e x₀, ?_, rfl⟩
  have h1 : e x₀ ∈ interior (e '' (((↑) : affineSpan ℝ S₁ → X) ⁻¹' S₁)) := by
    rw [← e.image_interior]
    exact Set.mem_image_of_mem e hx₀
  refine interior_mono ?_ h1
  rintro q ⟨p, hp, rfl⟩
  exact hsub hp

private lemma faceDim_lt_of_not_intrinsicInterior {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {C : Set X} (hCv : Convex ℝ C) {x y : X} (hx : x ∈ C)
    (hyF : y ∈ minFace C x) (hy_not_ri : y ∉ intrinsicInterior ℝ (minFace C x)) :
    faceDim C y < faceDim C x := by
  have hf53_x := MaxEntCont.fact_5_3 C hCv x hx
  have hyC : y ∈ C := hf53_x.1.2.1 hyF
  have hf53_y := MaxEntCont.fact_5_3 C hCv y hyC
  have hsub : minFace C y ⊆ minFace C x :=
    Set.sInter_subset_of_mem ⟨hf53_x.1.1, hf53_x.1.2, hyF⟩
  have hV_le : vectorSpan ℝ (minFace C y) ≤ vectorSpan ℝ (minFace C x) :=
    vectorSpan_mono ℝ hsub
  have hle : faceDim C y ≤ faceDim C x := Submodule.finrank_mono hV_le
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hV_eq : vectorSpan ℝ (minFace C y) = vectorSpan ℝ (minFace C x) :=
    Submodule.eq_of_le_of_finrank_eq hV_le heq
  have hA_le : affineSpan ℝ (minFace C y) ≤ affineSpan ℝ (minFace C x) :=
    affineSpan_mono ℝ hsub
  have hA_eq : affineSpan ℝ (minFace C y) = affineSpan ℝ (minFace C x) := by
    apply le_antisymm hA_le
    intro z hz
    have hy_in_y : y ∈ affineSpan ℝ (minFace C y) :=
      subset_affineSpan ℝ _ (intrinsicInterior_subset hf53_y.2.1)
    have hy_in_x : y ∈ affineSpan ℝ (minFace C x) := subset_affineSpan ℝ _ hyF
    have hzy : z -ᵥ y ∈ (affineSpan ℝ (minFace C x)).direction :=
      AffineSubspace.vsub_mem_direction hz hy_in_x
    rw [direction_affineSpan, ← hV_eq, ← direction_affineSpan] at hzy
    have hmem := AffineSubspace.vadd_mem_of_mem_direction hzy hy_in_y
    simpa [vsub_vadd] using hmem
  exact hy_not_ri (intrinsicInterior_mono_of_affineSpan_eq hsub hA_eq hf53_y.2.1)

private lemma combo_mem_intrinsicInterior {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Set X} (hFv : Convex ℝ F) {x u : X}
    (hx : x ∈ intrinsicInterior ℝ F) (hu : u ∈ F)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • x + b • u ∈ intrinsicInterior ℝ F := by
  rcases mem_intrinsicInterior.mp hx with ⟨x₀, hx₀, hx₀_eq⟩
  have hxF : x ∈ F := by
    have hmem : x₀ ∈ ((↑) : affineSpan ℝ F → X) ⁻¹' F := interior_subset hx₀
    exact hx₀_eq ▸ hmem
  have hyF : a • x + b • u ∈ F := hFv hxF hu (le_of_lt ha) hb hab
  let y₀ : affineSpan ℝ F := ⟨a • x + b • u, subset_affineSpan ℝ F hyF⟩
  have huA : u ∈ affineSpan ℝ F := subset_affineSpan ℝ F hu
  let g : affineSpan ℝ F → affineSpan ℝ F := fun p =>
    ⟨a⁻¹ • ((p : X) -ᵥ u) +ᵥ u,
      AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ a⁻¹ (AffineSubspace.vsub_mem_direction p.2 huA)) huA⟩
  have hg_cont : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun p : affineSpan ℝ F => a⁻¹ • ((p : X) - u) + u) :=
      (continuous_const.smul (continuous_subtype_val.sub continuous_const)).add continuous_const
    simpa [vadd_eq_add, vsub_eq_sub] using h1
  have hgy₀ : g y₀ = x₀ := by
    apply Subtype.ext
    rw [hx₀_eq]
    have ha_ne : a ≠ 0 := ne_of_gt ha
    simp only [g, y₀, vadd_eq_add, vsub_eq_sub]
    calc
      a⁻¹ • (a • x + b • u - u) + u
          = a⁻¹ • (a • x - (1 - b) • u) + u := by module
      _ = a⁻¹ • (a • x - a • u) + u := by rw [show (1 - b : ℝ) = a by linarith]
      _ = (a⁻¹ * a) • x + (1 - a⁻¹ * a) • u := by module
      _ = (1 : ℝ) • x + (0 : ℝ) • u := by rw [inv_mul_cancel₀ ha_ne, sub_self]
      _ = x := by simp
  have hpre : g ⁻¹' (((↑) : affineSpan ℝ F → X) ⁻¹' F) ∈ nhds y₀ :=
    hg_cont.continuousAt.preimage_mem_nhds (by rw [hgy₀]; exact mem_interior_iff_mem_nhds.mp hx₀)
  have hsub : g ⁻¹' (((↑) : affineSpan ℝ F → X) ⁻¹' F) ⊆ ((↑) : affineSpan ℝ F → X) ⁻¹' F := by
    intro p hp
    have hgpF : (g p : X) ∈ F := hp
    have hcomb := hFv hgpF hu (le_of_lt ha) hb hab
    have heq : a • (g p : X) + b • u = (p : X) := by
      have ha_ne : a ≠ 0 := ne_of_gt ha
      simp only [g, vadd_eq_add, vsub_eq_sub]
      calc
        a • (a⁻¹ • ((p : X) - u) + u) + b • u
            = (a * a⁻¹) • (p : X) + (a + b - a * a⁻¹) • u := by module
        _ = (1 : ℝ) • (p : X) + (0 : ℝ) • u := by rw [mul_inv_cancel₀ ha_ne, hab, sub_self]
        _ = (p : X) := by simp
    rwa [heq] at hcomb
  refine mem_intrinsicInterior.mpr ⟨y₀, ?_, rfl⟩
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hpre hsub)

private lemma segment_subset_of_disjoint_frontier {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Set X} (hFc : IsClosed F) {p q : X}
    (hp : p ∈ intrinsicInterior ℝ F) (hq : q ∈ affineSpan ℝ F)
    (hdisj : ∀ z ∈ segment ℝ p q, z ∈ F → z ∈ intrinsicInterior ℝ F) :
    q ∈ F := by
  have hpF : p ∈ F := intrinsicInterior_subset hp
  let T : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | (1 - t) • p + t • q ∈ F}
  have h0T : (0 : ℝ) ∈ T := ⟨⟨le_refl 0, zero_le_one⟩, by simpa using hpF⟩
  have hT_nonempty : T.Nonempty := ⟨0, h0T⟩
  have hT_bdd : BddAbove T := ⟨1, fun _ ht => ht.1.2⟩
  have hT_closed : IsClosed T := by
    have hcont : Continuous (fun t : ℝ => (1 - t) • p + t • q) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    exact isClosed_Icc.inter (hFc.preimage hcont)
  set t₀ : ℝ := sSup T
  have ht₀T : t₀ ∈ T := hT_closed.csSup_mem hT_nonempty hT_bdd
  have ht₀_le : t₀ ≤ 1 := ht₀T.1.2
  by_contra hq_not
  have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_le (fun h => by
    have := ht₀T.2
    rw [h] at this
    simp at this
    exact hq_not this)
  set z : X := (1 - t₀) • p + t₀ • q
  have hz_seg : z ∈ segment ℝ p q :=
    ⟨1 - t₀, t₀, by linarith, ht₀T.1.1, by ring, rfl⟩
  have hz_ri : z ∈ intrinsicInterior ℝ F := hdisj z hz_seg ht₀T.2
  rcases mem_intrinsicInterior.mp hz_ri with ⟨z₀, hz₀, hz₀_eq⟩
  have hqp : q -ᵥ p ∈ (affineSpan ℝ F).direction :=
    AffineSubspace.vsub_mem_direction hq (subset_affineSpan ℝ F hpF)
  let γ : ℝ → affineSpan ℝ F := fun s =>
    ⟨s • (q -ᵥ p) +ᵥ (z₀ : X),
      AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ s hqp) z₀.2⟩
  have hγ_cont : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun s : ℝ => s • (q -ᵥ p) + (z₀ : X)) :=
      (continuous_id.smul continuous_const).add continuous_const
    simpa [vadd_eq_add] using h1
  have hγ0 : γ 0 = z₀ := by ext; simp [γ]
  have hpre : γ ⁻¹' (((↑) : affineSpan ℝ F → X) ⁻¹' F) ∈ nhds (0 : ℝ) :=
    hγ_cont.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact mem_interior_iff_mem_nhds.mp hz₀)
  rcases Metric.mem_nhds_iff.mp hpre with ⟨ε, hε, hball⟩
  set s : ℝ := min (ε / 2) ((1 - t₀) / 2)
  have hs_pos : 0 < s := lt_min (half_pos hε) (half_pos (by linarith))
  have hs_ball : s ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
    linarith [min_le_left (ε / 2) ((1 - t₀) / 2)]
  have hγs_mem : (γ s : X) ∈ F := hball hs_ball
  have hγs_eq : (γ s : X) = (1 - (t₀ + s)) • p + (t₀ + s) • q := by
    simp only [γ, hz₀_eq, z, vadd_eq_add, vsub_eq_sub]
    module
  have ht₀s_T : t₀ + s ∈ T := by
    refine ⟨⟨by linarith [ht₀T.1.1], ?_⟩, ?_⟩
    · linarith [min_le_right (ε / 2) ((1 - t₀) / 2)]
    · rw [← hγs_eq]; exact hγs_mem
  have hle_sSup := le_csSup hT_bdd ht₀s_T
  linarith

private lemma exists_subseq_frame {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (k : ℕ) (E : ℕ → Submodule ℝ X) (hdim : ∀ n, Module.finrank ℝ (E n) = k) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧
      ∃ (w : ℕ → Fin k → X) (w₀ : Fin k → X),
        (∀ n j, w n j ∈ E (φ n)) ∧
        (∀ j, Tendsto (fun n => w n j) atTop (𝓝 (w₀ j))) ∧
        LinearIndependent ℝ w₀ := by
  classical
  set N : ℕ := Module.finrank ℝ X
  let bX : Module.Basis (Fin N) ℝ X := Module.finBasis ℝ X
  let e_lin : X ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    bX.equivFun.trans (EuclideanSpace.equiv (Fin N) ℝ).symm.toLinearEquiv
  let e : X ≃L[ℝ] EuclideanSpace ℝ (Fin N) := e_lin.toContinuousLinearEquiv
  have hframe_n : ∀ n, ∃ u : Fin k → EuclideanSpace ℝ (Fin N),
      Orthonormal ℝ u ∧ ∀ j, e.symm (u j) ∈ E n := by
    intro n
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := Submodule.map e.toLinearMap (E n)
    have hS_dim : Module.finrank ℝ S = k := by
      have heq := (e.toLinearEquiv.submoduleMap (E n)).finrank_eq
      rw [← heq, hdim n]
    let ob := stdOrthonormalBasis ℝ S
    let idxEquiv : Fin (Module.finrank ℝ S) ≃ Fin k := finCongr hS_dim
    let u : Fin k → EuclideanSpace ℝ (Fin N) :=
      fun j => (ob (idxEquiv.symm j) : EuclideanSpace ℝ (Fin N))
    refine ⟨u, ?_, ?_⟩
    · refine ⟨fun j => ?_, fun j₁ j₂ hne => ?_⟩
      · exact ob.orthonormal.1 (idxEquiv.symm j)
      · exact ob.orthonormal.2 (fun h => hne (idxEquiv.symm.injective h))
    · intro j
      have hmem : u j ∈ S := (ob (idxEquiv.symm j)).2
      rcases hmem with ⟨x, hxE, hxe⟩
      have : e.symm (u j) = x := by rw [← hxe]; exact e.symm_apply_apply x
      rwa [this]
  choose u hu_orth hu_mem using hframe_n
  let Kset : Set (Fin k → EuclideanSpace ℝ (Fin N)) :=
    Set.univ.pi (fun _ => Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hK_compact : IsCompact Kset :=
    isCompact_univ_pi (fun _ => isCompact_closedBall 0 1)
  have hu_K : ∀ n, u n ∈ Kset := by
    intro n j _
    rw [Metric.mem_closedBall, dist_zero_right, (hu_orth n).1 j]
  rcases hK_compact.tendsto_subseq hu_K with ⟨u₀, _, φ, hφ_mono, hφ_lim⟩
  have hu₀_lim : ∀ j, Tendsto (fun n => u (φ n) j) atTop (𝓝 (u₀ j)) :=
    fun j => (continuous_apply j).continuousAt.tendsto.comp hφ_lim
  have hu₀_orth : Orthonormal ℝ u₀ := by
    refine ⟨fun j => ?_, fun j₁ j₂ hne => ?_⟩
    · have hnorm : Tendsto (fun n => ‖u (φ n) j‖) atTop (𝓝 ‖u₀ j‖) := (hu₀_lim j).norm
      have hconst : (fun n => ‖u (φ n) j‖) = fun _ => (1 : ℝ) := by
        ext n; exact (hu_orth (φ n)).1 j
      rw [hconst] at hnorm
      exact tendsto_nhds_unique hnorm tendsto_const_nhds
    · have hinner : Tendsto (fun n => inner ℝ (u (φ n) j₁) (u (φ n) j₂)) atTop
          (𝓝 (inner ℝ (u₀ j₁) (u₀ j₂))) :=
        (hu₀_lim j₁).inner (hu₀_lim j₂)
      have hconst : (fun n => inner ℝ (u (φ n) j₁) (u (φ n) j₂)) = fun _ => (0 : ℝ) := by
        ext n; exact (hu_orth (φ n)).2 hne
      rw [hconst] at hinner
      exact tendsto_nhds_unique hinner tendsto_const_nhds
  let w : ℕ → Fin k → X := fun n j => e.symm (u (φ n) j)
  let w₀ : Fin k → X := fun j => e.symm (u₀ j)
  refine ⟨φ, hφ_mono, w, w₀, fun n j => hu_mem (φ n) j, ?_, ?_⟩
  · intro j
    exact e.symm.continuous.continuousAt.tendsto.comp (hu₀_lim j)
  · exact hu₀_orth.linearIndependent.map' e.symm.toLinearEquiv.toLinearMap
      e.symm.toLinearEquiv.ker

private lemma span_basis_sum_val {X : Type*} [AddCommGroup X] [Module ℝ X] {k : ℕ}
    {w₀ : Fin k → X} (hw₀_li : LinearIndependent ℝ w₀)
    (y : Submodule.span ℝ (Set.range w₀)) :
    ∑ j : Fin k, (Module.Basis.span hw₀_li).repr y j • w₀ j = (y : X) := by
  let bE := Module.Basis.span hw₀_li
  calc
    ∑ j : Fin k, bE.repr y j • w₀ j
        = ∑ j : Fin k, ((bE.repr y j • bE j : Submodule.span ℝ (Set.range w₀)) : X) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            simp [bE, Module.Basis.span_apply]
    _ = ((∑ j : Fin k, bE.repr y j • bE j : Submodule.span ℝ (Set.range w₀)) : X) := by
            rw [AddSubmonoidClass.coe_finsetSum]
    _ = (y : X) := congrArg Subtype.val (bE.sum_repr y)

private lemma exists_ray_exit {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {C : Set X} (hCc : IsCompact C) (hCv : Convex ℝ C)
    {R : ℝ} (hC_norm : ∀ y ∈ C, ‖y‖ ≤ R)
    {p v : X} (hp : p ∈ C) (hv : v ∈ vectorSpan ℝ (minFace C p))
    {c : ℝ} (hc_pos : 0 < c) (hv_norm : c < ‖v‖)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ t > 0, t ≤ (2 * R) / c ∧
      p + (t * s) • v ∈ minFace C p ∧
      p + (t * s) • v ∉ intrinsicInterior ℝ (minFace C p) := by
  have hf53 := MaxEntCont.fact_5_3 C hCv p hp
  have hclosed : IsClosed (minFace C p) := isClosed_minFace hCc.isClosed hCv hp
  let S_ray : Set ℝ := {t : ℝ | 0 ≤ t ∧ p + (t * s) • v ∈ minFace C p}
  have h0_mem : (0 : ℝ) ∈ S_ray := ⟨le_refl 0, by simpa using intrinsicInterior_subset hf53.2.1⟩
  have hbound : ∀ t ∈ S_ray, t ≤ (2 * R) / c := by
    intro t ⟨ht0, htF⟩
    have htC : p + (t * s) • v ∈ C := hf53.1.2.1 htF
    have hdiff_le : ‖(t * s) • v‖ ≤ 2 * R := by
      calc
        ‖(t * s) • v‖ = ‖(p + (t * s) • v) - p‖ := by congr 1; abel
        _ ≤ ‖p + (t * s) • v‖ + ‖p‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add (hC_norm _ htC) (hC_norm _ hp)
        _ = 2 * R := by ring
    have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht0, hs1, mul_one] at hdiff_le
    have hmul : t * c ≤ 2 * R :=
      le_trans (mul_le_mul_of_nonneg_left (le_of_lt hv_norm) ht0) hdiff_le
    exact (le_div_iff₀ hc_pos).mpr hmul
  have hS_bdd : BddAbove S_ray := ⟨(2 * R) / c, hbound⟩
  have hS_closed : IsClosed S_ray := by
    have hcont : Continuous (fun t : ℝ => p + (t * s) • v) :=
      continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
    exact isClosed_Ici.inter (hclosed.preimage hcont)
  set t_max : ℝ := sSup S_ray
  have ht_max_mem : t_max ∈ S_ray := hS_closed.csSup_mem ⟨0, h0_mem⟩ hS_bdd
  have ht_max_le : t_max ≤ (2 * R) / c := csSup_le ⟨0, h0_mem⟩ hbound
  have ht_max_pos : 0 < t_max := by
    rcases mem_intrinsicInterior.mp hf53.2.1 with ⟨p₀, hp₀, hp₀_eq⟩
    have hdir : s • v ∈ (affineSpan ℝ (minFace C p)).direction := by
      rw [direction_affineSpan]; exact Submodule.smul_mem _ s hv
    let γ : ℝ → affineSpan ℝ (minFace C p) := fun t =>
      ⟨t • (s • v) +ᵥ (p₀ : X),
        AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hdir) p₀.2⟩
    have hγ_cont : Continuous γ := by
      refine Continuous.subtype_mk ?_ _
      have h1 : Continuous (fun t : ℝ => t • (s • v) + (p₀ : X)) :=
        (continuous_id.smul continuous_const).add continuous_const
      simpa [vadd_eq_add] using h1
    have hγ0 : γ 0 = p₀ := by ext; simp [γ]
    have hpre := hγ_cont.continuousAt.preimage_mem_nhds
      (by rw [hγ0]; exact mem_interior_iff_mem_nhds.mp hp₀)
    rcases Metric.mem_nhds_iff.mp hpre with ⟨ε, hε, hball⟩
    have hmem : ε / 2 ∈ S_ray := by
      refine ⟨le_of_lt (half_pos hε), ?_⟩
      have h1 : (γ (ε / 2) : X) ∈ minFace C p := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
      have h2 : (γ (ε / 2) : X) = p + (ε / 2 * s) • v := by
        simp only [γ, hp₀_eq, vadd_eq_add, smul_smul, add_comm]
      rwa [← h2]
    exact lt_of_lt_of_le (half_pos hε) (le_csSup hS_bdd hmem)
  have hnot_ri : p + (t_max * s) • v ∉ intrinsicInterior ℝ (minFace C p) := by
    intro hri
    rcases mem_intrinsicInterior.mp hri with ⟨p₀, hp₀, hp₀_eq⟩
    have hdir : s • v ∈ (affineSpan ℝ (minFace C p)).direction := by
      rw [direction_affineSpan]; exact Submodule.smul_mem _ s hv
    let γ : ℝ → affineSpan ℝ (minFace C p) := fun δ =>
      ⟨δ • (s • v) +ᵥ (p₀ : X),
        AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ δ hdir) p₀.2⟩
    have hγ_cont : Continuous γ := by
      refine Continuous.subtype_mk ?_ _
      have h1 : Continuous (fun δ : ℝ => δ • (s • v) + (p₀ : X)) :=
        (continuous_id.smul continuous_const).add continuous_const
      simpa [vadd_eq_add] using h1
    have hγ0 : γ 0 = p₀ := by ext; simp [γ]
    have hpre := hγ_cont.continuousAt.preimage_mem_nhds
      (by rw [hγ0]; exact mem_interior_iff_mem_nhds.mp hp₀)
    rcases Metric.mem_nhds_iff.mp hpre with ⟨ε, hε, hball⟩
    have hmem : t_max + ε / 2 ∈ S_ray := by
      refine ⟨by linarith [ht_max_mem.1], ?_⟩
      have h1 : (γ (ε / 2) : X) ∈ minFace C p := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
      have h2 : (γ (ε / 2) : X) = p + ((t_max + ε / 2) * s) • v := by
        simp only [γ, hp₀_eq, vadd_eq_add]; module
      rwa [← h2]
    have := le_csSup hS_bdd hmem
    linarith
  exact ⟨t_max, ht_max_pos, ht_max_le, ht_max_mem.2, hnot_ri⟩

private lemma case_k_eq_d {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {C : Set X} (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hlsc : LowerSemicontinuousOn (fun x => faceDim C x) C)
    {x u v : X} (hx : x ∈ C) (hu : u ∈ C) (hv : v ∈ C) (hmid : midpoint ℝ u v = x)
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (huU : u ∈ U) (hvV : v ∈ V)
    {d : ℕ} (hd_eq : faceDim C x = d) (hd_pos : 0 < d)
    {xs : ℕ → X} (hxs : ∀ n, xs n ∈ C) (hlim : Tendsto xs atTop (𝓝 x))
    (hdim : ∀ n, faceDim C (xs n) = d)
    {w : ℕ → Fin d → X} {w₀ : Fin d → X}
    (hw_mem : ∀ n j, w n j ∈ vectorSpan ℝ (minFace C (xs n)))
    (hw_lim : ∀ j, Tendsto (fun n => w n j) atTop (𝓝 (w₀ j)))
    (hw₀_li : LinearIndependent ℝ w₀) :
    ∃ n, xs n ∈ (fun p : X × X => midpoint ℝ p.1 p.2) '' ((U ∩ C) ×ˢ (V ∩ C)) := by
  classical
  have hf53_x := MaxEntCont.fact_5_3 C hCv x hx
  have hx_ri : x ∈ intrinsicInterior ℝ (minFace C x) := hf53_x.2.1
  have hx_min : x ∈ minFace C x := intrinsicInterior_subset hx_ri
  have hu_min : u ∈ minFace C x :=
    hf53_x.1.2.left_mem_of_mem_openSegment hu hv hx_min (hmid ▸ midpoint_mem_openSegment' u v)
  have hv_min : v ∈ minFace C x :=
    hf53_x.1.2.right_mem_of_mem_openSegment hu hv hx_min (hmid ▸ midpoint_mem_openSegment' u v)
  set E : Submodule ℝ X := Submodule.span ℝ (Set.range w₀)
  let bE : Module.Basis (Fin d) ℝ E := Module.Basis.span hw₀_li
  have hE_dim : Module.finrank ℝ E = d := by simpa using Module.finrank_eq_card_basis bE
  let Cd1 : Set X := {z ∈ C | faceDim C z ≤ d - 1}
  have hCd1_closed : IsClosed Cd1 := by
    rw [← isSeqClosed_iff_isClosed]
    intro seq z hseq hseq_lim
    have hzC : z ∈ C := hCc.isClosed.mem_of_tendsto hseq_lim
      (Filter.Eventually.of_forall (fun n => (hseq n).1))
    refine ⟨hzC, ?_⟩
    by_contra hgt
    have hlt : d - 1 < faceDim C z := by omega
    have hnhds := hlsc z hzC (d - 1) hlt
    have hseq_nhds : Tendsto seq atTop (𝓝[C] z) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_lim
        (Filter.Eventually.of_forall (fun n => (hseq n).1))
    rcases (hseq_nhds.eventually hnhds).exists with ⟨n, hn⟩
    dsimp only at hn
    have := (hseq n).2
    omega
  have hfront_sub : ∀ n, ∀ z ∈ minFace C (xs n),
      z ∉ intrinsicInterior ℝ (minFace C (xs n)) → z ∈ Cd1 := by
    intro n z hzF hz_not
    have hlt := faceDim_lt_of_not_intrinsicInterior hCv (hxs n) hzF hz_not
    have hznC : z ∈ C := (MaxEntCont.fact_5_3 C hCv (xs n) (hxs n)).1.2.1 hzF
    exact ⟨hznC, by rw [hdim n] at hlt; omega⟩
  let T : ℕ → E →ₗ[ℝ] X := fun n => bE.constr ℝ (w n)
  have hT_mem : ∀ n (y : E), T n y ∈ vectorSpan ℝ (minFace C (xs n)) := by
    intro n y
    have hy := bE.sum_repr y
    rw [← hy, map_sum]
    refine Submodule.sum_mem _ (fun j _ => ?_)
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    simp only [T, Module.Basis.constr_basis]
    exact hw_mem n j
  have hT_lim : ∀ (y : E), Tendsto (fun n => T n y) atTop (𝓝 (y : X)) := by
    intro y
    have hfun : (fun n => T n y) = fun n => ∑ j : Fin d, bE.repr y j • w n j := by
      ext n
      conv_lhs => rw [← bE.sum_repr y]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_smul]
      simp only [T, Module.Basis.constr_basis]
    rw [hfun]
    have hsum_lim : Tendsto (fun n => ∑ j : Fin d, bE.repr y j • w n j) atTop
        (𝓝 (∑ j : Fin d, bE.repr y j • w₀ j)) :=
      tendsto_finsetSum _ (fun j _ => tendsto_const_nhds.smul (hw_lim j))
    rwa [span_basis_sum_val hw₀_li y] at hsum_lim
  have hE_eq : E = vectorSpan ℝ (minFace C x) := by
    have hx_not_Cd1 : x ∉ Cd1 := by
      intro hmem
      have := hmem.2
      omega
    rcases Metric.isOpen_iff.mp hCd1_closed.isOpen_compl x hx_not_Cd1 with ⟨r, hr_pos, hball⟩
    have hE_le : E ≤ vectorSpan ℝ (minFace C x) := by
      intro y hyE
      by_cases hy0 : y = 0
      · rw [hy0]; exact Submodule.zero_mem _
      set c : ℝ := (r / 4) / ‖y‖
      have hc_pos : 0 < c := div_pos (by linarith) (norm_pos_iff.mpr hy0)
      let y' : E := ⟨c • y, Submodule.smul_mem E c hyE⟩
      have hy'_norm : ‖(y' : X)‖ < r / 2 := by
        change ‖c • y‖ < r / 2
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hc_pos)]
        dsimp only [c]
        have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
        field_simp
        linarith
      have hev_seg : ∀ (s : ℝ), s = 1 ∨ s = -1 →
          ∀ᶠ n in atTop, xs n + s • T n y' ∈ C := by
        intro s hs
        have hev_x : ∀ᶠ n in atTop, ‖xs n - x‖ < r / 4 := by
          rcases Metric.tendsto_atTop.mp hlim (r / 4) (by linarith) with ⟨N, hN⟩
          exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by simpa [dist_eq_norm] using hN n hn⟩
        have hev_T : ∀ᶠ n in atTop, ‖T n y' - (y' : X)‖ < r / 4 := by
          rcases Metric.tendsto_atTop.mp (hT_lim y') (r / 4) (by linarith) with ⟨N, hN⟩
          exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by simpa [dist_eq_norm] using hN n hn⟩
        refine (hev_x.and hev_T).mono (fun n ⟨hnx, hnT⟩ => ?_)
        have hf53_n := MaxEntCont.fact_5_3 C hCv (xs n) (hxs n)
        have hclosed_n : IsClosed (minFace C (xs n)) := isClosed_minFace hCc.isClosed hCv (hxs n)
        have hqA : xs n + s • T n y' ∈ affineSpan ℝ (minFace C (xs n)) := by
          have hmemV : s • T n y' ∈ (affineSpan ℝ (minFace C (xs n))).direction := by
            rw [direction_affineSpan]; exact Submodule.smul_mem _ s (hT_mem n y')
          simpa [vadd_eq_add, add_comm] using
            AffineSubspace.vadd_mem_of_mem_direction hmemV
              (subset_affineSpan ℝ _ (intrinsicInterior_subset hf53_n.2.1))
        have hqF : xs n + s • T n y' ∈ minFace C (xs n) := by
          refine segment_subset_of_disjoint_frontier hclosed_n hf53_n.2.1 hqA ?_
          intro z hz_seg hzF
          by_contra hz_not
          have hzCd1 : z ∈ Cd1 := hfront_sub n z hzF hz_not
          rcases hz_seg with ⟨a, b, ha, hb, hab, rfl⟩
          have hz_dist : dist (a • xs n + b • (xs n + s • T n y')) x < r := by
            rw [dist_eq_norm]
            have heq : a • xs n + b • (xs n + s • T n y') - x =
                (xs n - x) + (b * s) • (T n y' - (y' : X)) + (b * s) • (y' : X) := by
              calc
                a • xs n + b • (xs n + s • T n y') - x
                    = (a + b) • xs n - x + (b * s) • T n y' := by module
                _ = (xs n - x) + (b * s) • T n y' := by rw [hab, one_smul]
                _ = (xs n - x) + (b * s) • (T n y' - (y' : X)) + (b * s) • (y' : X) := by module
            rw [heq]
            have hbs : |b * s| ≤ 1 := by
              rw [abs_mul, abs_of_nonneg hb]
              have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
              rw [hs1, mul_one]; linarith
            calc
              ‖(xs n - x) + (b * s) • (T n y' - (y' : X)) + (b * s) • (y' : X)‖
                  ≤ ‖xs n - x‖ + ‖(b * s) • (T n y' - (y' : X))‖ + ‖(b * s) • (y' : X)‖ := by
                    linarith [norm_add_le ((xs n - x) + (b * s) • (T n y' - (y' : X))) ((b * s) • (y' : X)),
                      norm_add_le (xs n - x) ((b * s) • (T n y' - (y' : X)))]
              _ = ‖xs n - x‖ + |b * s| * ‖T n y' - (y' : X)‖ + |b * s| * ‖(y' : X)‖ := by
                    simp [norm_smul, Real.norm_eq_abs]
              _ ≤ ‖xs n - x‖ + 1 * ‖T n y' - (y' : X)‖ + 1 * ‖(y' : X)‖ := by gcongr
              _ < r / 4 + r / 4 + r / 2 := by linarith
              _ = r := by ring
          exact hball (Metric.mem_ball.mpr hz_dist) hzCd1
        exact hf53_n.1.2.1 hqF
      have hplusC : x + (y' : X) ∈ C := by
        have hlim_p : Tendsto (fun n => xs n + (1 : ℝ) • T n y') atTop (𝓝 (x + (y' : X))) := by
          simpa using hlim.add (hT_lim y')
        exact hCc.isClosed.mem_of_tendsto hlim_p (hev_seg 1 (Or.inl rfl))
      have hminusC : x - (y' : X) ∈ C := by
        have hlim_m : Tendsto (fun n => xs n + (-1 : ℝ) • T n y') atTop (𝓝 (x - (y' : X))) := by
          have := hlim.add ((tendsto_const_nhds (x := (-1 : ℝ))).smul (hT_lim y'))
          simpa [sub_eq_add_neg] using this
        exact hCc.isClosed.mem_of_tendsto hlim_m (hev_seg (-1) (Or.inr rfl))
      have hmid_y : midpoint ℝ (x + (y' : X)) (x - (y' : X)) = x := by
        rw [midpoint_eq_smul_add, invOf_eq_inv]; module
      have hseg_y : x ∈ openSegment ℝ (x + (y' : X)) (x - (y' : X)) := by
        have h := midpoint_mem_openSegment' (x + (y' : X)) (x - (y' : X))
        rwa [hmid_y] at h
      have hplus_min : x + (y' : X) ∈ minFace C x :=
        hf53_x.1.2.left_mem_of_mem_openSegment hplusC hminusC hx_min hseg_y
      have hy'_V : (y' : X) ∈ vectorSpan ℝ (minFace C x) := by
        have := vsub_mem_vectorSpan ℝ hplus_min hx_min
        simpa [vsub_eq_sub] using this
      have hc_ne : c ≠ 0 := ne_of_gt hc_pos
      have hy_V : y ∈ vectorSpan ℝ (minFace C x) := by
        have := Submodule.smul_mem _ c⁻¹ hy'_V
        simpa [y', smul_smul, inv_mul_cancel₀ hc_ne] using this
      exact hy_V
    exact Submodule.eq_of_le_of_finrank_eq hE_le (by rw [hE_dim, ← hd_eq]; rfl)
  have hu_cont : Tendsto (fun δ : ℝ => (1 - δ) • u + δ • x) (𝓝 0) (𝓝 u) := by
    have hcont : Continuous (fun δ : ℝ => (1 - δ) • u + δ • x) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  have hv_cont : Tendsto (fun δ : ℝ => (1 - δ) • v + δ • x) (𝓝 0) (𝓝 v) := by
    have hcont : Continuous (fun δ : ℝ => (1 - δ) • v + δ • x) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  have hδ_nhds : {δ : ℝ | (1 - δ) • u + δ • x ∈ U ∧ (1 - δ) • v + δ • x ∈ V} ∈ 𝓝 (0 : ℝ) :=
    (hu_cont.eventually (hU.mem_nhds huU)).and (hv_cont.eventually (hV.mem_nhds hvV))
  rcases Metric.mem_nhds_iff.mp hδ_nhds with ⟨δ₀, hδ₀_pos, hδ₀_ball⟩
  set δ : ℝ := min (δ₀ / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by norm_num)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ_mem := hδ₀_ball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    linarith [min_le_left (δ₀ / 2) (1 / 2)])
  set u' : X := (1 - δ) • u + δ • x
  set v' : X := (1 - δ) • v + δ • x
  have hu'U : u' ∈ U := hδ_mem.1
  have hv'V : v' ∈ V := hδ_mem.2
  have hseg_disj : ∀ (q : X), (q = u' ∨ q = v') → Disjoint (segment ℝ x q) Cd1 := by
    intro q hq
    rw [Set.disjoint_left]
    intro z hz_seg hzCd1
    rcases hz_seg with ⟨a, b, ha, hb, hab, rfl⟩
    have hz_ri : a • x + b • q ∈ intrinsicInterior ℝ (minFace C x) := by
      rcases hq with rfl | rfl
      · have heq : a • x + b • u' = (a + b * δ) • x + (b * (1 - δ)) • u := by
          dsimp only [u']; module
        rw [heq]
        exact combo_mem_intrinsicInterior hf53_x.1.1 hx_ri hu_min
          (by nlinarith) (by nlinarith) (by linarith)
      · have heq : a • x + b • v' = (a + b * δ) • x + (b * (1 - δ)) • v := by
          dsimp only [v']; module
        rw [heq]
        exact combo_mem_intrinsicInterior hf53_x.1.1 hx_ri hv_min
          (by nlinarith) (by nlinarith) (by linarith)
    have hFz_eq : minFace C (a • x + b • q) = minFace C x :=
      (MaxEntCont.fact_5_3 C hCv (a • x + b • q) hzCd1.1).2.2 (minFace C x) hf53_x.1 hz_ri |>.symm
    have hdim_z : faceDim C (a • x + b • q) = d := by
      rw [← hd_eq]; dsimp only [faceDim]; rw [hFz_eq]
    have := hzCd1.2
    omega
  have hsep_exists : ∀ (q : X), (q = u' ∨ q = v') →
      ∃ ε > 0, ∀ z ∈ segment ℝ x q, ∀ z' ∈ Cd1, ε ≤ dist z' z := by
    intro q hq
    have hcomp : IsCompact (segment ℝ x q) := by
      rw [segment_eq_image]
      exact isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
    have hdisj : Disjoint (segment ℝ x q) Cd1 := hseg_disj q hq
    by_cases hCd1_ne : Cd1.Nonempty
    · rcases hcomp.exists_thickening_subset_open hCd1_closed.isOpen_compl
        hdisj.subset_compl_right with ⟨ε, hε, hthick⟩
      refine ⟨ε, hε, fun z hz z' hz' => ?_⟩
      by_contra hlt
      push Not at hlt
      exact hthick (Metric.mem_thickening_iff.mpr ⟨z, hz, hlt⟩) hz'
    · refine ⟨1, zero_lt_one, fun _ _ z' hz' => False.elim (hCd1_ne ⟨z', hz'⟩)⟩
  rcases hsep_exists u' (Or.inl rfl) with ⟨ε₁, hε₁, hsep₁⟩
  rcases hsep_exists v' (Or.inr rfl) with ⟨ε₂, hε₂, hsep₂⟩
  set ε : ℝ := min ε₁ ε₂
  have hε_pos : 0 < ε := lt_min hε₁ hε₂
  have hu'_min : u' ∈ minFace C x :=
    hf53_x.1.1 hu_min hx_min (by linarith) (le_of_lt hδ_pos) (by ring)
  let h : E := ⟨u' - x, by
    rw [hE_eq]
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hu'_min hx_min⟩
  have hv'_eq : v' = x - (h : X) := by
    have hx2 : u + v = (2 : ℝ) • x := by
      have := congrArg (fun z : X => (2 : ℝ) • z) hmid
      rw [midpoint_eq_smul_add, invOf_eq_inv] at this
      simpa [smul_smul] using this
    dsimp only [h, u', v']
    calc
      (1 - δ) • v + δ • x = (1 - δ) • (u + v) - (1 - δ) • u + δ • x := by module
      _ = (1 - δ) • ((2 : ℝ) • x) - (1 - δ) • u + δ • x := by rw [hx2]
      _ = x - ((1 - δ) • u + δ • x - x) := by module
  have hu'_eq : u' = x + (h : X) := by dsimp only [h]; abel
  have hev_x : ∀ᶠ n in atTop, ‖xs n - x‖ < ε / 2 := by
    rcases Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε_pos) with ⟨N, hN⟩
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by simpa [dist_eq_norm] using hN n hn⟩
  have hev_Th : ∀ᶠ n in atTop, ‖T n h - (h : X)‖ < ε / 2 := by
    rcases Metric.tendsto_atTop.mp (hT_lim h) (ε / 2) (half_pos hε_pos) with ⟨N, hN⟩
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by simpa [dist_eq_norm] using hN n hn⟩
  have hev_uU : ∀ᶠ n in atTop, xs n + T n h ∈ U := by
    have hlim_u : Tendsto (fun n => xs n + T n h) atTop (𝓝 u') := by
      rw [hu'_eq]; exact hlim.add (hT_lim h)
    exact hlim_u.eventually (hU.mem_nhds hu'U)
  have hev_vV : ∀ᶠ n in atTop, xs n - T n h ∈ V := by
    have hlim_v : Tendsto (fun n => xs n - T n h) atTop (𝓝 v') := by
      rw [hv'_eq]; exact hlim.sub (hT_lim h)
    exact hlim_v.eventually (hV.mem_nhds hv'V)
  rcases ((hev_x.and hev_Th).and (hev_uU.and hev_vV)).exists with ⟨n, ⟨hnx, hnT⟩, hnuU, hnvV⟩
  have hf53_n := MaxEntCont.fact_5_3 C hCv (xs n) (hxs n)
  have hclosed_n : IsClosed (minFace C (xs n)) := isClosed_minFace hCc.isClosed hCv (hxs n)
  have hmem_plus : xs n + T n h ∈ C := by
    have hqA : xs n + T n h ∈ affineSpan ℝ (minFace C (xs n)) := by
      have h1 : T n h ∈ (affineSpan ℝ (minFace C (xs n))).direction := by
        rw [direction_affineSpan]; exact hT_mem n h
      simpa [vadd_eq_add, add_comm] using
        AffineSubspace.vadd_mem_of_mem_direction h1
          (subset_affineSpan ℝ _ (intrinsicInterior_subset hf53_n.2.1))
    have hqF : xs n + T n h ∈ minFace C (xs n) := by
      refine segment_subset_of_disjoint_frontier hclosed_n hf53_n.2.1 hqA ?_
      intro z hz_seg hzF
      by_contra hz_not
      have hzCd1 := hfront_sub n z hzF hz_not
      rcases hz_seg with ⟨a, b, ha, hb, hab, rfl⟩
      have hz0 : a • x + b • u' ∈ segment ℝ x u' := ⟨a, b, ha, hb, hab, rfl⟩
      have hdist_lt : dist (a • xs n + b • (xs n + T n h)) (a • x + b • u') < ε₁ := by
        rw [dist_eq_norm, hu'_eq]
        have heq : a • xs n + b • (xs n + T n h) - (a • x + b • (x + (h : X))) =
            (xs n - x) + b • (T n h - (h : X)) := by
          calc
            a • xs n + b • (xs n + T n h) - (a • x + b • (x + (h : X)))
                = (a + b) • (xs n - x) + b • (T n h - (h : X)) := by module
            _ = (xs n - x) + b • (T n h - (h : X)) := by rw [hab, one_smul]
        rw [heq]
        calc
          ‖(xs n - x) + b • (T n h - (h : X))‖
              ≤ ‖xs n - x‖ + ‖b • (T n h - (h : X))‖ := norm_add_le _ _
          _ = ‖xs n - x‖ + b * ‖T n h - (h : X)‖ := by rw [norm_smul, Real.norm_of_nonneg hb]
          _ ≤ ‖xs n - x‖ + 1 * ‖T n h - (h : X)‖ := by
                have hb1 : b ≤ 1 := by linarith
                gcongr
          _ < ε / 2 + ε / 2 := by linarith
          _ = ε := by ring
          _ ≤ ε₁ := min_le_left _ _
      linarith [hsep₁ _ hz0 _ hzCd1]
    exact hf53_n.1.2.1 hqF
  have hmem_minus : xs n - T n h ∈ C := by
    have hqA : xs n - T n h ∈ affineSpan ℝ (minFace C (xs n)) := by
      have h1 : -(T n h) ∈ (affineSpan ℝ (minFace C (xs n))).direction := by
        rw [direction_affineSpan]; exact Submodule.neg_mem _ (hT_mem n h)
      simpa [vadd_eq_add, sub_eq_add_neg, add_comm] using
        AffineSubspace.vadd_mem_of_mem_direction h1
          (subset_affineSpan ℝ _ (intrinsicInterior_subset hf53_n.2.1))
    have hqF : xs n - T n h ∈ minFace C (xs n) := by
      refine segment_subset_of_disjoint_frontier hclosed_n hf53_n.2.1 hqA ?_
      intro z hz_seg hzF
      by_contra hz_not
      have hzCd1 := hfront_sub n z hzF hz_not
      rcases hz_seg with ⟨a, b, ha, hb, hab, rfl⟩
      have hz0 : a • x + b • v' ∈ segment ℝ x v' := ⟨a, b, ha, hb, hab, rfl⟩
      have hdist_lt : dist (a • xs n + b • (xs n - T n h)) (a • x + b • v') < ε₂ := by
        rw [dist_eq_norm, hv'_eq]
        have heq : a • xs n + b • (xs n - T n h) - (a • x + b • (x - (h : X))) =
            (xs n - x) - b • (T n h - (h : X)) := by
          calc
            a • xs n + b • (xs n - T n h) - (a • x + b • (x - (h : X)))
                = (a + b) • (xs n - x) - b • (T n h - (h : X)) := by module
            _ = (xs n - x) - b • (T n h - (h : X)) := by rw [hab, one_smul]
        rw [heq]
        calc
          ‖(xs n - x) - b • (T n h - (h : X))‖
              ≤ ‖xs n - x‖ + ‖b • (T n h - (h : X))‖ := norm_sub_le _ _
          _ = ‖xs n - x‖ + b * ‖T n h - (h : X)‖ := by rw [norm_smul, Real.norm_of_nonneg hb]
          _ ≤ ‖xs n - x‖ + 1 * ‖T n h - (h : X)‖ := by
                have hb1 : b ≤ 1 := by linarith
                gcongr
          _ < ε / 2 + ε / 2 := by linarith
          _ = ε := by ring
          _ ≤ ε₂ := min_le_right _ _
      linarith [hsep₂ _ hz0 _ hzCd1]
    exact hf53_n.1.2.1 hqF
  have hmid_n : midpoint ℝ (xs n + T n h) (xs n - T n h) = xs n := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  exact ⟨n, ⟨(xs n + T n h, xs n - T n h), ⟨⟨hnuU, hmem_plus⟩, ⟨hnvV, hmem_minus⟩⟩, hmid_n⟩⟩

private lemma case_k_gt_d {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {C : Set X} (hCc : IsCompact C) (hCv : Convex ℝ C)
    {x u v : X} (hx : x ∈ C) (_hu : u ∈ C) (_hv : v ∈ C) (_hmid : midpoint ℝ u v = x)
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (huU : u ∈ U) (hvV : v ∈ V)
    {k : ℕ} (hdk_lt : faceDim C x < k)
    (ih : ∀ (U' V' : Set X), IsOpen U' → IsOpen V' → u ∈ U' → v ∈ V' →
      ∀ (ys : ℕ → X), (∀ n, ys n ∈ C) → Tendsto ys atTop (𝓝 x) →
      (∀ n, faceDim C (ys n) ≤ k - 1) →
      ∀ᶠ n in atTop, ys n ∈ (fun p : X × X => midpoint ℝ p.1 p.2) '' ((U' ∩ C) ×ˢ (V' ∩ C)))
    {xs : ℕ → X} (hxs : ∀ n, xs n ∈ C) (hlim : Tendsto xs atTop (𝓝 x))
    (hdim : ∀ n, faceDim C (xs n) = k)
    {w : ℕ → Fin k → X} {w₀ : Fin k → X}
    (hw_mem : ∀ n j, w n j ∈ vectorSpan ℝ (minFace C (xs n)))
    (hw_lim : ∀ j, Tendsto (fun n => w n j) atTop (𝓝 (w₀ j)))
    (hw₀_li : LinearIndependent ℝ w₀) :
    ∃ n, xs n ∈ (fun p : X × X => midpoint ℝ p.1 p.2) '' ((U ∩ C) ×ˢ (V ∩ C)) := by
  classical
  have hf53_x := MaxEntCont.fact_5_3 C hCv x hx
  have hx_min : x ∈ minFace C x := intrinsicInterior_subset hf53_x.2.1
  set E : Submodule ℝ X := Submodule.span ℝ (Set.range w₀)
  let bE : Module.Basis (Fin k) ℝ E := Module.Basis.span hw₀_li
  have hE_dim : Module.finrank ℝ E = k := by simpa using Module.finrank_eq_card_basis bE
  have hnot_le : ¬ (E ≤ vectorSpan ℝ (minFace C x)) := by
    intro hle
    have := Submodule.finrank_mono hle
    rw [hE_dim] at this
    exact not_le_of_gt hdk_lt this
  rcases Set.not_subset.mp hnot_le with ⟨z₀, hz₀E, hz₀_not⟩
  have hz₀_ne : z₀ ≠ 0 := fun h => hz₀_not (h ▸ Submodule.zero_mem _)
  let z_seq : ℕ → X := fun n => ∑ j : Fin k, bE.repr ⟨z₀, hz₀E⟩ j • w n j
  have hz_mem : ∀ n, z_seq n ∈ vectorSpan ℝ (minFace C (xs n)) := fun n =>
    Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hw_mem n j))
  have hz_lim : Tendsto z_seq atTop (𝓝 z₀) := by
    have h1 : Tendsto z_seq atTop (𝓝 (∑ j : Fin k, bE.repr ⟨z₀, hz₀E⟩ j • w₀ j)) :=
      tendsto_finsetSum _ (fun j _ => tendsto_const_nhds.smul (hw_lim j))
    rwa [span_basis_sum_val hw₀_li ⟨z₀, hz₀E⟩] at h1
  have hev_zne : ∀ᶠ n in atTop, ‖z₀‖ / 2 < ‖z_seq n‖ :=
    hz_lim.norm.eventually (Ioi_mem_nhds (half_lt_self (norm_pos_iff.mpr hz₀_ne)))
  rcases Filter.eventually_atTop.mp hev_zne with ⟨N₁, hN₁⟩
  set xs₄ : ℕ → X := fun n => xs (n + N₁)
  set zs : ℕ → X := fun n => z_seq (n + N₁)
  have hxs₄ : ∀ n, xs₄ n ∈ C := fun n => hxs (n + N₁)
  have hlim₄ : Tendsto xs₄ atTop (𝓝 x) := hlim.comp (tendsto_add_atTop_nat N₁)
  have hdim₄ : ∀ n, faceDim C (xs₄ n) = k := fun n => hdim (n + N₁)
  have hzs_mem : ∀ n, zs n ∈ vectorSpan ℝ (minFace C (xs₄ n)) := fun n => hz_mem (n + N₁)
  have hzs_lim : Tendsto zs atTop (𝓝 z₀) := hz_lim.comp (tendsto_add_atTop_nat N₁)
  have hzs_norm : ∀ n, ‖z₀‖ / 2 < ‖zs n‖ := fun n => hN₁ (n + N₁) (Nat.le_add_left N₁ n)
  rcases hCc.isBounded.subset_closedBall (0 : X) with ⟨R, hR⟩
  have hC_norm : ∀ y ∈ C, ‖y‖ ≤ R := fun y hy => by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hy
  have hc_pos : 0 < ‖z₀‖ / 2 := half_pos (norm_pos_iff.mpr hz₀_ne)
  choose α hα_pos hα_le haF ha_not_ri using fun n =>
    exists_ray_exit hCc hCv hC_norm (hxs₄ n) (hzs_mem n) hc_pos (hzs_norm n) (Or.inr rfl)
  choose β hβ_pos hβ_le hbF hb_not_ri using fun n =>
    exists_ray_exit hCc hCv hC_norm (hxs₄ n) (hzs_mem n) hc_pos (hzs_norm n) (Or.inl rfl)
  set B : ℝ := (2 * R) / (‖z₀‖ / 2)
  have hpair_mem : ∀ n, (α n, β n) ∈ Set.Icc (0 : ℝ) B ×ˢ Set.Icc (0 : ℝ) B :=
    fun n => ⟨⟨le_of_lt (hα_pos n), hα_le n⟩, ⟨le_of_lt (hβ_pos n), hβ_le n⟩⟩
  rcases (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hpair_mem with
    ⟨⟨α₀, β₀⟩, ⟨⟨hα₀_nn, _⟩, ⟨hβ₀_nn, _⟩⟩, ψ₄, hψ₄_mono, hψ₄_lim⟩
  have hα_lim : Tendsto (fun n => α (ψ₄ n)) atTop (𝓝 α₀) :=
    continuous_fst.continuousAt.tendsto.comp hψ₄_lim
  have hβ_lim : Tendsto (fun n => β (ψ₄ n)) atTop (𝓝 β₀) :=
    continuous_snd.continuousAt.tendsto.comp hψ₄_lim
  set a_seq : ℕ → X := fun n => xs₄ (ψ₄ n) + (α (ψ₄ n) * (-1)) • zs (ψ₄ n)
  set b_seq : ℕ → X := fun n => xs₄ (ψ₄ n) + (β (ψ₄ n) * 1) • zs (ψ₄ n)
  have ha_C : ∀ n, a_seq n ∈ C := fun n =>
    (MaxEntCont.fact_5_3 C hCv (xs₄ (ψ₄ n)) (hxs₄ (ψ₄ n))).1.2.1 (haF (ψ₄ n))
  have hb_C : ∀ n, b_seq n ∈ C := fun n =>
    (MaxEntCont.fact_5_3 C hCv (xs₄ (ψ₄ n)) (hxs₄ (ψ₄ n))).1.2.1 (hbF (ψ₄ n))
  have ha_dim : ∀ n, faceDim C (a_seq n) ≤ k - 1 := by
    intro n
    have hlt := faceDim_lt_of_not_intrinsicInterior hCv (hxs₄ (ψ₄ n))
      (haF (ψ₄ n)) (ha_not_ri (ψ₄ n))
    rw [hdim₄ (ψ₄ n)] at hlt
    change faceDim C (xs₄ (ψ₄ n) + (α (ψ₄ n) * (-1)) • zs (ψ₄ n)) ≤ k - 1
    omega
  have hb_dim : ∀ n, faceDim C (b_seq n) ≤ k - 1 := by
    intro n
    have hlt := faceDim_lt_of_not_intrinsicInterior hCv (hxs₄ (ψ₄ n))
      (hbF (ψ₄ n)) (hb_not_ri (ψ₄ n))
    rw [hdim₄ (ψ₄ n)] at hlt
    change faceDim C (xs₄ (ψ₄ n) + (β (ψ₄ n) * 1) • zs (ψ₄ n)) ≤ k - 1
    omega
  have ha_lim : Tendsto a_seq atTop (𝓝 (x - α₀ • z₀)) := by
    have h1 := (hlim₄.comp hψ₄_mono.tendsto_atTop).add
      ((hα_lim.mul (tendsto_const_nhds (x := (-1 : ℝ)))).smul (hzs_lim.comp hψ₄_mono.tendsto_atTop))
    simpa [a_seq, sub_eq_add_neg] using h1
  have hb_lim : Tendsto b_seq atTop (𝓝 (x + β₀ • z₀)) := by
    have h1 := (hlim₄.comp hψ₄_mono.tendsto_atTop).add
      ((hβ_lim.mul (tendsto_const_nhds (x := (1 : ℝ)))).smul (hzs_lim.comp hψ₄_mono.tendsto_atTop))
    simpa [b_seq] using h1
  have hnot_both_pos : ¬ (0 < α₀ ∧ 0 < β₀) := by
    rintro ⟨hα₀_pos, hβ₀_pos⟩
    have ha₀C : x - α₀ • z₀ ∈ C := hCc.isClosed.mem_of_tendsto ha_lim (Filter.Eventually.of_forall ha_C)
    have hb₀C : x + β₀ • z₀ ∈ C := hCc.isClosed.mem_of_tendsto hb_lim (Filter.Eventually.of_forall hb_C)
    have hx_seg : x ∈ openSegment ℝ (x - α₀ • z₀) (x + β₀ • z₀) := by
      refine ⟨β₀ / (α₀ + β₀), α₀ / (α₀ + β₀), by positivity, by positivity, ?_, ?_⟩
      · field_simp; ring
      · have hsum : α₀ + β₀ ≠ 0 := by linarith
        have hc1 : (β₀ + α₀) / (α₀ + β₀) = 1 := by field_simp; ring
        have hc2 : (α₀ * β₀ - β₀ * α₀) / (α₀ + β₀) = 0 := by ring
        calc
          (β₀ / (α₀ + β₀)) • (x - α₀ • z₀) + (α₀ / (α₀ + β₀)) • (x + β₀ • z₀)
              = ((β₀ + α₀) / (α₀ + β₀)) • x + ((α₀ * β₀ - β₀ * α₀) / (α₀ + β₀)) • z₀ := by module
          _ = (1 : ℝ) • x + (0 : ℝ) • z₀ := by rw [hc1, hc2]
          _ = x := by simp
    have hb₀_min : x + β₀ • z₀ ∈ minFace C x :=
      hf53_x.1.2.right_mem_of_mem_openSegment ha₀C hb₀C hx_min hx_seg
    have hβz_V : β₀ • z₀ ∈ vectorSpan ℝ (minFace C x) := by
      have := vsub_mem_vectorSpan ℝ hb₀_min hx_min
      simpa [vsub_eq_sub] using this
    have hz₀_V : z₀ ∈ vectorSpan ℝ (minFace C x) := by
      have := Submodule.smul_mem _ β₀⁻¹ hβz_V
      simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt hβ₀_pos)] using this
    exact hz₀_not hz₀_V
  have hcomb_n : ∀ n,
      (β (ψ₄ n) / (α (ψ₄ n) + β (ψ₄ n))) • a_seq n +
        (α (ψ₄ n) / (α (ψ₄ n) + β (ψ₄ n))) • b_seq n = xs₄ (ψ₄ n) := by
    intro n
    have hpos : α (ψ₄ n) + β (ψ₄ n) ≠ 0 := ne_of_gt (add_pos (hα_pos _) (hβ_pos _))
    have hc1 : (β (ψ₄ n) + α (ψ₄ n)) / (α (ψ₄ n) + β (ψ₄ n)) = 1 := by field_simp; ring
    have hc2 : (α (ψ₄ n) * β (ψ₄ n) - β (ψ₄ n) * α (ψ₄ n)) / (α (ψ₄ n) + β (ψ₄ n)) = 0 := by ring
    dsimp only [a_seq, b_seq]
    calc
      (β (ψ₄ n) / (α (ψ₄ n) + β (ψ₄ n))) • (xs₄ (ψ₄ n) + (α (ψ₄ n) * (-1)) • zs (ψ₄ n)) +
          (α (ψ₄ n) / (α (ψ₄ n) + β (ψ₄ n))) • (xs₄ (ψ₄ n) + (β (ψ₄ n) * 1) • zs (ψ₄ n))
          = ((β (ψ₄ n) + α (ψ₄ n)) / (α (ψ₄ n) + β (ψ₄ n))) • xs₄ (ψ₄ n) +
            ((α (ψ₄ n) * β (ψ₄ n) - β (ψ₄ n) * α (ψ₄ n)) / (α (ψ₄ n) + β (ψ₄ n))) • zs (ψ₄ n) := by
              module
      _ = (1 : ℝ) • xs₄ (ψ₄ n) + (0 : ℝ) • zs (ψ₄ n) := by rw [hc1, hc2]
      _ = xs₄ (ψ₄ n) := by simp
  rcases Metric.isOpen_iff.mp hU u huU with ⟨r₁, hr₁, hballU⟩
  rcases Metric.isOpen_iff.mp hV v hvV with ⟨r₂, hr₂, hballV⟩
  set r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁ hr₂
  by_cases hα₀_eq : α₀ = 0
  · by_cases hβ₀_eq : β₀ = 0
    · have ha_lim_x : Tendsto a_seq atTop (𝓝 x) := by simpa [hα₀_eq] using ha_lim
      have hb_lim_x : Tendsto b_seq atTop (𝓝 x) := by simpa [hβ₀_eq] using hb_lim
      have hev_a := ih (Metric.ball u r) (Metric.ball v r) Metric.isOpen_ball Metric.isOpen_ball
        (Metric.mem_ball_self hr_pos) (Metric.mem_ball_self hr_pos) a_seq ha_C ha_lim_x ha_dim
      have hev_b := ih (Metric.ball u r) (Metric.ball v r) Metric.isOpen_ball Metric.isOpen_ball
        (Metric.mem_ball_self hr_pos) (Metric.mem_ball_self hr_pos) b_seq hb_C hb_lim_x hb_dim
      rcases (hev_a.and hev_b).exists with ⟨n, ⟨⟨u₁, v₁⟩, ⟨⟨hu₁B, hu₁C⟩, ⟨hv₁B, hv₁C⟩⟩, hmid₁⟩,
        ⟨⟨u₂, v₂⟩, ⟨⟨hu₂B, hu₂C⟩, ⟨hv₂B, hv₂C⟩⟩, hmid₂⟩⟩
      set p₁ : ℝ := β (ψ₄ n) / (α (ψ₄ n) + β (ψ₄ n))
      set p₂ : ℝ := α (ψ₄ n) / (α (ψ₄ n) + β (ψ₄ n))
      have hp₁_nn : 0 ≤ p₁ := div_nonneg (le_of_lt (hβ_pos _)) (le_of_lt (add_pos (hα_pos _) (hβ_pos _)))
      have hp₂_nn : 0 ≤ p₂ := div_nonneg (le_of_lt (hα_pos _)) (le_of_lt (add_pos (hα_pos _) (hβ_pos _)))
      have hp_sum : p₁ + p₂ = 1 := by
        dsimp only [p₁, p₂]
        have hne : α (ψ₄ n) + β (ψ₄ n) ≠ 0 := ne_of_gt (add_pos (hα_pos _) (hβ_pos _))
        field_simp; ring
      set un : X := p₁ • u₁ + p₂ • u₂
      set vn : X := p₁ • v₁ + p₂ • v₂
      have hunC : un ∈ C := hCv hu₁C hu₂C hp₁_nn hp₂_nn hp_sum
      have hvnC : vn ∈ C := hCv hv₁C hv₂C hp₁_nn hp₂_nn hp_sum
      have hunU : un ∈ U := hballU (Metric.ball_subset_ball (min_le_left _ _)
        ((convex_ball u r) hu₁B hu₂B hp₁_nn hp₂_nn hp_sum))
      have hvnV : vn ∈ V := hballV (Metric.ball_subset_ball (min_le_right _ _)
        ((convex_ball v r) hv₁B hv₂B hp₁_nn hp₂_nn hp_sum))
      have hmid_comb : midpoint ℝ un vn = xs₄ (ψ₄ n) := by
        rw [← hcomb_n n, ← hmid₁, ← hmid₂]
        simp only [midpoint_eq_smul_add, invOf_eq_inv, un, vn]
        module
      exact ⟨ψ₄ n + N₁, ⟨(un, vn), ⟨⟨hunU, hunC⟩, ⟨hvnV, hvnC⟩⟩, hmid_comb⟩⟩
    · have hβ₀_pos : 0 < β₀ := lt_of_le_of_ne hβ₀_nn (Ne.symm hβ₀_eq)
      have ha_lim_x : Tendsto a_seq atTop (𝓝 x) := by simpa [hα₀_eq] using ha_lim
      have hev_a := ih (Metric.ball u (r / 2)) (Metric.ball v (r / 2))
        Metric.isOpen_ball Metric.isOpen_ball
        (Metric.mem_ball_self (half_pos hr_pos)) (Metric.mem_ball_self (half_pos hr_pos))
        a_seq ha_C ha_lim_x ha_dim
      have ht_lim : Tendsto (fun n => α (ψ₄ n) / (α (ψ₄ n) + β (ψ₄ n))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => α (ψ₄ n) / (α (ψ₄ n) + β (ψ₄ n))) atTop
            (𝓝 (α₀ / (α₀ + β₀))) := hα_lim.div (hα_lim.add hβ_lim) (by linarith)
        rw [hα₀_eq, zero_div] at h1
        exact h1
      have hev_t : ∀ᶠ n in atTop, α (ψ₄ n) / (α (ψ₄ n) + β (ψ₄ n)) * (2 * R) < r / 2 := by
        have hmul : Tendsto (fun n => α (ψ₄ n) / (α (ψ₄ n) + β (ψ₄ n)) * (2 * R)) atTop (𝓝 0) := by
          have h1 := ht_lim.mul (tendsto_const_nhds (x := 2 * R))
          simpa using h1
        exact hmul.eventually (Iio_mem_nhds (half_pos hr_pos))
      rcases (hev_a.and hev_t).exists with ⟨n, ⟨⟨u₁, v₁⟩, ⟨⟨hu₁B, hu₁C⟩, ⟨hv₁B, hv₁C⟩⟩, hmid₁⟩, ht_lt⟩
      set p₁ : ℝ := β (ψ₄ n) / (α (ψ₄ n) + β (ψ₄ n))
      set p₂ : ℝ := α (ψ₄ n) / (α (ψ₄ n) + β (ψ₄ n))
      have hp₁_nn : 0 ≤ p₁ := div_nonneg (le_of_lt (hβ_pos _)) (le_of_lt (add_pos (hα_pos _) (hβ_pos _)))
      have hp₂_nn : 0 ≤ p₂ := div_nonneg (le_of_lt (hα_pos _)) (le_of_lt (add_pos (hα_pos _) (hβ_pos _)))
      have hp_sum : p₁ + p₂ = 1 := by
        dsimp only [p₁, p₂]
        have hne : α (ψ₄ n) + β (ψ₄ n) ≠ 0 := ne_of_gt (add_pos (hα_pos _) (hβ_pos _))
        field_simp; ring
      set un : X := p₁ • u₁ + p₂ • b_seq n
      set vn : X := p₁ • v₁ + p₂ • b_seq n
      have hunC : un ∈ C := hCv hu₁C (hb_C n) hp₁_nn hp₂_nn hp_sum
      have hvnC : vn ∈ C := hCv hv₁C (hb_C n) hp₁_nn hp₂_nn hp_sum
      have hdist_u : dist un u < r := by
        rw [dist_eq_norm]
        have heq : un - u = (u₁ - u) + p₂ • (b_seq n - u₁) := by
          dsimp only [un]
          calc
            p₁ • u₁ + p₂ • b_seq n - u = (p₁ + p₂) • u₁ - u + p₂ • (b_seq n - u₁) := by module
            _ = (u₁ - u) + p₂ • (b_seq n - u₁) := by rw [hp_sum, one_smul]
        rw [heq]
        calc
          ‖(u₁ - u) + p₂ • (b_seq n - u₁)‖
              ≤ ‖u₁ - u‖ + ‖p₂ • (b_seq n - u₁)‖ := norm_add_le _ _
          _ = dist u₁ u + p₂ * ‖b_seq n - u₁‖ := by
                rw [dist_eq_norm, norm_smul, Real.norm_of_nonneg hp₂_nn]
          _ ≤ dist u₁ u + p₂ * (2 * R) := by
                gcongr
                calc
                  ‖b_seq n - u₁‖ ≤ ‖b_seq n‖ + ‖u₁‖ := norm_sub_le _ _
                  _ ≤ R + R := add_le_add (hC_norm _ (hb_C n)) (hC_norm _ hu₁C)
                  _ = 2 * R := by ring
          _ < r / 2 + r / 2 := add_lt_add (Metric.mem_ball.mp hu₁B) ht_lt
          _ = r := by ring
      have hdist_v : dist vn v < r := by
        rw [dist_eq_norm]
        have heq : vn - v = (v₁ - v) + p₂ • (b_seq n - v₁) := by
          dsimp only [vn]
          calc
            p₁ • v₁ + p₂ • b_seq n - v = (p₁ + p₂) • v₁ - v + p₂ • (b_seq n - v₁) := by module
            _ = (v₁ - v) + p₂ • (b_seq n - v₁) := by rw [hp_sum, one_smul]
        rw [heq]
        calc
          ‖(v₁ - v) + p₂ • (b_seq n - v₁)‖
              ≤ ‖v₁ - v‖ + ‖p₂ • (b_seq n - v₁)‖ := norm_add_le _ _
          _ = dist v₁ v + p₂ * ‖b_seq n - v₁‖ := by
                rw [dist_eq_norm, norm_smul, Real.norm_of_nonneg hp₂_nn]
          _ ≤ dist v₁ v + p₂ * (2 * R) := by
                gcongr
                calc
                  ‖b_seq n - v₁‖ ≤ ‖b_seq n‖ + ‖v₁‖ := norm_sub_le _ _
                  _ ≤ R + R := add_le_add (hC_norm _ (hb_C n)) (hC_norm _ hv₁C)
                  _ = 2 * R := by ring
          _ < r / 2 + r / 2 := add_lt_add (Metric.mem_ball.mp hv₁B) ht_lt
          _ = r := by ring
      have hunU : un ∈ U := hballU (Metric.ball_subset_ball (min_le_left _ _) hdist_u)
      have hvnV : vn ∈ V := hballV (Metric.ball_subset_ball (min_le_right _ _) hdist_v)
      have hmid_comb : midpoint ℝ un vn = xs₄ (ψ₄ n) := by
        rw [← hcomb_n n, ← hmid₁]
        simp only [midpoint_eq_smul_add, invOf_eq_inv, un, vn]
        module
      exact ⟨ψ₄ n + N₁, ⟨(un, vn), ⟨⟨hunU, hunC⟩, ⟨hvnV, hvnC⟩⟩, hmid_comb⟩⟩
  · have hα₀_pos : 0 < α₀ := lt_of_le_of_ne hα₀_nn (Ne.symm hα₀_eq)
    have hβ₀_eq : β₀ = 0 := by
      by_contra hne
      exact hnot_both_pos ⟨hα₀_pos, lt_of_le_of_ne hβ₀_nn (Ne.symm hne)⟩
    have hb_lim_x : Tendsto b_seq atTop (𝓝 x) := by simpa [hβ₀_eq] using hb_lim
    have hev_b := ih (Metric.ball u (r / 2)) (Metric.ball v (r / 2))
      Metric.isOpen_ball Metric.isOpen_ball
      (Metric.mem_ball_self (half_pos hr_pos)) (Metric.mem_ball_self (half_pos hr_pos))
      b_seq hb_C hb_lim_x hb_dim
    have ht_lim : Tendsto (fun n => β (ψ₄ n) / (α (ψ₄ n) + β (ψ₄ n))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => β (ψ₄ n) / (α (ψ₄ n) + β (ψ₄ n))) atTop
          (𝓝 (β₀ / (α₀ + β₀))) := hβ_lim.div (hα_lim.add hβ_lim) (by linarith)
      rw [hβ₀_eq, zero_div] at h1
      exact h1
    have hev_t : ∀ᶠ n in atTop, β (ψ₄ n) / (α (ψ₄ n) + β (ψ₄ n)) * (2 * R) < r / 2 := by
      have hmul : Tendsto (fun n => β (ψ₄ n) / (α (ψ₄ n) + β (ψ₄ n)) * (2 * R)) atTop (𝓝 0) := by
        have h1 := ht_lim.mul (tendsto_const_nhds (x := 2 * R))
        simpa using h1
      exact hmul.eventually (Iio_mem_nhds (half_pos hr_pos))
    rcases (hev_b.and hev_t).exists with ⟨n, ⟨⟨u₂, v₂⟩, ⟨⟨hu₂B, hu₂C⟩, ⟨hv₂B, hv₂C⟩⟩, hmid₂⟩, ht_lt⟩
    set p₁ : ℝ := β (ψ₄ n) / (α (ψ₄ n) + β (ψ₄ n))
    set p₂ : ℝ := α (ψ₄ n) / (α (ψ₄ n) + β (ψ₄ n))
    have hp₁_nn : 0 ≤ p₁ := div_nonneg (le_of_lt (hβ_pos _)) (le_of_lt (add_pos (hα_pos _) (hβ_pos _)))
    have hp₂_nn : 0 ≤ p₂ := div_nonneg (le_of_lt (hα_pos _)) (le_of_lt (add_pos (hα_pos _) (hβ_pos _)))
    have hp_sum : p₁ + p₂ = 1 := by
      dsimp only [p₁, p₂]
      have hne : α (ψ₄ n) + β (ψ₄ n) ≠ 0 := ne_of_gt (add_pos (hα_pos _) (hβ_pos _))
      field_simp; ring
    set un : X := p₁ • a_seq n + p₂ • u₂
    set vn : X := p₁ • a_seq n + p₂ • v₂
    have hunC : un ∈ C := hCv (ha_C n) hu₂C hp₁_nn hp₂_nn hp_sum
    have hvnC : vn ∈ C := hCv (ha_C n) hv₂C hp₁_nn hp₂_nn hp_sum
    have hdist_u : dist un u < r := by
      rw [dist_eq_norm]
      have heq : un - u = (u₂ - u) + p₁ • (a_seq n - u₂) := by
        dsimp only [un]
        calc
          p₁ • a_seq n + p₂ • u₂ - u = (p₁ + p₂) • u₂ - u + p₁ • (a_seq n - u₂) := by module
          _ = (u₂ - u) + p₁ • (a_seq n - u₂) := by rw [hp_sum, one_smul]
      rw [heq]
      calc
        ‖(u₂ - u) + p₁ • (a_seq n - u₂)‖
            ≤ ‖u₂ - u‖ + ‖p₁ • (a_seq n - u₂)‖ := norm_add_le _ _
        _ = dist u₂ u + p₁ * ‖a_seq n - u₂‖ := by
              rw [dist_eq_norm, norm_smul, Real.norm_of_nonneg hp₁_nn]
        _ ≤ dist u₂ u + p₁ * (2 * R) := by
              gcongr
              calc
                ‖a_seq n - u₂‖ ≤ ‖a_seq n‖ + ‖u₂‖ := norm_sub_le _ _
                _ ≤ R + R := add_le_add (hC_norm _ (ha_C n)) (hC_norm _ hu₂C)
                _ = 2 * R := by ring
        _ < r / 2 + r / 2 := add_lt_add (Metric.mem_ball.mp hu₂B) ht_lt
        _ = r := by ring
    have hdist_v : dist vn v < r := by
      rw [dist_eq_norm]
      have heq : vn - v = (v₂ - v) + p₁ • (a_seq n - v₂) := by
        dsimp only [vn]
        calc
          p₁ • a_seq n + p₂ • v₂ - v = (p₁ + p₂) • v₂ - v + p₁ • (a_seq n - v₂) := by module
          _ = (v₂ - v) + p₁ • (a_seq n - v₂) := by rw [hp_sum, one_smul]
      rw [heq]
      calc
        ‖(v₂ - v) + p₁ • (a_seq n - v₂)‖
            ≤ ‖v₂ - v‖ + ‖p₁ • (a_seq n - v₂)‖ := norm_add_le _ _
        _ = dist v₂ v + p₁ * ‖a_seq n - v₂‖ := by
              rw [dist_eq_norm, norm_smul, Real.norm_of_nonneg hp₁_nn]
        _ ≤ dist v₂ v + p₁ * (2 * R) := by
              gcongr
              calc
                ‖a_seq n - v₂‖ ≤ ‖a_seq n‖ + ‖v₂‖ := norm_sub_le _ _
                _ ≤ R + R := add_le_add (hC_norm _ (ha_C n)) (hC_norm _ hv₂C)
                _ = 2 * R := by ring
        _ < r / 2 + r / 2 := add_lt_add (Metric.mem_ball.mp hv₂B) ht_lt
        _ = r := by ring
    have hunU : un ∈ U := hballU (Metric.ball_subset_ball (min_le_left _ _) hdist_u)
    have hvnV : vn ∈ V := hballV (Metric.ball_subset_ball (min_le_right _ _) hdist_v)
    have hmid_comb : midpoint ℝ un vn = xs₄ (ψ₄ n) := by
      rw [← hcomb_n n, ← hmid₂]
      simp only [midpoint_eq_smul_add, invOf_eq_inv, un, vn]
      module
    exact ⟨ψ₄ n + N₁, ⟨(un, vn), ⟨⟨hunU, hunC⟩, ⟨hvnV, hvnC⟩⟩, hmid_comb⟩⟩

private lemma implication_3_to_1 {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {C : Set X} (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hlsc : LowerSemicontinuousOn (fun x => faceDim C x) C) :
    IsStable C := by
  classical
  let mid : X × X → X := fun p => midpoint ℝ p.1 p.2
  have hmain : ∀ k : ℕ, ∀ (x : X), x ∈ C → ∀ (u v : X), u ∈ C → v ∈ C → midpoint ℝ u v = x →
      ∀ (U V : Set X), IsOpen U → IsOpen V → u ∈ U → v ∈ V →
      ∀ (xs : ℕ → X), (∀ n, xs n ∈ C) → Tendsto xs atTop (𝓝 x) →
      (∀ n, faceDim C (xs n) ≤ k) →
      ∀ᶠ n in atTop, xs n ∈ mid '' ((U ∩ C) ×ˢ (V ∩ C)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x hx u v hu hv hmid U V hU hV huU hvV xs hxs hlim hdim_le
      set M : Set X := mid '' ((U ∩ C) ×ˢ (V ∩ C))
      by_contra hnot
      have hfreq : ∃ᶠ n in atTop, xs n ∉ M := Filter.not_eventually.mp hnot
      rcases Filter.extraction_of_frequently_atTop hfreq with ⟨ψ₁, hψ₁_mono, hψ₁_not⟩
      set xs₁ : ℕ → X := xs ∘ ψ₁
      have hxs₁ : ∀ n, xs₁ n ∈ C := fun n => hxs (ψ₁ n)
      have hlim₁ : Tendsto xs₁ atTop (𝓝 x) := hlim.comp hψ₁_mono.tendsto_atTop
      have hdim₁ : ∀ n, faceDim C (xs₁ n) ≤ k := fun n => hdim_le (ψ₁ n)
      set d : ℕ := faceDim C x with hd_def
      have hf53_x := MaxEntCont.fact_5_3 C hCv x hx
      have hx_min : x ∈ minFace C x := intrinsicInterior_subset hf53_x.2.1
      have hu_min : u ∈ minFace C x :=
        hf53_x.1.2.left_mem_of_mem_openSegment hu hv hx_min (hmid ▸ midpoint_mem_openSegment' u v)
      have hv_min : v ∈ minFace C x :=
        hf53_x.1.2.right_mem_of_mem_openSegment hu hv hx_min (hmid ▸ midpoint_mem_openSegment' u v)
      by_cases hd0 : d = 0
      · have hV_bot : vectorSpan ℝ (minFace C x) = ⊥ := Submodule.finrank_eq_zero.mp hd0
        have hu_eq : u = x := by
          have hmem : u -ᵥ x ∈ vectorSpan ℝ (minFace C x) := vsub_mem_vectorSpan ℝ hu_min hx_min
          rw [hV_bot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hmem
          exact hmem
        have hv_eq : v = x := by
          have hmem : v -ᵥ x ∈ vectorSpan ℝ (minFace C x) := vsub_mem_vectorSpan ℝ hv_min hx_min
          rw [hV_bot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hmem
          exact hmem
        have hxUV : x ∈ U ∩ V := ⟨hu_eq ▸ huU, hv_eq ▸ hvV⟩
        rcases (hlim₁.eventually ((hU.inter hV).mem_nhds hxUV)).exists with ⟨n, hn⟩
        exact hψ₁_not n ⟨(xs₁ n, xs₁ n), ⟨⟨hn.1, hxs₁ n⟩, ⟨hn.2, hxs₁ n⟩⟩, midpoint_self ℝ _⟩
      have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
      have hev_ge : ∀ᶠ n in atTop, d ≤ faceDim C (xs₁ n) := by
        have hnhds : ∀ᶠ y in 𝓝[C] x, d - 1 < faceDim C y := hlsc x hx (d - 1) (by change d - 1 < d; omega)
        have hxs₁_nhds : Tendsto xs₁ atTop (𝓝[C] x) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within xs₁ hlim₁
            (Filter.Eventually.of_forall hxs₁)
        exact (hxs₁_nhds.eventually hnhds).mono (fun n hn => by omega)
      rcases Filter.eventually_atTop.mp hev_ge with ⟨N₀, hN₀⟩
      have hpigeon : ∃ m ∈ Finset.Icc d k, ∃ᶠ n in atTop, faceDim C (xs₁ n) = m := by
        by_contra hnone
        push Not at hnone
        have hall : ∀ᶠ n in atTop, ∀ m ∈ Finset.Icc d k, faceDim C (xs₁ n) ≠ m :=
          Filter.eventually_all_finset (Finset.Icc d k) |>.mpr (fun m hm => by
            simpa [Filter.not_frequently] using hnone m hm)
        rcases (hall.and (Filter.eventually_atTop.mpr ⟨N₀, hN₀⟩)).exists with ⟨n, hn1, hn2⟩
        exact hn1 (faceDim C (xs₁ n)) (Finset.mem_Icc.mpr ⟨hn2, hdim₁ n⟩) rfl
      rcases hpigeon with ⟨m, hm_mem, hfreq_m⟩
      rcases Finset.mem_Icc.mp hm_mem with ⟨hdm, hmk⟩
      rcases Filter.extraction_of_frequently_atTop hfreq_m with ⟨ψ₂, hψ₂_mono, hψ₂_eq⟩
      set xs₂ : ℕ → X := xs₁ ∘ ψ₂
      have hxs₂ : ∀ n, xs₂ n ∈ C := fun n => hxs₁ (ψ₂ n)
      have hlim₂ : Tendsto xs₂ atTop (𝓝 x) := hlim₁.comp hψ₂_mono.tendsto_atTop
      have hnot₂ : ∀ n, xs₂ n ∉ M := fun n => hψ₁_not (ψ₂ n)
      have hdim₂ : ∀ n, faceDim C (xs₂ n) = m := fun n => hψ₂_eq n
      by_cases hmk_lt : m < k
      · rcases (ih m hmk_lt x hx u v hu hv hmid U V hU hV huU hvV xs₂ hxs₂ hlim₂
          (fun n => le_of_eq (hdim₂ n))).exists with ⟨n, hn⟩
        exact hnot₂ n hn
      have hm_eq_k : m = k := le_antisymm hmk (not_lt.mp hmk_lt)
      rw [hm_eq_k] at hdim₂ hdm
      rcases exists_subseq_frame k (fun n => vectorSpan ℝ (minFace C (xs₂ n))) hdim₂ with
        ⟨ψ₃, hψ₃_mono, w, w₀, hw_mem, hw_lim, hw₀_li⟩
      set xs₃ : ℕ → X := xs₂ ∘ ψ₃
      have hxs₃ : ∀ n, xs₃ n ∈ C := fun n => hxs₂ (ψ₃ n)
      have hlim₃ : Tendsto xs₃ atTop (𝓝 x) := hlim₂.comp hψ₃_mono.tendsto_atTop
      have hnot₃ : ∀ n, xs₃ n ∉ M := fun n => hnot₂ (ψ₃ n)
      have hdim₃ : ∀ n, faceDim C (xs₃ n) = k := fun n => hdim₂ (ψ₃ n)
      by_cases hkd : k = d
      · subst hkd
        rcases case_k_eq_d hCc hCv hlsc hx hu hv hmid hU hV huU hvV rfl hd_pos
          hxs₃ hlim₃ hdim₃ hw_mem hw_lim hw₀_li with ⟨n, hn⟩
        exact hnot₃ n hn
      · have hdk_lt : faceDim C x < k := lt_of_le_of_ne hdm (Ne.symm hkd)
        have hk_sub : k - 1 < k := Nat.sub_lt (lt_of_lt_of_le hd_pos hdm) zero_lt_one
        rcases case_k_gt_d hCc hCv hx hu hv hmid hU hV huU hvV hdk_lt
          (fun U' V' hU' hV' huU' hvV' ys hys hylim hydim =>
            ih (k - 1) hk_sub x hx u v hu hv hmid U' V' hU' hV' huU' hvV' ys hys hylim hydim)
          hxs₃ hlim₃ hdim₃ hw_mem hw_lim hw₀_li with ⟨n, hn⟩
        exact hnot₃ n hn
  intro U V hU hV
  set M : Set X := mid '' ((U ∩ C) ×ˢ (V ∩ C))
  have hM_sub : M ⊆ C := by
    rintro _ ⟨⟨u, v⟩, ⟨⟨_, huC⟩, ⟨_, hvC⟩⟩, rfl⟩
    exact hCv.midpoint_mem huC hvC
  have hopen_pt : ∀ x ∈ M, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ∩ C ⊆ M := by
    intro x hxM
    rcases hxM with ⟨⟨u, v⟩, ⟨⟨huU, huC⟩, ⟨hvV, hvC⟩⟩, hmid⟩
    have hxC : x ∈ C := hmid ▸ hCv.midpoint_mem huC hvC
    have hnhds : M ∈ 𝓝[C] x := by
      by_contra hnot
      rw [Metric.mem_nhdsWithin_iff] at hnot
      push Not at hnot
      have hex : ∀ n : ℕ, ∃ y ∈ C, dist y x < (1 : ℝ) / (n + 1 : ℝ) ∧ y ∉ M := by
        intro n
        rcases Set.not_subset.mp (hnot ((1 : ℝ) / (n + 1 : ℝ)) (by positivity)) with
          ⟨y, ⟨hdist, hyC⟩, hyM⟩
        exact ⟨y, hyC, hdist, hyM⟩
      choose xs hxs hdist hnotM using hex
      have hlim : Tendsto xs atTop (𝓝 x) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        rcases exists_nat_one_div_lt hε with ⟨N, hN⟩
        refine ⟨N, fun n hn => ?_⟩
        calc
          dist (xs n) x < (1 : ℝ) / (n + 1 : ℝ) := hdist n
          _ ≤ (1 : ℝ) / (N + 1 : ℝ) := by
            apply one_div_le_one_div_of_le (by positivity)
            exact_mod_cast Nat.add_le_add_right hn 1
          _ < ε := hN
      have hdim_le : ∀ n, faceDim C (xs n) ≤ Module.finrank ℝ X :=
        fun n => Submodule.finrank_le _
      rcases (hmain (Module.finrank ℝ X) x hxC u v huC hvC hmid U V hU hV huU hvV xs hxs hlim hdim_le).exists with
        ⟨n, hn⟩
      exact hnotM n hn
    rcases mem_nhdsWithin.mp hnhds with ⟨W, hW_open, hxW, hW_sub⟩
    exact ⟨W, hW_open, hxW, hW_sub⟩
  choose W hW_open hxW hW_sub using hopen_pt
  refine ⟨⋃ x, ⋃ hx : x ∈ M, W x hx, isOpen_iUnion (fun x => isOpen_iUnion (fun hx => hW_open x hx)), ?_⟩
  apply Set.Subset.antisymm
  · intro x hxM
    exact ⟨Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hxM, hxW x hxM⟩⟩, hM_sub hxM⟩
  · rintro y ⟨hyW, hyC⟩
    rcases Set.mem_iUnion.mp hyW with ⟨x, hyW⟩
    rcases Set.mem_iUnion.mp hyW with ⟨hxM, hyWx⟩
    exact hW_sub x hxM ⟨hyWx, hyC⟩

theorem solution {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (C : Set X) (hCc : IsCompact C) (hCv : Convex ℝ C) :
    List.TFAE [IsStable C, IsLowerSemicontinuousFaceFunction C,
      LowerSemicontinuousOn (fun x => faceDim C x) C] := by
  tfae_have 1 → 2 := implication_1_to_2 hCv
  tfae_have 2 → 3 := implication_2_to_3 hCc hCv
  tfae_have 3 → 1 := implication_3_to_1 hCc hCv
  tfae_finish
