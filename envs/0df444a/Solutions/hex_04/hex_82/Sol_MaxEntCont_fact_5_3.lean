-- Prove2me | solution 1 for MaxEntCont.fact_5_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-03T23:47:30.316897+00:00
-- url     : https://prove2.me/submissions/d96ee33a-87a1-4d3e-9586-e097c3c5cfdc

import Mathlib
import Definitions.hex_e7.hex_fd.Def_TriangleFace
import Definitions.hex_42.hex_42.Def_MaxEntCont_IsFace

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
  have hγ0 : γ 0 = x₀ := by
    ext
    simp [γ]
  have hnhds : ((↑) : affineSpan ℝ S → X) ⁻¹' S ∈ nhds (γ 0) := by
    rw [hγ0]
    exact mem_interior_iff_mem_nhds.mp hx₀
  have hpre : γ ⁻¹' (((↑) : affineSpan ℝ S → X) ⁻¹' S) ∈ nhds (0 : ℝ) :=
    hγ_cont.continuousAt.preimage_mem_nhds hnhds
  rcases Metric.mem_nhds_iff.mp hpre with ⟨ε, hε, hball⟩
  set t : ℝ := ε / 2 with ht_def
  have ht_pos : 0 < t := half_pos hε
  have ht_ball : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos, ht_def]
    linarith
  have hzS : (γ t : X) ∈ S := hball ht_ball
  refine ⟨(γ t : X), hzS, ?_⟩
  refine ⟨t / (1 + t), 1 / (1 + t), by positivity, by positivity, ?_, ?_⟩
  · field_simp
    ring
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

private lemma intrinsicInterior_of_forall_openSegment {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {S : Set X} (hS : Convex ℝ S) {x : X} (hx : x ∈ S)
    (hext : ∀ y ∈ S, ∃ z ∈ S, x ∈ openSegment ℝ y z) :
    x ∈ intrinsicInterior ℝ S := by
  classical
  set V : Submodule ℝ X := vectorSpan ℝ S
  have hV_eq : V = Submodule.span ℝ ((fun y => y -ᵥ x) '' S) :=
    vectorSpan_eq_span_vsub_set_right ℝ hx
  have hgen : ∃ (s : Set X), s ⊆ (fun y => y -ᵥ x) '' S ∧
      Submodule.span ℝ s = V ∧ LinearIndependent ℝ ((↑) : s → X) := by
    rcases exists_linearIndependent ℝ ((fun y => y -ᵥ x) '' S) with ⟨s, hs_sub, hs_span, hs_li⟩
    exact ⟨s, hs_sub, hs_span.trans hV_eq.symm, hs_li⟩
  rcases hgen with ⟨s, hs_sub, hs_span, hs_li⟩
  let v_in_V : s → V := fun i => ⟨(i : X), by rw [← hs_span]; exact Submodule.subset_span i.2⟩
  have hv_li : LinearIndependent ℝ v_in_V := by
    have hcomp : ((↑) : V → X) ∘ v_in_V = ((↑) : s → X) := rfl
    exact LinearIndependent.of_comp V.subtype (by simpa [hcomp] using hs_li)
  have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range v_in_V) := by
    intro w _
    have hw : (w : X) ∈ Submodule.span ℝ s := by rw [hs_span]; exact w.2
    have hmap : Submodule.map V.subtype (Submodule.span ℝ (Set.range v_in_V)) =
        Submodule.span ℝ s := by
      rw [Submodule.map_span]
      congr 1
      ext z
      simp only [Set.mem_image, Set.mem_range, Submodule.coe_subtype, exists_exists_eq_and]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ i.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
    have hw' : (w : X) ∈ Submodule.map V.subtype (Submodule.span ℝ (Set.range v_in_V)) := by
      rw [hmap]; exact hw
    rcases hw' with ⟨u, hu, huw⟩
    have : u = w := Subtype.ext huw
    rwa [← this]
  let b : Module.Basis s ℝ V := Module.Basis.mk hv_li hv_span
  let _ : Fintype s := FiniteDimensional.fintypeBasisIndex b
  let x₀ : affineSpan ℝ S := ⟨x, subset_affineSpan ℝ S hx⟩
  by_cases hcard : Fintype.card s = 0
  · have hV_bot : V = ⊥ := by
      rw [← hs_span]
      have hs_empty : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun a ha => by
        have hpos : 0 < Fintype.card s := Fintype.card_pos_iff.mpr ⟨⟨a, ha⟩⟩
        omega)
      simp [hs_empty]
    have hpre : ((↑) : affineSpan ℝ S → X) ⁻¹' S = Set.univ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      have hpv : (p : X) -ᵥ x ∈ (affineSpan ℝ S).direction :=
        AffineSubspace.vsub_mem_direction p.2 x₀.2
      rw [direction_affineSpan] at hpv
      change (p : X) -ᵥ x ∈ V at hpv
      rw [hV_bot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hpv
      rwa [hpv]
    refine mem_intrinsicInterior.mpr ⟨x₀, ?_, rfl⟩
    rw [hpre, interior_univ]
    trivial
  · have hN_pos : (0 : ℝ) < (Fintype.card s : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hcard
    have hy_exists : ∀ i : s, ∃ y ∈ S, y - x = (i : X) := by
      intro i
      rcases hs_sub i.2 with ⟨y, hyS, hy_eq⟩
      exact ⟨y, hyS, by simpa [vsub_eq_sub] using hy_eq⟩
    choose y hyS hy_eq using hy_exists
    have hz_exists : ∀ i : s, ∃ z ∈ S, x ∈ openSegment ℝ (y i) z := fun i => hext (y i) (hyS i)
    choose z hzS hseg using hz_exists
    have hab_exists : ∀ i : s, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ a • y i + b • z i = x :=
      fun i => hseg i
    choose a c ha_pos hc_pos hsum hcomb using hab_exists
    let ratio : s → ℝ := fun i => a i / c i
    have hratio_pos : ∀ i : s, 0 < ratio i := fun i => div_pos (ha_pos i) (hc_pos i)
    have hz_eq : ∀ i : s, z i - x = -(ratio i) • (i : X) := by
      intro i
      have hci : c i ≠ 0 := ne_of_gt (hc_pos i)
      have h1 : c i • (z i - x) = -(a i) • (y i - x) := by
        have hcomb' := hcomb i
        have hsum' := hsum i
        calc
          c i • (z i - x) = (a i • y i + c i • z i) - a i • y i - c i • x := by module
          _ = x - a i • y i - c i • x := by rw [hcomb']
          _ = (1 - c i) • x - a i • y i := by module
          _ = a i • x - a i • y i := by rw [show (1 - c i : ℝ) = a i by linarith]
          _ = -(a i) • (y i - x) := by module
      have h2 : z i - x = -(a i / c i) • (y i - x) := by
        have := congrArg (fun u : X => (c i)⁻¹ • u) h1
        simp only [smul_smul, inv_mul_cancel₀ hci, one_smul] at this
        rw [this]
        congr 1
        ring
      rw [h2, hy_eq i]
    have hnonempty : (Finset.univ : Finset s).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hcard))
    let m : ℝ := Finset.univ.inf' hnonempty (fun i => min 1 (ratio i))
    have hm_pos : 0 < m := by
      rw [Finset.lt_inf'_iff]
      intro i _
      exact lt_min zero_lt_one (hratio_pos i)
    let δ : ℝ := m / (Fintype.card s : ℝ)
    have hδ_pos : 0 < δ := div_pos hm_pos hN_pos
    let diffMap : affineSpan ℝ S → V := fun p =>
      ⟨(p : X) - x, by
        have hpv : (p : X) -ᵥ x ∈ (affineSpan ℝ S).direction :=
          AffineSubspace.vsub_mem_direction p.2 x₀.2
        rw [direction_affineSpan] at hpv
        simpa [vsub_eq_sub] using hpv⟩
    have hdiff_cont : Continuous diffMap :=
      Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) _
    let coord : s → affineSpan ℝ S → ℝ := fun i p => b.repr (diffMap p) i
    have hcoord_cont : ∀ i : s, Continuous (coord i) := by
      intro i
      have hlin : Continuous (fun v : V => b.repr v i) :=
        ((Finsupp.lapply i).comp b.repr.toLinearMap).continuous_of_finiteDimensional
      exact hlin.comp hdiff_cont
    let U : Set (affineSpan ℝ S) := ⋂ i : s, (coord i) ⁻¹' Set.Ioo (-δ) δ
    have hU_open : IsOpen U := isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (hcoord_cont i))
    have hx₀_U : x₀ ∈ U := by
      simp only [U, Set.mem_iInter, Set.mem_preimage, Set.mem_Ioo, coord, diffMap, x₀, sub_self]
      intro i
      have h0 : (⟨(0 : X), Submodule.zero_mem V⟩ : V) = 0 := rfl
      rw [h0, map_zero, Finsupp.zero_apply]
      exact ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩
    have hU_sub : U ⊆ ((↑) : affineSpan ℝ S → X) ⁻¹' S := by
      intro p hp
      simp only [U, Set.mem_iInter, Set.mem_preimage, Set.mem_Ioo] at hp
      set coef : s → ℝ := fun i => coord i p
      let w : s → ℝ := fun i => if 0 ≤ coef i then coef i else -coef i / ratio i
      let q : s → X := fun i => if 0 ≤ coef i then y i else z i
      have hw_nonneg : ∀ i : s, 0 ≤ w i := by
        intro i
        dsimp only [w]
        split_ifs with h
        · exact h
        · exact div_nonneg (by linarith) (le_of_lt (hratio_pos i))
      have hw_lt : ∀ i : s, w i < 1 / (Fintype.card s : ℝ) := by
        intro i
        have hci := hp i
        have hm_le : m ≤ min 1 (ratio i) := Finset.inf'_le _ (Finset.mem_univ i)
        have hm1 : m ≤ 1 := le_trans hm_le (min_le_left _ _)
        have hmr : m ≤ ratio i := le_trans hm_le (min_le_right _ _)
        dsimp only [w]
        split_ifs with h
        · calc
            coef i < δ := hci.2
            _ = m / (Fintype.card s : ℝ) := rfl
            _ ≤ 1 / (Fintype.card s : ℝ) := by exact div_le_div_of_nonneg_right hm1 (le_of_lt hN_pos)
        · have hneg : -coef i < δ := by linarith [hci.1]
          calc
            -coef i / ratio i < δ / ratio i := div_lt_div_of_pos_right hneg (hratio_pos i)
            _ = (m / ratio i) / (Fintype.card s : ℝ) := by dsimp only [δ]; ring
            _ ≤ 1 / (Fintype.card s : ℝ) := by
              apply div_le_div_of_nonneg_right _ (le_of_lt hN_pos)
              exact (div_le_one (hratio_pos i)).mpr hmr
      have hqS : ∀ i : s, q i ∈ S := by
        intro i
        dsimp only [q]
        split_ifs
        · exact hyS i
        · exact hzS i
      have hwq_eq : ∀ i : s, w i • (q i - x) = coef i • (i : X) := by
        intro i
        dsimp only [w, q]
        split_ifs with h
        · rw [hy_eq i]
        · rw [hz_eq i, smul_smul]
          congr 1
          have hr : ratio i ≠ 0 := ne_of_gt (hratio_pos i)
          field_simp
      have hsum_lt : ∑ i : s, w i < 1 := by
        calc
          ∑ i : s, w i < ∑ _ : s, (1 / (Fintype.card s : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty hnonempty (fun i _ => hw_lt i)
          _ = (Fintype.card s : ℝ) * (1 / (Fintype.card s : ℝ)) := by simp
          _ = 1 := by field_simp
      set w₀ : ℝ := 1 - ∑ i : s, w i
      have hw₀_pos : 0 < w₀ := by linarith
      have hcomb_eq : w₀ • x + ∑ i : s, w i • q i = (p : X) := by
        have hrepr : (diffMap p : X) = ∑ i : s, coef i • (i : X) := by
          have hb := b.sum_repr (diffMap p)
          have hb' := congrArg (fun v : V => (v : X)) hb
          simpa [b, v_in_V, coef, coord, AddSubmonoidClass.coe_finsetSum] using hb'.symm
        have hdiff_eq : (p : X) - x = ∑ i : s, coef i • (i : X) := hrepr
        calc
          w₀ • x + ∑ i : s, w i • q i
              = w₀ • x + ∑ i : s, (w i • (q i - x) + w i • x) := by
                  congr 1
                  refine Finset.sum_congr rfl (fun i _ => ?_)
                  module
          _ = (w₀ + ∑ i : s, w i) • x + ∑ i : s, w i • (q i - x) := by
                  rw [Finset.sum_add_distrib, ← Finset.sum_smul]
                  module
          _ = (1 : ℝ) • x + ∑ i : s, coef i • (i : X) := by
                  rw [show w₀ + ∑ i : s, w i = 1 by dsimp only [w₀]; ring]
                  congr 1
                  exact Finset.sum_congr rfl (fun i _ => hwq_eq i)
          _ = x + ((p : X) - x) := by rw [one_smul, ← hdiff_eq]
          _ = (p : X) := by abel
      have hp_mem : (p : X) ∈ S := by
        rw [← hcomb_eq]
        let t' : Finset (Option s) := Finset.univ
        let w' : Option s → ℝ := Option.elim' w₀ w
        let q' : Option s → X := Option.elim' x q
        have hmem_sum : ∑ o ∈ t', w' o • q' o ∈ S := by
          refine hS.sum_mem (fun o _ => ?_) ?_ (fun o _ => ?_)
          · cases o with
            | none => exact le_of_lt hw₀_pos
            | some i => exact hw_nonneg i
          · simp [t', w', Fintype.sum_option, w₀]
          · cases o with
            | none => exact hx
            | some i => exact hqS i
        simpa [t', w', q', Fintype.sum_option] using hmem_sum
      exact hp_mem
    refine mem_intrinsicInterior.mpr ⟨x₀, ?_, rfl⟩
    exact mem_interior.mpr ⟨U, hU_sub, hU_open, hx₀_U⟩

theorem solution {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (C : Set X) (hC : Convex ℝ C) (x : X) (hx : x ∈ C) :
    IsFace C (minFace C x) ∧ x ∈ intrinsicInterior ℝ (minFace C x) ∧
      ∀ G : Set X, IsFace C G → x ∈ intrinsicInterior ℝ G → G = minFace C x := by
  have hC_mem : C ∈ facesThrough C x := ⟨hC, IsExtreme.refl ℝ C, hx⟩
  have hmin_sub : minFace C x ⊆ C := Set.sInter_subset_of_mem hC_mem
  have hmin_conv : Convex ℝ (minFace C x) := convex_sInter (fun F hF => hF.1)
  have hmin_ext : IsExtreme ℝ C (minFace C x) := by
    refine ⟨hmin_sub, ?_⟩
    intro x₁ hx₁ x₂ hx₂ y hyF hyseg
    exact Set.mem_sInter.mpr (fun F hF =>
      hF.2.1.left_mem_of_mem_openSegment hx₁ hx₂ (Set.mem_sInter.mp hyF F hF) hyseg)
  have hmin_face : IsFace C (minFace C x) := ⟨hmin_conv, hmin_ext⟩
  have hx_min : x ∈ minFace C x := Set.mem_sInter.mpr (fun F hF => hF.2.2)
  let H : Set X := {y ∈ C | ∃ s : ℝ, 0 < s ∧ x - s • (y - x) ∈ C}
  have hx_H : x ∈ H := ⟨hx, 1, zero_lt_one, by simpa using hx⟩
  have hH_sub : H ⊆ C := fun _ hy => hy.1
  have hH_conv : Convex ℝ H := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    refine ⟨hC hy₁.1 hy₂.1 ha hb hab, ?_⟩
    rcases hy₁.2 with ⟨s₁, hs₁, hz₁⟩
    rcases hy₂.2 with ⟨s₂, hs₂, hz₂⟩
    set s : ℝ := min s₁ s₂
    have hs : 0 < s := lt_min hs₁ hs₂
    have hstep : ∀ (y : X) (si : ℝ), 0 < si → s ≤ si → x - si • (y - x) ∈ C →
        x - s • (y - x) ∈ C := by
      intro y si hsi hle hz
      have h1 : 0 ≤ 1 - s / si := sub_nonneg.mpr ((div_le_one hsi).mpr hle)
      have h2 : 0 ≤ s / si := div_nonneg (le_of_lt hs) (le_of_lt hsi)
      have h3 : (1 - s / si) + s / si = 1 := by ring
      have hcomb := hC hx hz h1 h2 h3
      have heq : (1 - s / si) • x + (s / si) • (x - si • (y - x)) = x - s • (y - x) := by
        have hsi' : si ≠ 0 := ne_of_gt hsi
        have h1' : (1 - s / si) + s / si = 1 := by ring
        have h2' : (s / si) * si = s := by field_simp
        calc
          (1 - s / si) • x + (s / si) • (x - si • (y - x))
              = ((1 - s / si) + s / si) • x - ((s / si) * si) • (y - x) := by module
          _ = x - s • (y - x) := by rw [h1', h2', one_smul]
      rwa [heq] at hcomb
    have hz₁' : x - s • (y₁ - x) ∈ C := hstep y₁ s₁ hs₁ (min_le_left _ _) hz₁
    have hz₂' : x - s • (y₂ - x) ∈ C := hstep y₂ s₂ hs₂ (min_le_right _ _) hz₂
    have hcomb := hC hz₁' hz₂' ha hb hab
    refine ⟨s, hs, ?_⟩
    have heq : a • (x - s • (y₁ - x)) + b • (x - s • (y₂ - x)) =
        x - s • (a • y₁ + b • y₂ - x) := by
      calc
        a • (x - s • (y₁ - x)) + b • (x - s • (y₂ - x))
            = (a + b) • x - s • (a • y₁ + b • y₂ - (a + b) • x) := by module
        _ = x - s • (a • y₁ + b • y₂ - x) := by rw [hab, one_smul]
    rwa [heq] at hcomb
  have hH_ext : IsExtreme ℝ C H := by
    refine ⟨hH_sub, ?_⟩
    have hleft : ∀ u ∈ C, ∀ v ∈ C, ∀ y ∈ H, ∀ a b : ℝ,
        0 < a → 0 < b → a + b = 1 → a • u + b • v = y → u ∈ H := by
      intro u hu v hv y hy a b ha hb hab hy_eq
      refine ⟨hu, ?_⟩
      rcases hy.2 with ⟨s, hs, hz⟩
      set denom : ℝ := 1 + b * s
      have hdenom_pos : 0 < denom := by positivity
      have hdenom_ne : denom ≠ 0 := ne_of_gt hdenom_pos
      set t : ℝ := a * s / denom
      have ht_pos : 0 < t := div_pos (mul_pos ha hs) hdenom_pos
      set p : ℝ := 1 / denom
      set q : ℝ := b * s / denom
      have hp_nonneg : 0 ≤ p := le_of_lt (div_pos zero_lt_one hdenom_pos)
      have hq_nonneg : 0 ≤ q := le_of_lt (div_pos (mul_pos hb hs) hdenom_pos)
      have hpq : p + q = 1 := by
        dsimp only [p, q, denom]
        field_simp
      have hcomb := hC hz hv hp_nonneg hq_nonneg hpq
      refine ⟨t, ht_pos, ?_⟩
      have heq : p • (x - s • (y - x)) + q • v = x - t • (u - x) := by
        rw [← hy_eq]
        have hc1 : p * (1 + s) = 1 + t := by
          dsimp only [p, t, denom]
          field_simp
          nlinarith
        have hc2 : p * (s * a) = t := by
          dsimp only [p, t, denom]
          field_simp
        have hc3 : q - p * (s * b) = 0 := by
          dsimp only [p, q, denom]
          field_simp
          ring
        calc
          p • (x - s • (a • u + b • v - x)) + q • v
              = (p * (1 + s)) • x - (p * (s * a)) • u + (q - p * (s * b)) • v := by module
          _ = (1 + t) • x - t • u + (0 : ℝ) • v := by rw [hc1, hc2, hc3]
          _ = x - t • (u - x) := by module
      rwa [heq] at hcomb
    intro u hu v hv y hy hyseg
    rcases hyseg with ⟨a, b, ha, hb, hab, hy_eq⟩
    exact hleft u hu v hv y hy a b ha hb hab hy_eq
  have hH_mem : H ∈ facesThrough C x := ⟨hH_conv, hH_ext, hx_H⟩
  have hmin_sub_H : minFace C x ⊆ H := Set.sInter_subset_of_mem hH_mem
  have hx_ri : x ∈ intrinsicInterior ℝ (minFace C x) := by
    refine intrinsicInterior_of_forall_openSegment hmin_conv hx_min ?_
    intro y hy
    rcases (hmin_sub_H hy).2 with ⟨s, hs, hzC⟩
    have hseg : x ∈ openSegment ℝ y (x - s • (y - x)) := by
      refine ⟨s / (1 + s), 1 / (1 + s), by positivity, by positivity, ?_, ?_⟩
      · field_simp; ring
      · have h1s : (1 + s : ℝ) ≠ 0 := by linarith
        calc
          (s / (1 + s)) • y + (1 / (1 + s)) • (x - s • (y - x))
              = (s / (1 + s) - (1 / (1 + s)) * s) • y + ((1 / (1 + s)) * (1 + s)) • x := by module
          _ = (0 : ℝ) • y + (1 : ℝ) • x := by
              congr 1
              · congr 1; field_simp; ring
              · congr 1; field_simp
          _ = x := by simp
    have hz_min : x - s • (y - x) ∈ minFace C x :=
      hmin_ext.right_mem_of_mem_openSegment (hmin_sub hy) hzC hx_min hseg
    exact ⟨x - s • (y - x), hz_min, hseg⟩
  refine ⟨hmin_face, hx_ri, ?_⟩
  intro G hG hxG
  have hx_in_G : x ∈ G := intrinsicInterior_subset hxG
  have hsub1 : minFace C x ⊆ G := Set.sInter_subset_of_mem ⟨hG.1, hG.2, hx_in_G⟩
  have hsub2 : G ⊆ minFace C x := by
    intro y hyG
    rcases mem_openSegment_of_intrinsicInterior hxG hyG with ⟨z, hzG, hseg⟩
    exact hmin_ext.left_mem_of_mem_openSegment (hG.2.1 hyG) (hG.2.1 hzG) hx_min hseg
  exact Set.Subset.antisymm hsub2 hsub1
