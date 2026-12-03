-- Prove2me | solution 1 for DiestelGraphTheory.plane_delete_cycle_edge
-- status  : ACCEPTED   (prove)
-- author  : @dErrelict
-- created : 2026-12-02T23:06:22.940939+00:00
-- url     : https://prove2.me/submissions/51ba41a3-8380-477f-a795-a5751992bbf5

import Theorems.hex_76.hex_a7.Thm_DiestelGraphTheory_plane_delete_nonbridge
import Theorems.hex_ca.hex_6c.Thm_DiestelGraphTheory_plane_path_realization
import Theorems.hex_87.hex_b2.Thm_DiestelGraphTheory_components_after_adding_Jordan_curve
import Theorems.hex_dd.hex_db.Thm_DiestelGraphTheory_linkedIn_of_isOpen_isPreconnected
import Theorems.hex_b7.hex_fe.Thm_DiestelGraphTheory_plane_tree_one_face
import Theorems.hex_d3.hex_ac.Thm_JordanCurve_jordan_curve_theorem

open Set DiestelGraphTheory

set_option maxHeartbeats 4000000

private theorem arc_endpoint_order {P : Set (ℝ × ℝ)} {x y a b : ℝ × ℝ}
    (h : IsArcBetween P x y) (h' : IsArcBetween P a b) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  obtain ⟨_, f, hf, hfP, hf0, hf1⟩ := h
  obtain ⟨_, g, hg, hgP, hg0, hg1⟩ := h'
  let F := hf.toHomeomorph.trans (Homeomorph.setCongr hfP)
  let G := hg.toHomeomorph.trans (Homeomorph.setCongr hgP)
  let e := F.trans G.symm
  have he (t : unitInterval) : g (e t) = f t := by
    have ht : G (e t) = F t := G.apply_symm_apply (F t)
    exact congrArg Subtype.val ht
  rcases e.continuous.strictMono_of_inj_boundedOrder' e.injective with hm | hm
  · have h0 : e 0 = 0 := by
      obtain ⟨z, hz⟩ := e.surjective 0
      have hle : e 0 ≤ e z := hm.monotone (unitInterval.nonneg' (t := z))
      rw [hz] at hle
      exact le_antisymm hle unitInterval.nonneg'
    have h1 : e 1 = 1 := by
      obtain ⟨z, hz⟩ := e.surjective 1
      have hle : e z ≤ e 1 := hm.monotone (unitInterval.le_one' (t := z))
      rw [hz] at hle
      exact le_antisymm unitInterval.le_one' hle
    left
    exact ⟨by simpa only [h0, hf0, hg0] using (he 0).symm,
      by simpa only [h1, hf1, hg1] using (he 1).symm⟩
  · have h0 : e 0 = 1 := by
      obtain ⟨z, hz⟩ := e.surjective 1
      have hle : e z ≤ e 0 := hm.antitone (unitInterval.nonneg' (t := z))
      rw [hz] at hle
      exact le_antisymm unitInterval.le_one' hle
    have h1 : e 1 = 0 := by
      obtain ⟨z, hz⟩ := e.surjective 0
      have hle : e 1 ≤ e z := hm.antitone (unitInterval.le_one' (t := z))
      rw [hz] at hle
      exact le_antisymm hle unitInterval.nonneg'
    right
    exact ⟨by simpa only [h0, hf0, hg1] using (he 0).symm,
      by simpa only [h1, hf1, hg0] using (he 1).symm⟩

private theorem arc_ends_eq {P : Set (ℝ × ℝ)} {x y : ℝ × ℝ}
    (h : IsArcBetween P x y) : arcEnds P = {x, y} := by
  ext z
  change (∃ w, IsArcBetween P z w ∨ IsArcBetween P w z) ↔ z ∈ ({x, y} : Set (ℝ × ℝ))
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨w, hw | hw⟩
    · rcases arc_endpoint_order hw h with hxy | hyx
      exacts [Or.inl hxy.1, Or.inr hyx.1]
    · rcases arc_endpoint_order hw h with hxy | hyx
      exacts [Or.inr hxy.2, Or.inl hyx.2]
  · rintro (rfl | rfl)
    exacts [⟨y, Or.inl h⟩, ⟨x, Or.inr h⟩]

private theorem arc_reverse {e : Set (ℝ × ℝ)} {x y : ℝ × ℝ}
    (h : IsArcBetween e x y) : IsArcBetween e y x := by
  obtain ⟨hs, f, hf, hr, h0, h1⟩ := h
  refine ⟨hs, f ∘ unitInterval.symm, hf.comp unitInterval.symmHomeomorph.isEmbedding, ?_, ?_, ?_⟩
  · rw [Set.range_comp, unitInterval.symm_bijective.surjective.range_eq, Set.image_univ, hr]
  · simpa only [Function.comp_apply, unitInterval.symm_zero] using h1
  · simpa only [Function.comp_apply, unitInterval.symm_one] using h0

private theorem drawing_compact (G : PlaneGraph) : IsCompact G.pointSet := by
  refine G.V_finite.isCompact.union (G.E_finite.isCompact_sUnion ?_)
  intro e he
  obtain ⟨x, _, y, _, _, f, hf, hr, _, _⟩ := G.edge_isArc e he
  rw [← hr]
  exact isCompact_range hf.continuous

/- The transport to the product plane follows the verified polygonal Jordan proof. -/
private theorem jordan_prod {P : Set (ℝ × ℝ)} (hP : Nonempty (P ≃ₜ unitCircle)) :
    ∃ I J : Set (ℝ × ℝ), IsOpen I ∧ IsOpen J ∧ IsConnected I ∧ IsConnected J ∧
      Disjoint I J ∧ I ∪ J = Pᶜ ∧ frontier I = P ∧ frontier J = P := by
  obtain ⟨h⟩ := hP
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).toHomeomorph
  have he : ∀ v, e v = (v 0, v 1) := fun v => rfl
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin 2), v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔
      e v ∈ unitCircle := by
    intro v
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, he]
    simp only [unitCircle, mem_ofPred_eq, Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_eq_one
  let γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2) :=
    fun v => e.symm (h.symm ⟨e v, (hnorm v).1 v.2⟩ : P)
  have hγc : Continuous γ :=
    e.symm.continuous.comp (continuous_subtype_val.comp (h.symm.continuous.comp
      ((e.continuous.comp continuous_subtype_val).subtype_mk _)))
  have hγi : Function.Injective γ := by
    intro v w hvw
    have h1 := h.symm.injective (Subtype.ext (e.symm.injective hvw))
    exact Subtype.ext (e.injective (congrArg Subtype.val h1))
  have hrange : range γ = e ⁻¹' P := by
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      simp only [γ, mem_preimage, Homeomorph.apply_symm_apply]
      exact (h.symm _).2
    · intro hw
      set q := h ⟨e w, hw⟩
      have hq : e (e.symm q.1) ∈ unitCircle := by simp
      refine ⟨⟨e.symm q.1, (hnorm _).2 hq⟩, ?_⟩
      have : (⟨e (e.symm q.1), hq⟩ : unitCircle) = q := Subtype.ext (by simp)
      simp only [γ, this, q, Homeomorph.symm_apply_apply]
  obtain ⟨I, J, hIo, hJo, hIc, hJc, -, -, hd, hU, hfI, hfJ⟩ :=
    JordanCurve.jordan_curve_theorem γ hγc hγi
  have hPP : e.symm ⁻¹' (e ⁻¹' P) = P := by ext z; simp
  refine ⟨e.symm ⁻¹' I, e.symm ⁻¹' J, hIo.preimage e.symm.continuous,
    hJo.preimage e.symm.continuous, ?_, ?_, hd.preimage _, ?_, ?_, ?_⟩
  · rw [e.preimage_symm]; exact hIc.image _ e.continuous.continuousOn
  · rw [e.preimage_symm]; exact hJc.image _ e.continuous.continuousOn
  · rw [← preimage_union, hU, hrange, preimage_compl, hPP]
  · rw [← e.symm.preimage_frontier, hfI, hrange, hPP]
  · rw [← e.symm.preimage_frontier, hfJ, hrange, hPP]

private theorem join_arcs_as_circle {x y : ℝ × ℝ} (p q : Path x y)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hMeet : ∀ z ∈ range p, z ∈ range q → z = x ∨ z = y) :
    Nonempty ((range p ∪ range q : Set (ℝ × ℝ)) ≃ₜ unitCircle) := by
  classical
  have coordinates (a : unitCircle) : a.val.1 ^ 2 + a.val.2 ^ 2 = 1 := a.property
  have bounds (a : unitCircle) : -(1 : ℝ) ≤ a.val.1 ∧ a.val.1 ≤ 1 :=
    abs_le_of_sq_le_sq' (by nlinarith [coordinates a, sq_nonneg a.val.2]) zero_le_one
  let t (a : unitCircle) : unitInterval :=
    ⟨(a.val.1 + 1) / 2, ⟨by linarith [(bounds a).1], by linarith [(bounds a).2]⟩⟩
  have ht : Continuous t :=
    (((continuous_fst.comp continuous_subtype_val).add continuous_const).div_const 2).subtype_mk _
  have axis (a : unitCircle) (ha : a.val.2 = 0) : t a = 0 ∨ t a = 1 := by
    have hsq : a.val.1 ^ 2 = (1 : ℝ) ^ 2 := by nlinarith [coordinates a]
    have habs : |a.val.1| = 1 := by
      simpa using (sq_eq_sq_iff_abs_eq_abs a.val.1 (1 : ℝ)).mp hsq
    rcases le_total a.val.1 0 with h | h
    · rw [abs_of_nonpos h] at habs
      exact Or.inl (Subtype.ext (by change (a.val.1 + 1) / 2 = 0; linarith))
    · rw [abs_of_nonneg h] at habs
      exact Or.inr (Subtype.ext (by change (a.val.1 + 1) / 2 = 1; linarith))
  have agree (a : unitCircle) (ha : a.val.2 = 0) : p (t a) = q (t a) := by
    rcases axis a ha with h | h <;> simp [h]
  let f (a : unitCircle) : ℝ × ℝ := if a.val.2 ≤ 0 then p (t a) else q (t a)
  have hf : Continuous f :=
    Continuous.if_le (p.continuous.comp ht) (q.continuous.comp ht)
      (continuous_snd.comp continuous_subtype_val) continuous_const agree
  have absc (a b : unitCircle) (hab : t a = t b) :
      a.val.1 = b.val.1 ∧ |a.val.2| = |b.val.2| := by
    have h := congrArg (fun s : unitInterval => (s : ℝ)) hab
    change (a.val.1 + 1) / 2 = (b.val.1 + 1) / 2 at h
    have hx : a.val.1 = b.val.1 := by linarith
    refine ⟨hx, (sq_eq_sq_iff_abs_eq_abs _ _).mp ?_⟩
    have h' := coordinates a
    rw [hx] at h'
    linarith [h', coordinates b]
  have cross {a b : unitCircle} (ha : a.val.2 ≤ 0) (hb : 0 < b.val.2)
      (hab : p (t a) = q (t b)) : False := by
    rcases hMeet _ ⟨_, rfl⟩ ⟨_, hab.symm⟩ with hx | hy
    · have hh : t b = 0 := hq (hab.symm.trans (hx.trans q.source.symm))
      have h' := congrArg (fun s : unitInterval => (s : ℝ)) hh
      change (b.val.1 + 1) / 2 = 0 at h'
      have h1 : b.val.1 = -1 := by linarith
      have hc := coordinates b
      rw [h1] at hc
      norm_num at hc
      exact hb.ne' hc
    · have hh : t b = 1 := hq (hab.symm.trans (hy.trans q.target.symm))
      have h' := congrArg (fun s : unitInterval => (s : ℝ)) hh
      change (b.val.1 + 1) / 2 = 1 at h'
      have h1 : b.val.1 = 1 := by linarith
      have hc := coordinates b
      rw [h1] at hc
      norm_num at hc
      exact hb.ne' hc
  have hinj : Function.Injective f := by
    intro a b h
    change (if a.val.2 ≤ 0 then p (t a) else q (t a)) =
      (if b.val.2 ≤ 0 then p (t b) else q (t b)) at h
    by_cases ha : a.val.2 ≤ 0 <;> by_cases hb : b.val.2 ≤ 0
    · simp only [if_pos ha, if_pos hb] at h
      obtain ⟨hx, hy⟩ := absc a b (hp h)
      rw [abs_of_nonpos ha, abs_of_nonpos hb] at hy
      exact Subtype.ext (Prod.ext hx (neg_inj.mp hy))
    · simp only [if_pos ha, if_neg hb] at h
      exact (cross ha (lt_of_not_ge hb) h).elim
    · simp only [if_neg ha, if_pos hb] at h
      exact (cross hb (lt_of_not_ge ha) h.symm).elim
    · simp only [if_neg ha, if_neg hb] at h
      obtain ⟨hx, hy⟩ := absc a b (hq h)
      rw [abs_of_pos (lt_of_not_ge ha), abs_of_pos (lt_of_not_ge hb)] at hy
      exact Subtype.ext (Prod.ext hx hy)
  have hRange : range f = range p ∪ range q := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      by_cases h : a.val.2 ≤ 0
      · exact Or.inl ⟨t a, (if_pos h).symm⟩
      · exact Or.inr ⟨t a, (if_neg h).symm⟩
    · rintro (⟨u, rfl⟩ | ⟨u, rfl⟩)
      · let s : ℝ := 2 * (u : ℝ) - 1
        have hs : -1 ≤ s ∧ s ≤ 1 := ⟨by dsimp [s]; linarith [u.property.1],
          by dsimp [s]; linarith [u.property.2]⟩
        have hs2 : 0 ≤ 1 - s ^ 2 := by
          nlinarith [mul_nonneg (show 0 ≤ 1 - s by linarith [hs.2])
            (show 0 ≤ 1 + s by linarith [hs.1])]
        let a : unitCircle := ⟨(s, -Real.sqrt (1 - s ^ 2)), by
          change s ^ 2 + (-Real.sqrt (1 - s ^ 2)) ^ 2 = 1
          rw [neg_sq, Real.sq_sqrt hs2]
          ring⟩
        have hta : t a = u := Subtype.ext (by change (s + 1) / 2 = (u : ℝ); dsimp [s]; ring)
        refine ⟨a, ?_⟩
        have ha : a.val.2 ≤ 0 := neg_nonpos.mpr (Real.sqrt_nonneg _)
        simp only [f, if_pos ha, hta]
      · let s : ℝ := 2 * (u : ℝ) - 1
        have hs : -1 ≤ s ∧ s ≤ 1 := ⟨by dsimp [s]; linarith [u.property.1],
          by dsimp [s]; linarith [u.property.2]⟩
        have hs2 : 0 ≤ 1 - s ^ 2 := by
          nlinarith [mul_nonneg (show 0 ≤ 1 - s by linarith [hs.2])
            (show 0 ≤ 1 + s by linarith [hs.1])]
        let a : unitCircle := ⟨(s, Real.sqrt (1 - s ^ 2)), by
          change s ^ 2 + (Real.sqrt (1 - s ^ 2)) ^ 2 = 1
          rw [Real.sq_sqrt hs2]
          ring⟩
        have hta : t a = u := Subtype.ext (by change (s + 1) / 2 = (u : ℝ); dsimp [s]; ring)
        have ha : 0 ≤ a.val.2 := Real.sqrt_nonneg _
        refine ⟨a, ?_⟩
        by_cases h : a.val.2 ≤ 0
        · simpa only [f, if_pos h, hta] using agree a (le_antisymm h ha)
        · simp only [f, if_neg h, hta]
  have hc : IsClosed unitCircle := by
    unfold unitCircle
    exact isClosed_eq (by fun_prop) continuous_const
  have hB : Bornology.IsBounded unitCircle := by
    apply (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)).subset
    intro a ha
    have hb₁ : |a.1| ≤ 1 := abs_le_of_sq_le_sq (by
      have hh : a.1 ^ 2 + a.2 ^ 2 = 1 := ha
      nlinarith [sq_nonneg a.2]) zero_le_one
    have hb₂ : |a.2| ≤ 1 := abs_le_of_sq_le_sq (by
      have hh : a.1 ^ 2 + a.2 ^ 2 = 1 := ha
      nlinarith [sq_nonneg a.1]) zero_le_one
    simpa [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] using
      (max_le_iff.mpr ⟨hb₁, hb₂⟩)
  letI : CompactSpace unitCircle := isCompact_iff_compactSpace.mp (Metric.isCompact_of_isClosed_isBounded hc hB)
  exact ⟨((hf.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hRange)).symm⟩

private theorem region_eq_component {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    {a : ℝ × ℝ} (ha : a ∈ O) :
    {b | b ∈ O ∧ LinkedIn O a b} = connectedComponentIn O a := by
  ext b
  constructor
  · rintro ⟨hb, rfl | ⟨P, hP, hPO⟩⟩
    · exact mem_connectedComponentIn ha
    · obtain ⟨_, f, hf, hr, h0, h1⟩ := hP
      have hp : IsPreconnected P := hr ▸ isPreconnected_range hf.continuous
      exact hp.subset_connectedComponentIn (hr ▸ ⟨0, h0⟩) hPO (hr ▸ ⟨1, h1⟩)
  · intro hb
    let Q := connectedComponentIn O a
    have hLink := linkedIn_of_isOpen_isPreconnected Q hO.connectedComponentIn
      isPreconnected_connectedComponentIn a b (mem_connectedComponentIn ha) hb
    refine ⟨connectedComponentIn_subset _ _ hb, ?_⟩
    rcases hLink with heq | ⟨e, he, hsub⟩
    · exact Or.inl heq
    · exact Or.inr ⟨e, he, hsub.trans (connectedComponentIn_subset _ _)⟩

private theorem encard_regions_complex (F : ℂ ≃ₜ ℝ × ℝ)
    (O : Set (ℝ × ℝ)) (hO : IsOpen O) :
    (regions O).encard =
      ({R | ∃ a ∈ F ⁻¹' O, R = connectedComponentIn (F ⁻¹' O) a} : Set (Set ℂ)).encard := by
  let f (S : Set (ℝ × ℝ)) := F.symm '' S
  have hf : Function.Injective f := by
    intro S T h
    have h' := congrArg (fun V : Set ℂ => F '' V) h
    simpa [f, Set.image_image, Function.comp_def] using h'
  have hTransport {a : ℝ × ℝ} (ha : a ∈ O) :
      f (connectedComponentIn O a) = connectedComponentIn (F ⁻¹' O) (F.symm a) := by
    simpa only [f, F.image_symm] using F.symm.image_connectedComponentIn ha
  have hSet : f '' regions O = {R | ∃ a ∈ F ⁻¹' O,
      R = connectedComponentIn (F ⁻¹' O) a} := by
    ext R
    constructor
    · rintro ⟨P, ⟨a, ha, hP⟩, rfl⟩
      refine ⟨F.symm a, by simpa, ?_⟩
      rw [hP, region_eq_component hO ha, hTransport ha]
    · rintro ⟨a, ha, rfl⟩
      have haO : F a ∈ O := ha
      refine ⟨connectedComponentIn O (F a), ⟨F a, haO, (region_eq_component hO haO).symm⟩, ?_⟩
      simpa using hTransport haO
  rw [← hSet]
  exact (hf.encard_image (regions O)).symm

private theorem split_region_count {K C I J : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hC : IsCompact C)
    (hMeet : IsPreconnected (K ∩ C)) (hNew : IsPreconnected (C \ K))
    (hNewNonempty : (C \ K).Nonempty)
    (hI : IsOpen I) (hJ : IsOpen J) (hIc : IsPreconnected I) (hJc : IsPreconnected J)
    (hDisj : Disjoint I J) (hCover : I ∪ J = Cᶜ)
    (hFrontI : frontier I = C) (hFrontJ : frontier J = C) :
    (regions (K ∪ C)ᶜ).encard = (regions Kᶜ).encard + 1 := by
  let F := Complex.equivRealProdCLM.toHomeomorph
  let k := F ⁻¹' K
  let c := F ⁻¹' C
  let i := F ⁻¹' I
  let j := F ⁻¹' J
  have hMeet' : IsPreconnected (k ∩ c) := F.isPreconnected_preimage.mpr hMeet
  have hNew' : IsPreconnected (c \ k) := F.isPreconnected_preimage.mpr hNew
  have hNe' : (c \ k).Nonempty := by
    obtain ⟨a, ha⟩ := hNewNonempty
    exact ⟨F.symm a, by simpa [c, k] using ha⟩
  have hCover' : i ∪ j = cᶜ := congrArg (fun s => F ⁻¹' s) hCover
  have hFrontI' : frontier i = c := by
    change frontier (F ⁻¹' I) = F ⁻¹' C
    rw [← F.preimage_frontier, hFrontI]
  have hFrontJ' : frontier j = c := by
    change frontier (F ⁻¹' J) = F ⁻¹' C
    rw [← F.preimage_frontier, hFrontJ]
  obtain ⟨D, hD, hEq, hne, hNotI, hNotJ⟩ :=
    DiestelGraphTheory.components_after_adding_Jordan_curve k c i j
      (F.isCompact_preimage.mpr hK) (F.isCompact_preimage.mpr hC) hMeet' hNew' hNe'
      (hI.preimage F.continuous) (hJ.preimage F.continuous)
      (F.isPreconnected_preimage.mpr hIc) (F.isPreconnected_preimage.mpr hJc)
      (hDisj.preimage _) hCover' hFrontI' hFrontJ'
  rw [encard_regions_complex F _ (hK.union hC).isClosed.isOpen_compl,
      encard_regions_complex F _ hK.isClosed.isOpen_compl]
  change ({R | ∃ a ∈ (k ∪ c)ᶜ, R = connectedComponentIn (k ∪ c)ᶜ a} : Set (Set ℂ)).encard =
    ({R | ∃ a ∈ kᶜ, R = connectedComponentIn kᶜ a} : Set (Set ℂ)).encard + 1
  rw [hEq, Set.encard_union_eq, Set.encard_pair hne]
  · rw [show (2 : ℕ∞) = 1 + 1 by decide, ← add_assoc, Set.encard_sdiff_singleton_add_one hD]
  · apply Set.disjoint_left.mpr
    intro a ha hb
    rcases Set.mem_insert_iff.mp hb with rfl | h
    · exact hNotI ha.1
    · rcases Set.mem_singleton_iff.mp h with rfl
      exact hNotJ ha.1

private theorem arc_open_part {x y : ℝ × ℝ} {e : Set (ℝ × ℝ)} (h : IsArcBetween e x y) :
    IsPreconnected (e \ {x, y}) ∧ (e \ {x, y}).Nonempty := by
  obtain ⟨_, f, hf, hr, h0, h1⟩ := h
  have he : e \ {x, y} = f '' Ioo (0 : unitInterval) 1 := by
    ext z
    constructor
    · rintro ⟨hz, hne⟩
      rw [← hr] at hz
      obtain ⟨t, rfl⟩ := hz
      have ht0 : t ≠ 0 := fun h => hne (mem_insert_iff.mpr (Or.inl (h ▸ h0)))
      have ht1 : t ≠ 1 := fun h => hne (mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr (h ▸ h1))))
      exact ⟨t, ⟨lt_of_le_of_ne unitInterval.nonneg' ht0.symm,
        lt_of_le_of_ne unitInterval.le_one' ht1⟩, rfl⟩
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨hr ▸ ⟨t, rfl⟩, ?_⟩
      intro h
      rcases mem_insert_iff.mp h with h | h
      · exact ht0.ne' (hf.injective (h.trans h0.symm))
      · exact ht1.ne (hf.injective ((mem_singleton_iff.mp h).trans h1.symm))
  rw [he]
  refine ⟨isPreconnected_Ioo.image f hf.continuous.continuousOn, ?_⟩
  let t : unitInterval := ⟨1 / 2, by norm_num⟩
  refine ⟨f t, t, ?_, rfl⟩
  change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
  norm_num

private theorem deletion_with_encard (G : PlaneGraph) (hG : G.toSimpleGraph.Connected)
    (hT : ¬ G.toSimpleGraph.IsTree) :
    ∃ H : PlaneGraph, H.toSimpleGraph.Connected ∧ H.V = G.V ∧
      (∃ e ∈ G.E, H.E = G.E \ {e}) ∧ Nat.card H.E + 1 = Nat.card G.E ∧
      G.faces.encard = H.faces.encard + 1 := by
  classical
  have hcyc : ¬ G.toSimpleGraph.IsAcyclic := fun h => hT ⟨hG, h⟩
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge] at hcyc
  push_neg at hcyc
  obtain ⟨x, y, hxy, hnb⟩ := hcyc
  have hxyn : x.val ≠ y.val := fun h => hxy.ne (Subtype.ext h)
  change x ≠ y ∧ ((∃ e ∈ G.E, IsArcBetween e x.val y.val) ∨
    ∃ e ∈ G.E, IsArcBetween e y.val x.val) at hxy
  obtain ⟨e, he, heArc⟩ : ∃ e ∈ G.E, IsArcBetween e x.val y.val := by
    rcases hxy.2 with ⟨e, he, h⟩ | ⟨e, he, h⟩
    · exact ⟨e, he, h⟩
    · exact ⟨e, he, arc_reverse h⟩
  obtain ⟨H, hV, hE, hH, hCount, hDrawing⟩ := plane_delete_nonbridge G x y e he heArc hG hnb
  let xH : H.V := ⟨x.val, hV.symm ▸ x.property⟩
  let yH : H.V := ⟨y.val, hV.symm ▸ y.property⟩
  have hxyH : xH ≠ yH := fun h => hxyn (congrArg (fun v : H.V => v.val) h)
  obtain ⟨w, hw⟩ := hH.exists_isPath xH yH
  obtain ⟨E, p, hEsmall, hp, hpRange, _⟩ := plane_path_realization H w hw hxyH
  obtain ⟨f, hf, hfRange, hf0, hf1⟩ := heArc.2
  let q : Path x.val y.val :=
    { toFun := f, continuous_toFun := hf.continuous, source' := hf0, target' := hf1 }
  have hqRange : range q = e := hfRange
  have heG : e ⊆ G.pointSet := fun _ hz => Or.inr (mem_sUnion.mpr ⟨e, he, hz⟩)
  have hEnds : arcEnds e = {x.val, y.val} := arc_ends_eq heArc
  have hUnion : G.pointSet = H.pointSet ∪ e := by
    rw [hDrawing]
    ext z
    constructor
    · intro hz
      by_cases hze : z ∈ e
      · exact Or.inr hze
      · exact Or.inl ⟨hz, fun h => hze h.1⟩
    · rintro (h | h)
      · exact h.1
      · exact heG h
  have hIntersect : H.pointSet ∩ e = {x.val, y.val} := by
    rw [hDrawing]
    ext z
    constructor
    · rintro ⟨⟨_, hNoInterior⟩, hz⟩
      by_contra hn
      exact hNoInterior ⟨hz, by rw [hEnds]; exact hn⟩
    · intro hz
      have hze : z ∈ e := by
        rcases Set.mem_insert_iff.mp hz with h | h
        · rw [h]
          exact hfRange ▸ ⟨0, hf0⟩
        · rw [Set.mem_singleton_iff.mp h]
          exact hfRange ▸ ⟨1, hf1⟩
      exact ⟨⟨heG hze, fun h => h.2 (hEnds.symm ▸ hz)⟩, hze⟩
  have hPsmall : range p ⊆ H.pointSet := by
    rw [hpRange]
    exact fun _ h => Or.inr (sUnion_mono hEsmall h)
  have hMeet (z : ℝ × ℝ) (hzp : z ∈ range p) (hzq : z ∈ range q) :
      z = x.val ∨ z = y.val := by
    rw [hqRange] at hzq
    have h : z ∈ H.pointSet ∩ e := ⟨hPsmall hzp, hzq⟩
    rw [hIntersect] at h
    simpa only [mem_insert_iff, mem_singleton_iff] using h
  let C := range p ∪ range q
  have hCUnion : H.pointSet ∪ C = G.pointSet := by
    rw [hUnion, ← hqRange]
    change _ ∪ (_ ∪ _) = _ ∪ _
    rw [← union_assoc, union_eq_left.mpr hPsmall]
  have hKC : H.pointSet ∩ C = range p := by
    rw [show C = range p ∪ e from congrArg (range p ∪ ·) hqRange,
      inter_union_distrib_left, inter_eq_right.mpr hPsmall, hIntersect, union_eq_left]
    intro a ha
    rcases mem_insert_iff.mp ha with h | h
    · rw [h]
      exact p.source_mem_range
    · rw [mem_singleton_iff.mp h]
      exact p.target_mem_range
  have hCE : C \ H.pointSet = e \ {x.val, y.val} := by
    rw [show C = range p ∪ e from congrArg (range p ∪ ·) hqRange, ← hIntersect]
    ext z
    change ((z ∈ range p ∨ z ∈ e) ∧ z ∉ H.pointSet) ↔
      (z ∈ e ∧ ¬ (z ∈ H.pointSet ∧ z ∈ e))
    constructor
    · rintro ⟨hz | hz, h⟩
      · exact (h (hPsmall hz)).elim
      · exact ⟨hz, fun hh => h hh.1⟩
    · rintro ⟨hz, h⟩
      exact ⟨Or.inr hz, fun h' => h ⟨h', hz⟩⟩
  obtain ⟨I, J, hI, hJ, hIc, hJc, hDisj, hCover, hFrontI, hFrontJ⟩ :=
    jordan_prod (join_arcs_as_circle p q hp hf.injective hMeet)
  have hC : IsCompact C := (isCompact_range p.continuous).union (isCompact_range q.continuous)
  have hKCc : IsPreconnected (H.pointSet ∩ C) := hKC.symm ▸ isPreconnected_range p.continuous
  have hCEc := arc_open_part heArc
  rw [← hCE] at hCEc
  refine ⟨H, hH, hV, ⟨e, he, hE⟩, hCount, ?_⟩
  have hCard := split_region_count (drawing_compact H) hC hKCc hCEc.1 hCEc.2
    hI hJ hIc.isPreconnected hJc.isPreconnected hDisj hCover hFrontI hFrontJ
  rw [hCUnion] at hCard
  exact hCard

private theorem transfer_card {G H : PlaneGraph} (hH : H.faces.Finite)
    (hCount : G.faces.encard = H.faces.encard + 1) :
    G.faces.Finite ∧ Nat.card G.faces = Nat.card H.faces + 1 := by
  have heq : G.faces.encard = ((H.faces.ncard + 1 : ℕ) : ℕ∞) := by
    simpa [Nat.cast_add, hH.cast_ncard_eq] using hCount
  have hG := Set.finite_of_encard_eq_coe heq
  refine ⟨hG, ?_⟩
  rw [← hG.cast_ncard_eq] at heq
  change G.faces.ncard = H.faces.ncard + 1
  exact_mod_cast heq

private theorem connected_faces_finite (G : PlaneGraph) (hG : G.toSimpleGraph.Connected) :
    G.faces.Finite := by
  classical
  suffices aux : ∀ n (K : PlaneGraph), Nat.card K.E = n → K.toSimpleGraph.Connected →
      K.faces.Finite from aux (Nat.card G.E) G rfl hG
  intro n
  refine Nat.strongRecOn n ?_
  intro m ih K hm hK
  by_cases hT : K.toSimpleGraph.IsTree
  · have hOne := plane_tree_one_face K hT
    exact Set.finite_of_ncard_pos (by change 0 < Nat.card K.faces; omega)
  · obtain ⟨H, hH, _, _, he, hCount⟩ := deletion_with_encard K hK hT
    have hlt : Nat.card H.E < m := by omega
    exact (transfer_card (ih _ hlt H rfl hH) hCount).1

theorem solution (G : PlaneGraph) (hG : G.toSimpleGraph.Connected)
    (hT : ¬ G.toSimpleGraph.IsTree) :
    ∃ H : PlaneGraph, H.toSimpleGraph.Connected ∧ H.V = G.V ∧
      (∃ e ∈ G.E, H.E = G.E \ {e}) ∧
      Nat.card H.E + 1 = Nat.card G.E ∧
      Nat.card H.faces + 1 = Nat.card G.faces := by
  obtain ⟨H, hH, hV, he, hEdges, hFaces⟩ := deletion_with_encard G hG hT
  exact ⟨H, hH, hV, he, hEdges, (transfer_card (connected_faces_finite H hH) hFaces).2.symm⟩
