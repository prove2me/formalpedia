-- Prove2me | solution 1 for MISInducedMinor.alpha_GF_le
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T11:10:03.757451+00:00
-- url     : https://prove2.me/submissions/6bfbc3fe-9639-468f-9d1a-f35c6b39e629

import Mathlib
import Definitions.hex_1b.hex_30.Def_MISInducedMinor_GF
import Definitions.hex_d1.hex_53.Def_MISInducedMinor_maxCut
import Definitions.hex_19.hex_8e.Def_MISInducedMinor_addTerm

set_option autoImplicit false

namespace MISInducedMinor

open Finset

section
variable {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]

lemma mem_edgeList' (p : Fin n × Fin n) : p ∈ edgeList F ↔ p.1 < p.2 ∧ F.Adj p.1 p.2 := by
  obtain ⟨a, b⟩ := p
  simp only [edgeList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  constructor
  · rintro ⟨a', b', h⟩
    split_ifs at h with hh
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hh
  · intro h
    exact ⟨a, b, by rw [if_pos h]⟩

lemma edgeList_nodup : (edgeList F).Nodup := by
  unfold edgeList
  rw [List.nodup_flatMap]
  constructor
  · intro a _
    apply List.Nodup.filterMap _ (List.nodup_finRange n)
    intro b b' p hb hb'
    split_ifs at hb hb' <;> simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at hb hb'
    exact (Prod.mk.inj (hb.trans hb'.symm)).2
  · apply (List.pairwise_lt_finRange n).imp
    intro a a' hlt
    rw [Function.onFun, List.disjoint_left]
    intro p hp hp'
    simp only [List.mem_filterMap, List.mem_finRange, true_and] at hp hp'
    obtain ⟨b, hb⟩ := hp
    obtain ⟨b', hb'⟩ := hp'
    split_ifs at hb hb'
    rw [Option.some.injEq] at hb hb'
    rw [← hb'] at hb
    have := congrArg Prod.fst hb
    simp only at this
    exact absurd this (ne_of_lt hlt)

abbrev ea (t : Fin (edgeList F).length) : Fin n := ((edgeList F).get t).1
abbrev eb (t : Fin (edgeList F).length) : Fin n := ((edgeList F).get t).2

lemma ea_lt (t : Fin (edgeList F).length) : ea F t < eb F t :=
  ((mem_edgeList' F _).1 (List.get_mem _ t)).1

lemma ea_adj (t : Fin (edgeList F).length) : F.Adj (ea F t) (eb F t) :=
  ((mem_edgeList' F _).1 (List.get_mem _ t)).2

lemma addTerm_eq : addTerm F = ∑ t : Fin (edgeList F).length, ((eb F t).val - (ea F t).val) := by
  unfold addTerm
  rw [← Fin.sum_univ_fun_getElem]
  simp [ea, eb]

lemma get_inj {t t' : Fin (edgeList F).length} (h1 : ea F t = ea F t') (h2 : eb F t = eb F t') :
    t = t' :=
  (edgeList_nodup F).get_inj_iff.1 (Prod.ext h1 h2)

/-- Cut edges with respect to `A`. -/
def IsCut (A : Finset (Fin n)) (t : Fin (edgeList F).length) : Prop :=
  (ea F t ∈ A ∧ eb F t ∉ A) ∨ (eb F t ∈ A ∧ ea F t ∉ A)

instance (A : Finset (Fin n)) (t : Fin (edgeList F).length) : Decidable (IsCut F A t) := by
  unfold IsCut; infer_instance

lemma cut_card (A : Finset (Fin n)) :
    (univ.filter (fun t => IsCut F A t)).card = cutCount F A := by
  classical
  unfold cutCount
  apply card_bij (fun t _ => if ea F t ∈ A then (ea F t, eb F t) else (eb F t, ea F t))
  · intro t ht
    rw [mem_filter] at ht
    replace ht := ht.2
    unfold IsCut at ht
    have hadj := ea_adj F t
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_pos h1, mem_filter, mem_product, mem_compl]; exact ⟨⟨h1, h2⟩, hadj⟩
    · rw [if_neg h2, mem_filter, mem_product, mem_compl]; exact ⟨⟨h1, h2⟩, hadj.symm⟩
  · intro t1 _ t2 _ h
    have l1 := ea_lt F t1
    have l2 := ea_lt F t2
    split_ifs at h <;> simp only [Prod.mk.injEq] at h
    · exact get_inj F h.1 h.2
    · exact absurd (h.1 ▸ h.2 ▸ l1) (not_lt.2 l2.le)
    · exact absurd (h.1 ▸ h.2 ▸ l1) (not_lt.2 l2.le)
    · exact get_inj F h.2 h.1
  · intro p hp
    simp only [mem_filter, mem_product, mem_compl] at hp
    obtain ⟨⟨hpA, hpB⟩, hadj⟩ := hp
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · obtain ⟨t, ht⟩ := List.mem_iff_get.1 ((mem_edgeList' F (p.1, p.2)).2 ⟨hlt, hadj⟩)
      have e1 : ea F t = p.1 := by show ((edgeList F).get t).1 = p.1; rw [ht]
      have e2 : eb F t = p.2 := by show ((edgeList F).get t).2 = p.2; rw [ht]
      refine ⟨t, ?_, ?_⟩
      · rw [mem_filter]; refine ⟨mem_univ _, ?_⟩; unfold IsCut; left; rw [e1, e2]; exact ⟨hpA, hpB⟩
      · rw [if_pos (e1 ▸ hpA), e1, e2]
    · exact absurd (heq ▸ hadj) (F.irrefl)
    · obtain ⟨t, ht⟩ := List.mem_iff_get.1 ((mem_edgeList' F (p.2, p.1)).2 ⟨hgt, hadj.symm⟩)
      have e1 : ea F t = p.2 := by show ((edgeList F).get t).1 = p.2; rw [ht]
      have e2 : eb F t = p.1 := by show ((edgeList F).get t).2 = p.1; rw [ht]
      refine ⟨t, ?_, ?_⟩
      · rw [mem_filter]; refine ⟨mem_univ _, ?_⟩; unfold IsCut; right; rw [e1, e2]; exact ⟨hpA, hpB⟩
      · rw [if_neg (e1 ▸ hpB), e1, e2]

lemma keep_row {x : Fin (2 * (edgeList F).length) × Fin (2 * n - 1) × Fin 2} (hx : x ∈ keep F)
    (t : Fin (edgeList F).length) (s : Fin 2) (hr : x.1.val = 2 * t.val + s.val) :
    (x.2.1.val = 2 * (ea F t).val ∧ x.2.2 = s) ∨ (x.2.1.val = 2 * (eb F t).val ∧ x.2.2 ≠ s) ∨
      (2 * (ea F t).val < x.2.1.val ∧ x.2.1.val < 2 * (eb F t).val) := by
  obtain ⟨t', s', h1, h2⟩ := hx
  have hs := s.isLt
  have hs' := s'.isLt
  have htt : t' = t := Fin.ext (by omega)
  have hss : s' = s := Fin.ext (by omega)
  subst htt hss
  exact h2

end

lemma card_rows {m : ℕ} {β : Type*} (S : Finset (Fin (2 * m) × β)) :
    S.card = ∑ t : Fin m, ∑ s : Fin 2, (S.filter (fun x => x.1.val = 2 * t.val + s.val)).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun x => ((⟨x.1.val / 2, by omega⟩ : Fin m),
    (⟨x.1.val % 2, by omega⟩ : Fin 2))) (t := univ) (fun _ _ => mem_univ _)]
  rw [← Fintype.sum_prod_type']
  apply sum_congr rfl
  intro ts _
  congr 1
  apply filter_congr
  intro x _
  simp only [Prod.ext_iff, Fin.ext_iff]
  have := ts.2.isLt
  omega

lemma nc1 (X : Finset ℕ) (L k : ℕ) (hX : ∀ u ∈ X, L ≤ u ∧ u ≤ L + 2 * k)
    (hnc : ∀ u ∈ X, ∀ v ∈ X, u ≠ v + 1) : X.card ≤ k + 1 := by
  calc X.card = (X.image (fun u => (u - L) / 2)).card := by
        rw [card_image_of_injOn]
        intro u hu v hv h
        simp only at h
        have h1 := hX u hu; have h2 := hX v hv
        have h3 := hnc u hu v hv; have h4 := hnc v hv u hu
        omega
    _ ≤ (range (k + 1)).card := by
        apply card_le_card
        intro y hy
        simp only [mem_image] at hy
        obtain ⟨u, hu, rfl⟩ := hy
        have := hX u hu
        rw [mem_range]; omega
    _ = k + 1 := card_range _

lemma nc2 (X : Finset ℕ) (L k : ℕ) (hX : ∀ u ∈ X, L ≤ u ∧ u ≤ L + 2 * k)
    (hnc : ∀ u ∈ X, ∀ v ∈ X, u ≠ v + 1) (hend : L ∉ X ∨ L + 2 * k ∉ X) : X.card ≤ k := by
  rcases hend with h | h
  · calc X.card = (X.image (fun u => (u - L - 1) / 2)).card := by
          rw [card_image_of_injOn]
          intro u hu v hv huv
          simp only at huv
          have h1 := hX u hu; have h2 := hX v hv
          have h3 := hnc u hu v hv; have h4 := hnc v hv u hu
          have h5 : u ≠ L := fun e => h (e ▸ hu)
          have h6 : v ≠ L := fun e => h (e ▸ hv)
          omega
      _ ≤ (range k).card := by
          apply card_le_card
          intro y hy
          simp only [mem_image] at hy
          obtain ⟨u, hu, rfl⟩ := hy
          have := hX u hu
          have h5 : u ≠ L := fun e => h (e ▸ hu)
          rw [mem_range]; omega
      _ = k := card_range _
  · calc X.card = (X.image (fun u => (u - L) / 2)).card := by
          rw [card_image_of_injOn]
          intro u hu v hv huv
          simp only at huv
          have h1 := hX u hu; have h2 := hX v hv
          have h3 := hnc u hu v hv; have h4 := hnc v hv u hu
          omega
      _ ≤ (range k).card := by
          apply card_le_card
          intro y hy
          simp only [mem_image] at hy
          obtain ⟨u, hu, rfl⟩ := hy
          have := hX u hu
          have h5 : u ≠ L + 2 * k := fun e => h (e ▸ hu)
          rw [mem_range]; omega
      _ = k := card_range _

section
variable {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]

theorem upper (s : Finset ↥(keep F)) (hs : (GF F).IsIndepSet (s : Set ↥(keep F))) :
    s.card ≤ maxCut F + 2 * addTerm F := by
  classical
  let S : Finset (Fin (2 * (edgeList F).length) × Fin (2 * n - 1) × Fin 2) :=
    s.map (Function.Embedding.subtype _)
  have hSc : S.card = s.card := card_map _
  have hmemS : ∀ x, x ∈ S → x ∈ keep F := by
    intro x hx
    simp only [S, mem_map, Function.Embedding.coe_subtype] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.2
  have hind : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ¬ (bonnetG (2 * (edgeList F).length) (2 * n - 1)).Adj x y := by
    intro x hx y hy hne
    simp only [S, mem_map, Function.Embedding.coe_subtype] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    have hne' : x' ≠ y' := fun h => hne (h ▸ rfl)
    exact hs (mem_coe.2 hx') (mem_coe.2 hy') hne'
  have hside : ∀ x ∈ S, ∀ y ∈ S, x.2.1 = y.2.1 → x.2.2 = y.2.2 := by
    intro x hx y hy hc
    by_contra h
    have hne : x ≠ y := fun e => h (e ▸ rfl)
    exact hind x hx y hy hne (Or.inl ⟨hc, h⟩)
  have hrow : ∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 → x.2.1.val + 1 ≠ y.2.1.val := by
    intro x hx y hy hr hc
    have hne : x ≠ y := by
      intro e; rw [e] at hc; omega
    exact hind x hx y hy hne (Or.inr ⟨hr, Or.inl hc⟩)
  have hinj : ∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 → x.2.1 = y.2.1 → x = y := by
    intro x hx y hy hr hc
    exact Prod.ext hr (Prod.ext hc (hside x hx y hy hc))
  let A : Finset (Fin n) := univ.filter (fun v => ∃ x ∈ S, x.2.1.val = 2 * v.val ∧ x.2.2 = 0)
  let Full : Fin (edgeList F).length → Fin 2 → Prop := fun t sd =>
    (∃ x ∈ S, x.1.val = 2 * t.val + sd.val ∧ x.2.1.val = 2 * (ea F t).val) ∧
      (∃ x ∈ S, x.1.val = 2 * t.val + sd.val ∧ x.2.1.val = 2 * (eb F t).val)
  have hrowb : ∀ (t : Fin (edgeList F).length) (sd : Fin 2),
      (S.filter (fun x => x.1.val = 2 * t.val + sd.val)).card ≤
        ((eb F t).val - (ea F t).val) + (if Full t sd then 1 else 0) := by
    intro t sd
    set R := S.filter (fun x => x.1.val = 2 * t.val + sd.val) with hR
    have hlt : (ea F t).val < (eb F t).val := ea_lt F t
    have hcard : R.card = (R.image (fun x => x.2.1.val)).card := by
      rw [card_image_of_injOn]
      intro x hx y hy h
      rw [hR, coe_filter] at hx hy
      exact hinj x hx.1 y hy.1 (Fin.ext (by rw [hx.2, hy.2])) (Fin.ext h)
    have hX : ∀ u ∈ R.image (fun x => x.2.1.val), 2 * (ea F t).val ≤ u ∧
        u ≤ 2 * (ea F t).val + 2 * ((eb F t).val - (ea F t).val) := by
      intro u hu
      rw [mem_image] at hu
      obtain ⟨x, hx, rfl⟩ := hu
      rw [hR, mem_filter] at hx
      have := keep_row F (hmemS x hx.1) t sd hx.2
      omega
    have hnc : ∀ u ∈ R.image (fun x => x.2.1.val), ∀ v ∈ R.image (fun x => x.2.1.val),
        u ≠ v + 1 := by
      intro u hu v hv
      rw [mem_image] at hu hv
      obtain ⟨x, hx, rfl⟩ := hu
      obtain ⟨y, hy, rfl⟩ := hv
      rw [hR, mem_filter] at hx hy
      exact (hrow y hy.1 x hx.1 (Fin.ext (by rw [hx.2, hy.2]))).symm
    rw [hcard]
    split_ifs with hfull
    · exact nc1 _ _ _ hX hnc
    · rw [add_zero]
      apply nc2 _ _ _ hX hnc
      by_cases h1 : 2 * (ea F t).val ∈ R.image (fun x => x.2.1.val)
      · right
        intro h2
        apply hfull
        rw [mem_image] at h1 h2
        obtain ⟨x, hx, hxc⟩ := h1
        obtain ⟨y, hy, hyc⟩ := h2
        rw [hR, mem_filter] at hx hy
        exact ⟨⟨x, hx.1, hx.2, hxc⟩, ⟨y, hy.1, hy.2, by omega⟩⟩
      · left; exact h1
  have hfull0 : ∀ t, Full t 0 → ea F t ∈ A ∧ eb F t ∉ A := by
    intro t ⟨⟨x, hx, hxr, hxc⟩, ⟨y, hy, hyr, hyc⟩⟩
    have hlt : (ea F t).val < (eb F t).val := ea_lt F t
    have kx := keep_row F (hmemS x hx) t 0 hxr
    have ky := keep_row F (hmemS y hy) t 0 hyr
    have xs : x.2.2 = 0 := by
      rcases kx with h | h | h
      · exact h.2
      · omega
      · omega
    have ys : y.2.2 ≠ 0 := by
      rcases ky with h | h | h
      · omega
      · exact h.2
      · omega
    refine ⟨mem_filter.2 ⟨mem_univ _, x, hx, hxc, xs⟩, ?_⟩
    intro hb
    obtain ⟨_, z, hz, hzc, hzs⟩ := mem_filter.1 hb
    exact ys ((hside z hz y hy (Fin.ext (by omega))).symm.trans hzs)
  have hfull1 : ∀ t, Full t 1 → eb F t ∈ A ∧ ea F t ∉ A := by
    intro t ⟨⟨x, hx, hxr, hxc⟩, ⟨y, hy, hyr, hyc⟩⟩
    have hlt : (ea F t).val < (eb F t).val := ea_lt F t
    have kx := keep_row F (hmemS x hx) t 1 hxr
    have ky := keep_row F (hmemS y hy) t 1 hyr
    have xs : x.2.2 = 1 := by
      rcases kx with h | h | h
      · exact h.2
      · omega
      · omega
    have ys : y.2.2 = 0 := by
      rcases ky with h | h | h
      · omega
      · have := h.2
        have hv := y.2.2.isLt
        apply Fin.ext
        have : y.2.2.val ≠ 1 := fun e => this (Fin.ext e)
        simp only [Fin.val_zero]
        omega
      · omega
    refine ⟨mem_filter.2 ⟨mem_univ _, y, hy, hyc, ys⟩, ?_⟩
    intro ha
    obtain ⟨_, z, hz, hzc, hzs⟩ := mem_filter.1 ha
    have := (hside z hz x hx (Fin.ext (by omega)))
    rw [hzs, xs] at this
    exact absurd this (by decide)
  have hper : ∀ t : Fin (edgeList F).length,
      ∑ sd : Fin 2, (S.filter (fun x => x.1.val = 2 * t.val + sd.val)).card ≤
        2 * ((eb F t).val - (ea F t).val) + (if IsCut F A t then 1 else 0) := by
    intro t
    rw [Fin.sum_univ_two]
    have h0 := hrowb t 0
    have h1 := hrowb t 1
    by_cases p0 : Full t 0 <;> by_cases p1 : Full t 1
    · exact absurd (hfull0 t p0).1 (hfull1 t p1).2
    · rw [if_pos p0] at h0; rw [if_neg p1] at h1
      rw [if_pos (show IsCut F A t from Or.inl (hfull0 t p0))]; omega
    · rw [if_neg p0] at h0; rw [if_pos p1] at h1
      rw [if_pos (show IsCut F A t from Or.inr (hfull1 t p1))]; omega
    · rw [if_neg p0] at h0; rw [if_neg p1] at h1
      split_ifs <;> omega
  rw [← hSc, card_rows S]
  calc ∑ t : Fin (edgeList F).length, ∑ sd : Fin 2,
        (S.filter (fun x => x.1.val = 2 * t.val + sd.val)).card
      ≤ ∑ t : Fin (edgeList F).length,
          (2 * ((eb F t).val - (ea F t).val) + (if IsCut F A t then 1 else 0)) :=
        sum_le_sum (fun t _ => hper t)
    _ = 2 * addTerm F + cutCount F A := by
        rw [sum_add_distrib, ← mul_sum, addTerm_eq, ← cut_card F A, card_filter]
    _ ≤ maxCut F + 2 * addTerm F := by
        have : cutCount F A ≤ maxCut F := Finset.le_sup (f := fun A => cutCount F A) (mem_univ A)
        omega

end

section
variable {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]

theorem lower : ∃ s : Finset ↥(keep F), (GF F).IsNIndepSet (maxCut F + 2 * addTerm F) s := by
  classical
  obtain ⟨A, -, hA⟩ := Finset.exists_mem_eq_sup (univ : Finset (Finset (Fin n))) univ_nonempty
    (fun A => cutCount F A)
  have hmax : maxCut F = cutCount F A := hA
  let sg : ℕ → Fin 2 := fun j => if h : j < n then (if (⟨j, h⟩ : Fin n) ∈ A then 0 else 1) else 0
  let sideOf : ℕ → Fin 2 := fun l => if l % 2 = 0 then sg (l / 2) else 0
  let full : Fin (edgeList F).length → Fin 2 → Prop := fun t sd =>
    IsCut F A t ∧ sd = sg (ea F t).val
  let cols : Fin (edgeList F).length → Fin 2 → Finset ℕ := fun t sd =>
    if full t sd then
      (range ((eb F t).val - (ea F t).val + 1)).image (fun i => 2 * (ea F t).val + 2 * i)
    else (range ((eb F t).val - (ea F t).val)).image (fun i => 2 * (ea F t).val + 2 * i + 1)
  let chosen : (Fin (2 * (edgeList F).length) × Fin (2 * n - 1) × Fin 2) → Prop := fun x =>
    ∃ t sd, x.1.val = 2 * t.val + sd.val ∧ x.2.1.val ∈ cols t sd ∧ x.2.2 = sideOf x.2.1.val
  let S := (univ : Finset (Fin (2 * (edgeList F).length) × Fin (2 * n - 1) × Fin 2)).filter chosen
  have hsg : ∀ v : Fin n, sg v.val = if v ∈ A then 0 else 1 := by
    intro v; simp only [sg, dif_pos v.isLt]
  have hside2 : ∀ v : Fin n, sideOf (2 * v.val) = if v ∈ A then 0 else 1 := by
    intro v
    simp only [sideOf]
    rw [if_pos (by omega), show 2 * v.val / 2 = v.val by omega]
    exact hsg v
  have hcolmem : ∀ t sd l, l ∈ cols t sd →
      (full t sd ∧ ∃ i, i ≤ (eb F t).val - (ea F t).val ∧ l = 2 * (ea F t).val + 2 * i) ∨
      (¬ full t sd ∧ ∃ i, i < (eb F t).val - (ea F t).val ∧ l = 2 * (ea F t).val + 2 * i + 1) := by
    intro t sd l hl
    simp only [cols] at hl
    split_ifs at hl with hf
    · left
      rw [mem_image] at hl
      obtain ⟨i, hi, rfl⟩ := hl
      exact ⟨hf, i, by rw [mem_range] at hi; omega, rfl⟩
    · right
      rw [mem_image] at hl
      obtain ⟨i, hi, rfl⟩ := hl
      exact ⟨hf, i, by rw [mem_range] at hi; omega, rfl⟩
  have hrowuniq : ∀ (t t' : Fin (edgeList F).length) (sd sd' : Fin 2),
      2 * t.val + sd.val = 2 * t'.val + sd'.val → t = t' ∧ sd = sd' := by
    intro t t' sd sd' h
    have := sd.isLt; have := sd'.isLt
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  have hkeep : ∀ x, chosen x → x ∈ keep F := by
    rintro x ⟨t, sd, hr, hl, hs⟩
    have hlt : (ea F t).val < (eb F t).val := ea_lt F t
    refine ⟨t, sd, hr, ?_⟩
    rcases hcolmem t sd _ hl with ⟨hf, i, hi, hli⟩ | ⟨hf, i, hi, hli⟩
    · by_cases h0 : i = 0
      · left
        refine ⟨by rw [hli, h0]; rfl, ?_⟩
        rw [hs, hli, h0, mul_zero, add_zero, hside2, hf.2, hsg]
      · by_cases h1 : i = (eb F t).val - (ea F t).val
        · right; left
          have hcol : x.2.1.val = 2 * (eb F t).val := by rw [hli, h1]; omega
          refine ⟨hcol, ?_⟩
          rw [hs, hcol, hside2, hf.2, hsg]
          have hc := hf.1
          unfold IsCut at hc
          rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [if_neg h2, if_pos h1]; decide
          · rw [if_pos h1, if_neg h2]; decide
        · right; right
          show 2 * (ea F t).val < x.2.1.val ∧ x.2.1.val < 2 * (eb F t).val
          constructor <;> omega
    · right; right
      show 2 * (ea F t).val < x.2.1.val ∧ x.2.1.val < 2 * (eb F t).val
      constructor <;> omega
  have hS_keep : ∀ x ∈ S, x ∈ keep F := fun x hx => hkeep x (mem_filter.1 hx).2
  refine ⟨S.subtype (fun x => x ∈ keep F), ⟨?_, ?_⟩⟩
  · -- independence
    intro x hx y hy hne hadj
    rw [mem_coe, mem_subtype] at hx hy
    have cx := (mem_filter.1 hx).2
    have cy := (mem_filter.1 hy).2
    change (bonnetG _ _).Adj x.1 y.1 at hadj
    obtain ⟨t, sd, hr, hl, hs⟩ := cx
    obtain ⟨t', sd', hr', hl', hs'⟩ := cy
    rcases hadj with ⟨hc, hsd⟩ | ⟨hr2, hc⟩
    · apply hsd
      rw [hs, hs', hc]
    · have hrv : x.1.1.val = y.1.1.val := by rw [hr2]
      obtain ⟨rfl, rfl⟩ := hrowuniq t t' sd sd' (by omega)
      rcases hcolmem t sd _ hl with ⟨hf, i, _, hi⟩ | ⟨hf, i, _, hi⟩ <;>
        rcases hcolmem t sd _ hl' with ⟨hf', j, _, hj⟩ | ⟨hf', j, _, hj⟩
      · omega
      · exact hf' hf
      · exact hf hf'
      · omega
  · -- cardinality
    rw [card_subtype, filter_true_of_mem hS_keep, card_rows S]
    have hrowcard : ∀ t sd, (S.filter (fun x => x.1.val = 2 * t.val + sd.val)).card =
        (cols t sd).card := by
      intro t sd
      apply card_bij (fun x _ => x.2.1.val)
      · intro x hx
        rw [mem_filter, mem_filter] at hx
        obtain ⟨t', sd', hr', hl', _⟩ := hx.1.2
        obtain ⟨rfl, rfl⟩ := hrowuniq t t' sd sd' (by omega)
        exact hl'
      · intro x hx y hy hxy
        rw [mem_filter, mem_filter] at hx hy
        obtain ⟨_, _, _, _, hsx⟩ := hx.1.2
        obtain ⟨_, _, _, _, hsy⟩ := hy.1.2
        have hc : x.2.1 = y.2.1 := Fin.ext hxy
        exact Prod.ext (Fin.ext (by omega)) (Prod.ext hc (by rw [hsx, hsy, hc]))
      · intro l hl
        have hlt : (ea F t).val < (eb F t).val := ea_lt F t
        have hbn := (eb F t).isLt
        have hlb : l < 2 * n - 1 := by
          rcases hcolmem t sd l hl with ⟨_, i, hi, rfl⟩ | ⟨_, i, hi, rfl⟩ <;> omega
        have htb := t.isLt
        have hsdb := sd.isLt
        refine ⟨(⟨2 * t.val + sd.val, by omega⟩, ⟨l, hlb⟩, sideOf l), ?_, rfl⟩
        rw [mem_filter, mem_filter]
        exact ⟨⟨mem_univ _, t, sd, rfl, hl, rfl⟩, rfl⟩
    have hcolcard : ∀ t sd, (cols t sd).card =
        (eb F t).val - (ea F t).val + (if full t sd then 1 else 0) := by
      intro t sd
      simp only [cols]
      split_ifs
      · rw [card_image_of_injective _ (fun i j h => by simpa using h), card_range]
      · rw [card_image_of_injective _ (fun i j h => by simpa using h), card_range, add_zero]
    have hsd : ∀ t : Fin (edgeList F).length, ∑ sd : Fin 2,
        (S.filter (fun x => x.1.val = 2 * t.val + sd.val)).card =
        2 * ((eb F t).val - (ea F t).val) + (if IsCut F A t then 1 else 0) := by
      intro t
      rw [Fin.sum_univ_two, hrowcard, hrowcard, hcolcard, hcolcard]
      simp only [full, hsg]
      by_cases hc : IsCut F A t
      · by_cases ha : ea F t ∈ A
        · simp [hc, ha] <;> omega
        · simp [hc, ha] <;> omega
      · simp [hc] <;> omega
    rw [sum_congr rfl (fun t _ => hsd t), sum_add_distrib, ← mul_sum, addTerm_eq,
      hmax, ← cut_card F A, card_filter]
    ring

theorem lemma_3_2' : (GF F).indepNum = maxCut F + 2 * addTerm F := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (GF F).exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    exact upper F s hs.isIndepSet
  · obtain ⟨s, hs⟩ := lower F
    rw [← hs.card_eq]
    exact hs.isIndepSet.card_le_indepNum

end

end MISInducedMinor

open MISInducedMinor in
theorem solution (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (s : Finset ↥(keep F)) (hs : (GF F).IsIndepSet (s : Set ↥(keep F))) :
    s.card ≤ maxCut F + 2 * addTerm F :=
  upper F s hs

#print axioms solution
