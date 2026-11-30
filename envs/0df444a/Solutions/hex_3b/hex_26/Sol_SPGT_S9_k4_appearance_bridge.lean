-- Prove2me | solution 1 for SPGT.S9.k4_appearance_bridge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:03:13.002902+00:00
-- url     : https://prove2.me/submissions/2c84d212-0a4d-4812-a5bb-ecbb6b26c5a9

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_9a.hex_e9.Def_StrongPerfectGraph_DoubleSplit_IsStriation

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph StrongPerfectGraph.DoubleSplit
theorem S9b_interior_iff {W : Type*} (p : List W) (hnd : p.Nodup) (hl : 2 ≤ p.length) (a b : W)
    (ha : p.head? = some a) (hb : p.getLast? = some b) (z : W) :
    z ∈ p.tail.dropLast ↔ z ∈ p ∧ z ≠ a ∧ z ≠ b := by
  rcases p with _ | ⟨x, t⟩
  · simp at hl
  · simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    have ht : t ≠ [] := by rintro rfl; simp at hl
    obtain ⟨t', y, rfl⟩ : ∃ t' y, t = t' ++ [y] := by
      rcases List.eq_nil_or_concat t with h | ⟨t', y, h⟩
      · exact absurd h ht
      · exact ⟨t', y, by simpa using h⟩
    have hy : y = b := by
      rw [← List.cons_append, List.getLast?_append] at hb; simpa using hb
    subst hy
    simp only [List.tail_cons, List.dropLast_concat]
    have hnd' := hnd
    rw [List.nodup_cons, List.nodup_append] at hnd'
    simp only [List.mem_append, List.mem_singleton, not_or] at hnd'
    obtain ⟨⟨hxt, hxy⟩, -, -, hdis⟩ := hnd'
    simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false]
    constructor
    · intro hz
      refine ⟨Or.inr (Or.inl hz), fun h => hxt (h ▸ hz), fun h => ?_⟩
      exact hdis z hz y (by simp) h
    · rintro ⟨h1 | h1 | h1, h2, h3⟩
      · exact absurd h1 h2
      · exact h1
      · exact absurd h1 h3

theorem S9b_tel_cons_cons {W : Type*} (x y : W) (r : List W) :
    trackEdgeList (x :: y :: r) = s(x, y) :: trackEdgeList (y :: r) := by
  simp [trackEdgeList]

theorem S9b_mem_tel {W : Type*} :
    ∀ (p : List W) (t : ℕ) (a b : W), p[t]? = some a → p[t + 1]? = some b →
      s(a, b) ∈ trackEdgeList p
  | [], t, a, b, h, _ => by simp at h
  | [x], t, a, b, _, h => by simp at h
  | x :: y :: r, 0, a, b, h1, h2 => by
      simp at h1 h2; subst h1; subst h2; rw [S9b_tel_cons_cons]; simp
  | x :: y :: r, t + 1, a, b, h1, h2 => by
      rw [S9b_tel_cons_cons]
      exact List.mem_cons_of_mem _ (S9b_mem_tel (y :: r) t a b (by simpa using h1) (by simpa using h2))

theorem S9b_of_mem_tel {W : Type*} :
    ∀ (p : List W) (e : Sym2 W), e ∈ trackEdgeList p →
      ∃ t a b, p[t]? = some a ∧ p[t + 1]? = some b ∧ e = s(a, b)
  | [], e, h => by simp [trackEdgeList] at h
  | [x], e, h => by simp [trackEdgeList] at h
  | x :: y :: r, e, h => by
      rw [S9b_tel_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · exact ⟨0, x, y, by simp, by simp, h⟩
      · obtain ⟨t, a, b, h1, h2, h3⟩ := S9b_of_mem_tel (y :: r) e h
        exact ⟨t + 1, a, b, by simpa using h1, by simpa using h2, h3⟩

theorem S9b_chain_adj {V : Type*} (H : SimpleGraph V) (p : List V) (hc : p.IsChain H.Adj)
    (t : ℕ) (a b : V) (h1 : p[t]? = some a) (h2 : p[t + 1]? = some b) : H.Adj a b := by
  have ht : t + 1 < p.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at h2; simp at h2
  have := List.isChain_iff_getElem.mp hc t ht
  rw [List.getElem?_eq_getElem (by omega)] at h1
  rw [List.getElem?_eq_getElem ht] at h2
  simp only [Option.some.injEq] at h1 h2
  rwa [← h1, ← h2]

theorem S9b_rev_idx {W : Type*} (p : List W) (t : ℕ) (a b : W) (h1 : p.reverse[t]? = some a)
    (h2 : p.reverse[t + 1]? = some b) :
    ∃ t', p[t']? = some b ∧ p[t' + 1]? = some a := by
  have ht : t + 1 < p.length := by
    by_contra h; rw [List.getElem?_eq_none (by simp; omega)] at h2; simp at h2
  rw [List.getElem?_reverse (by omega)] at h1
  rw [List.getElem?_reverse ht] at h2
  refine ⟨p.length - 1 - (t + 1), h2, ?_⟩
  have : p.length - 1 - (t + 1) + 1 = p.length - 1 - t := by omega
  rw [this]; exact h1

theorem S9b_len2 {W : Type*} (p : List W) (a b : W) (ha : p.head? = some a)
    (hb : p.getLast? = some b) (hab : a ≠ b) : 2 ≤ p.length := by
  rcases p with _ | ⟨x, _ | ⟨y, r⟩⟩
  · simp at ha
  · simp at ha hb; exact absurd (ha.symm.trans hb) hab
  · simp

theorem S9b_partB {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h : SPGT.AppearsK4 G) : Appears (⊤ : SimpleGraph (Fin 4)) G := by
  obtain ⟨n, H, br, R, ⟨hinj, hpath, hcov, hbr, hint, hadj⟩, hbip, hemb⟩ := h
  -- basic facts about R i j for i < j
  have hchain : ∀ i j, i < j → (R i j).IsChain H.Adj := by
    intro i j hij
    rw [List.isChain_iff_getElem]
    intro t ht
    rw [hadj]
    exact ⟨i, j, hij, t, ht, Or.inl ⟨by simp [List.getElem?_eq_getElem (show t < (R i j).length by omega)],
      by simp [List.getElem?_eq_getElem ht]⟩⟩
  have hintr : ∀ i j, i < j → ∀ z, z ∈ (R i j).tail.dropLast ↔ z ∈ R i j ∧ z ≠ br i ∧ z ≠ br j :=
    fun i j hij z => S9b_interior_iff _ (hpath i j hij).2.1 (hpath i j hij).1 _ _
      (hpath i j hij).2.2.1 (hpath i j hij).2.2.2 z
  have hnotbr : ∀ i j, i < j → ∀ z, z ∈ R i j → z ≠ br i → z ≠ br j → z ∉ Set.range br := by
    rintro i j hij z hz hi hj ⟨k, rfl⟩
    rcases hbr i j hij k hz with rfl | rfl
    · exact hi rfl
    · exact hj rfl
  let P : Fin 4 → Fin 4 → List (Fin n) := fun u v => if u < v then R u v else (R v u).reverse
  have hPlt : ∀ u v, u < v → P u v = R u v := fun u v h => if_pos h
  have hPgt : ∀ u v, v < u → P u v = (R v u).reverse := fun u v h => if_neg (not_lt.mpr h.le)
  -- membership normal form
  have hPmem : ∀ u v, u ≠ v → ∃ i j, i < j ∧ s(u, v) = s(i, j) ∧ (∀ z, z ∈ P u v ↔ z ∈ R i j) ∧
      (∀ z, z ∈ (P u v).tail.dropLast ↔ z ∈ R i j ∧ z ≠ br i ∧ z ≠ br j) := by
    intro u v huv
    rcases lt_or_gt_of_ne huv with h | h
    · refine ⟨u, v, h, rfl, fun z => by rw [hPlt u v h], fun z => by rw [hPlt u v h]; exact hintr u v h z⟩
    · refine ⟨v, u, h, Sym2.eq_swap, fun z => by rw [hPgt u v h, List.mem_reverse], fun z => ?_⟩
      rw [hPgt u v h, S9b_interior_iff _ (List.nodup_reverse.mpr (hpath v u h).2.1)
        (by simpa using (hpath v u h).1) (br u) (br v)
        (by rw [List.head?_reverse]; exact (hpath v u h).2.2.2)
        (by rw [List.getLast?_reverse]; exact (hpath v u h).2.2.1), List.mem_reverse]
      tauto
  refine ⟨n, H, ⟨br, P, hinj, ?_, ?_, ?_, ?_⟩, hbip, hemb⟩
  · intro u v huv
    have huv' : u ≠ v := huv
    obtain ⟨i, j, hij, -, -, hI⟩ := hPmem u v huv'
    have hI' : ∀ z ∈ (P u v).tail.dropLast, z ∉ Set.range br := by
      intro z hz
      obtain ⟨h1, h2, h3⟩ := (hI z).mp hz
      exact hnotbr i j hij z h1 h2 h3
    rcases lt_or_gt_of_ne huv' with h | h
    · rw [hPlt u v h, hPgt v u h] at *
      exact ⟨⟨fun e => by have := (hpath u v h).1; rw [e] at this; simp at this,
        (hpath u v h).2.1, hchain u v h⟩, (hpath u v h).2.2.1, (hpath u v h).2.2.2, rfl, hI'⟩
    · rw [hPgt u v h, hPlt v u h] at *
      refine ⟨⟨fun e => ?_, List.nodup_reverse.mpr (hpath v u h).2.1, ?_⟩, ?_, ?_, by simp, hI'⟩
      · have := (hpath v u h).1; rw [List.reverse_eq_nil_iff] at e; rw [e] at this; simp at this
      · rw [List.isChain_reverse]; exact (hchain v u h).imp (fun a b hab => hab.symm)
      · rw [List.head?_reverse]; exact (hpath v u h).2.2.2
      · rw [List.getLast?_reverse]; exact (hpath v u h).2.2.1
  · intro u v w x huv hwx hne z hz hzw
    obtain ⟨i, j, hij, hs1, hm1, hI1⟩ := hPmem u v huv
    obtain ⟨k, l, hkl, hs2, hm2, -⟩ := hPmem w x hwx
    obtain ⟨hz1, hzi, hzj⟩ := (hI1 z).mp hz
    have hne' : (i, j) ≠ (k, l) := by
      intro e; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      exact hne (hs1.trans hs2.symm)
    obtain ⟨m, rfl⟩ := hint i j k l hij hkl hne' z hz1 ((hm2 z).mp hzw)
    exact hnotbr i j hij _ hz1 hzi hzj ⟨m, rfl⟩
  · intro z
    obtain ⟨i, j, hij, hz⟩ := hcov z
    right
    exact ⟨i, j, ne_of_lt hij, by rw [hPlt i j hij]; exact hz⟩
  · intro a b hab
    obtain ⟨i, j, hij, t, ht, hor⟩ := (hadj a b).mp hab
    refine ⟨i, j, ne_of_lt hij, ?_⟩
    show _ ∈ trackEdgeList _
    rw [hPlt i j hij]
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact S9b_mem_tel _ t a b h1 h2
    · rw [Sym2.eq_swap]; exact S9b_mem_tel _ t b a h1 h2

theorem S9b_partA {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h : HasNondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) G) : SPGT.AppearsK4Nondegenerate G := by
  obtain ⟨n, H, ⟨φ, P, hinj, htr, hdisj, hcov, hedge⟩, hbip, hnd, hemb⟩ := h
  have hadjT : ∀ i j : Fin 4, i ≠ j → (⊤ : SimpleGraph (Fin 4)).Adj i j := fun i j h => h
  have hlen : ∀ i j, i ≠ j → 2 ≤ (P i j).length := fun i j h =>
    S9b_len2 _ _ _ (htr i j (hadjT i j h)).2.1 (htr i j (hadjT i j h)).2.2.1
      (fun e => h (hinj e))
  have hintr : ∀ i j, i ≠ j → ∀ z, z ∈ (P i j).tail.dropLast ↔ z ∈ P i j ∧ z ≠ φ i ∧ z ≠ φ j :=
    fun i j h z => S9b_interior_iff _ (htr i j (hadjT i j h)).1.2.1 (hlen i j h) _ _
      (htr i j (hadjT i j h)).2.1 (htr i j (hadjT i j h)).2.2.1 z
  have hnr : ∀ i j, i ≠ j → ∀ z, z ∈ P i j → z ≠ φ i → z ≠ φ j → ∀ m, z ≠ φ m := by
    intro i j h z hz h1 h2 m e
    exact (htr i j (hadjT i j h)).2.2.2.2 z ((hintr i j h z).mpr ⟨hz, h1, h2⟩) ⟨m, e.symm⟩
  have hsym : ∀ i j k l : Fin 4, i < j → k < l → (i, j) ≠ (k, l) → s(i, j) ≠ s(k, l) := by
    intro i j k l hij hkl hne e
    rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne rfl
    · exact absurd (hij.trans hkl) (lt_irrefl _)
  have hmemh : ∀ i j, i ≠ j → φ i ∈ P i j := fun i j h =>
    List.mem_of_mem_head? (htr i j (hadjT i j h)).2.1
  have hmeml : ∀ i j, i ≠ j → φ j ∈ P i j := fun i j h =>
    List.mem_of_getLast? (htr i j (hadjT i j h)).2.2.1
  have hbv : ∀ k, IsBranchVertex H (φ k) := by
    intro k
    let nb : Fin 4 → Fin n := fun j => (P k j).getD 1 (φ k)
    have hnb1 : ∀ j, j ≠ k → (P k j)[1]? = some (nb j) := by
      intro j hj
      have := hlen k j (Ne.symm hj)
      simp only [nb, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 1 < (P k j).length by omega),
        Option.getD_some]
    have hnb0 : ∀ j, j ≠ k → (P k j)[0]? = some (φ k) := by
      intro j hj
      have := (htr k j (hadjT k j (Ne.symm hj))).2.1
      rwa [List.head?_eq_getElem?] at this
    have hadjnb : ∀ j, j ≠ k → H.Adj (φ k) (nb j) := fun j hj =>
      S9b_chain_adj H _ (htr k j (hadjT k j (Ne.symm hj))).1.2.2 0 _ _ (hnb0 j hj) (hnb1 j hj)
    have hmem : ∀ j, j ≠ k → nb j ∈ P k j := fun j hj => List.mem_of_getElem? (hnb1 j hj)
    have hne0 : ∀ j, j ≠ k → nb j ≠ φ k := fun j hj => (H.ne_of_adj (hadjnb j hj)).symm
    have hinjnb : ∀ j j', j ≠ k → j' ≠ k → nb j = nb j' → j = j' := by
      intro j j' hj hj' e
      by_contra hjj
      by_cases hz : nb j = φ j
      · refine hnr k j' (Ne.symm hj') (nb j') (hmem j' hj') (hne0 j' hj') ?_ j (by rw [← e, hz])
        rw [← e, hz]; intro h; exact hjj (hinj h)
      · have hI := (hintr k j (Ne.symm hj) (nb j)).mpr ⟨hmem j hj, hne0 j hj, hz⟩
        refine hdisj k j k j' (hadjT k j (Ne.symm hj)) (hadjT k j' (Ne.symm hj')) ?_ (nb j) hI
          (e ▸ hmem j' hj')
        intro hs
        rcases Sym2.eq_iff.mp hs with ⟨-, h⟩ | ⟨h1, h2⟩
        · exact hjj h
        · exact hj h2
    refine ⟨(Finset.univ.erase k).image nb, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn]
      · simp
      · intro j hj j' hj' e
        simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
          Set.mem_singleton_iff, true_and] at hj hj'
        exact hinjnb j j' hj hj' e
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact hadjnb j (Finset.ne_of_mem_erase hj)
  refine ⟨n, H, φ, P, ⟨hinj, ?_, ?_, ?_, ?_, ?_⟩, hbip, ?_, hemb⟩
  · intro i j hij
    have h := htr i j (hadjT i j (ne_of_lt hij))
    exact ⟨hlen i j (ne_of_lt hij), h.1.2.1, h.2.1, h.2.2.1⟩
  · intro w
    rcases hcov w with ⟨k, rfl⟩ | ⟨u, v, huv, hw⟩
    · obtain ⟨j, hjk⟩ : ∃ j : Fin 4, j ≠ k := ⟨k + 1, by revert k; decide⟩
      rcases lt_or_gt_of_ne hjk with h | h
      · exact ⟨j, k, h, hmeml j k (ne_of_lt h)⟩
      · exact ⟨k, j, h, hmemh k j (ne_of_lt h)⟩
    · have huv' : u ≠ v := huv
      rcases lt_or_gt_of_ne huv' with h | h
      · exact ⟨u, v, h, hw⟩
      · refine ⟨v, u, h, ?_⟩
        rw [(htr u v huv).2.2.2.1, List.mem_reverse]; exact hw
  · intro i j hij k hk
    by_contra hc
    push Not at hc
    exact hnr i j (ne_of_lt hij) (φ k) hk (fun e => hc.1 (hinj e)) (fun e => hc.2 (hinj e)) k rfl
  · intro i j k l hij hkl hne w hw1 hw2
    by_contra hc
    push Not at hc
    have hI := (hintr i j (ne_of_lt hij) w).mpr ⟨hw1, hc i, hc j⟩
    exact (htr i j (hadjT i j (ne_of_lt hij))).2.2.2.2 |> fun _ =>
      hdisj i j k l (hadjT i j (ne_of_lt hij)) (hadjT k l (ne_of_lt hkl))
        (hsym i j k l hij hkl hne) w hI hw2
  · intro a b
    constructor
    · intro hab
      obtain ⟨u, v, huv, hm⟩ := hedge a b hab
      obtain ⟨t, x, y, h1, h2, he⟩ := S9b_of_mem_tel _ _ hm
      have huv' : u ≠ v := huv
      have key : ∀ i j, i < j → ∀ t x y, (P i j)[t]? = some x → (P i j)[t + 1]? = some y →
          s(a, b) = s(x, y) → ∃ i j, i < j ∧ ∃ t, t + 1 < (P i j).length ∧
            (((P i j)[t]? = some a ∧ (P i j)[t + 1]? = some b) ∨
             ((P i j)[t]? = some b ∧ (P i j)[t + 1]? = some a)) := by
        intro i j hij t x y h1 h2 he
        have ht : t + 1 < (P i j).length := by
          by_contra hh; rw [List.getElem?_eq_none (by omega)] at h2; simp at h2
        refine ⟨i, j, hij, t, ht, ?_⟩
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
      rcases lt_or_gt_of_ne huv' with h | h
      · exact key u v h t x y h1 h2 he
      · rw [(htr v u (hadjT v u (ne_of_lt h))).2.2.2.1] at h1 h2
        obtain ⟨t', h1', h2'⟩ := S9b_rev_idx _ t x y h1 h2
        exact key v u h t' y x h1' h2' (he.trans Sym2.eq_swap)
    · rintro ⟨i, j, hij, t, -, hor⟩
      have hc := (htr i j (hadjT i j (ne_of_lt hij))).1.2.2
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact S9b_chain_adj H _ hc t a b h1 h2
      · exact (S9b_chain_adj H _ hc t b a h1 h2).symm
  · -- nondegeneracy
    rintro ⟨σ, hσ⟩
    apply hnd
    left
    refine ⟨⟨SimpleGraph.Iso.refl⟩, φ (σ 0), φ (σ 1), φ (σ 2), φ (σ 3), ?_, ?_, ?_, ?_, ?_, hσ 0, hσ 1, hσ 2, ?_⟩
    · have hi : Function.Injective (φ ∘ σ) := hinj.comp σ.injective
      have : [φ (σ 0), φ (σ 1), φ (σ 2), φ (σ 3)] = [0, 1, 2, 3].map (φ ∘ σ) := rfl
      rw [this]; exact List.Nodup.map hi (by decide)
    · exact hbv _
    · exact hbv _
    · exact hbv _
    · exact hbv _
    · exact hσ 3

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (HasNondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) G → SPGT.AppearsK4Nondegenerate G) ∧
      (SPGT.AppearsK4 G → Appears (⊤ : SimpleGraph (Fin 4)) G) :=
  ⟨S9b_partA G, S9b_partB G⟩
