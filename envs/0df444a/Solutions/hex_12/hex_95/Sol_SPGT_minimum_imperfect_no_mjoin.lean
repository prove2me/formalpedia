-- Prove2me | solution 1 for SPGT.minimum_imperfect_no_mjoin
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:20:25.841383+00:00
-- url     : https://prove2.me/submissions/72ea5384-1df6-4d30-a891-e617d94c604e

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_34.hex_b0.Def_StrongPerfectGraph_Main_IsPerfect
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_87.hex_da.Def_StrongPerfectGraph_Main_IsMinimumImperfect
import Theorems.hex_de.hex_e7.Thm_StrongPerfectGraph_Main_complement_perfect
open StrongPerfectGraph.Main
namespace SPGT.MJ4
theorem hole_map {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V)
    (hf : Function.Injective f) (cy : List W) (hc : IsHole H cy)
    (hadj : ∀ x ∈ cy, ∀ y ∈ cy, G.Adj (f x) (f y) ↔ H.Adj x y) :
    IsHole G (cy.map f) := by
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨by simpa using h1, h2.map hf, ?_⟩
  intro i j
  have hi : i.val < cy.length := by simpa using i.2
  have hj : j.val < cy.length := by simpa using j.2
  have := h3 ⟨i.val, hi⟩ ⟨j.val, hj⟩
  simp only [List.get_eq_getElem, List.getElem_map, List.length_map] at this ⊢
  rw [hadj _ (List.getElem_mem _) _ (List.getElem_mem _)]
  exact this
theorem mod_cases (a L : ℕ) (h : a < 2 * L) : (a < L ∧ a % L = a) ∨ (L ≤ a ∧ a % L = a - L) := by
  rcases Nat.lt_or_ge a L with h1 | h1
  · left; exact ⟨h1, Nat.mod_eq_of_lt h1⟩
  · right; refine ⟨h1, ?_⟩
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
theorem hole_other_nbr {W : Type*} (H : SimpleGraph W) (cy : List W) (hc : IsHole H cy)
    (u v : W) (hu : u ∈ cy) (hv : v ∈ cy) (huv : H.Adj u v) :
    ∃ z ∈ cy, z ≠ v ∧ H.Adj u z ∧ ¬ H.Adj v z := by
  obtain ⟨h1, h2, h3⟩ := hc
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hu
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hv
  have hi := i.2
  have hj := j.2
  have hij := (h3 i j).mp huv
  have hne : ∀ a b : Fin cy.length, a.val ≠ b.val → cy.get a ≠ cy.get b := by
    intro a b hab heq
    exact hab (congrArg Fin.val ((h2.get_inj_iff).mp heq))
  rcases hij with hij | hij
  · 
    refine ⟨cy.get ⟨(i.val + cy.length - 1) % cy.length, Nat.mod_lt _ (by omega)⟩, List.get_mem _ _, ?_, ?_, ?_⟩
    · apply hne
      simp only
      rcases mod_cases (i.val + 1) cy.length (by omega) with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
      rcases mod_cases (i.val + cy.length - 1) cy.length (by omega) with ⟨_, e2⟩ | ⟨_, e2⟩ <;> omega
    · rw [h3]; right; simp only
      rcases mod_cases (i.val + cy.length - 1) cy.length (by omega) with ⟨_, e2⟩ | ⟨_, e2⟩ <;> rw [e2] <;>
      rcases mod_cases (i.val + cy.length - 1 + 1) cy.length (by omega) with ⟨_, e3⟩ | ⟨_, e3⟩ <;>
      rcases mod_cases (i.val + cy.length - 1 - cy.length + 1) cy.length (by omega) with ⟨_, e4⟩ | ⟨_, e4⟩ <;> omega
    · rw [h3]; simp only
      rcases mod_cases (i.val + 1) cy.length (by omega) with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
      rcases mod_cases (i.val + cy.length - 1) cy.length (by omega) with ⟨_, e2⟩ | ⟨_, e2⟩ <;>
      rcases mod_cases (j.val + 1) cy.length (by omega) with ⟨_, e3⟩ | ⟨_, e3⟩ <;>
      rcases mod_cases ((i.val + cy.length - 1) % cy.length + 1) cy.length (by omega) with ⟨_, e4⟩ | ⟨_, e4⟩ <;> omega
  · 
    refine ⟨cy.get ⟨(i.val + 1) % cy.length, Nat.mod_lt _ (by omega)⟩, List.get_mem _ _, ?_, ?_, ?_⟩
    · apply hne
      simp only
      rcases mod_cases (i.val + 1) cy.length (by omega) with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
      rcases mod_cases (j.val + 1) cy.length (by omega) with ⟨_, e2⟩ | ⟨_, e2⟩ <;> omega
    · rw [h3]; left; rfl
    · rw [h3]; simp only
      rcases mod_cases (i.val + 1) cy.length (by omega) with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
      rcases mod_cases (j.val + 1) cy.length (by omega) with ⟨_, e2⟩ | ⟨_, e2⟩ <;>
      rcases mod_cases ((i.val + 1) % cy.length + 1) cy.length (by omega) with ⟨_, e4⟩ | ⟨_, e4⟩ <;> omega
theorem hole_len_four {W : Type*} (H : SimpleGraph W) (cy : List W) (hc : IsHole H cy)
    (u v : W) (hu : u ∈ cy) (hv : v ∈ cy) (huv : u ≠ v)
    (hn : ∀ w ∈ cy, H.Adj u w → H.Adj v w) : cy.length = 4 := by
  obtain ⟨h1, h2, h3⟩ := hc
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hu
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hv
  have hi := i.2
  have hj := j.2
  have hij : i.val ≠ j.val := fun h => huv (by rw [Fin.ext h])
  have a1 := hn (cy.get ⟨(i.val + 1) % cy.length, Nat.mod_lt _ (by omega)⟩) (List.get_mem _ _)
    ((h3 _ _).mpr (Or.inl rfl))
  have a2 := hn (cy.get ⟨(i.val + cy.length - 1) % cy.length, Nat.mod_lt _ (by omega)⟩) (List.get_mem _ _)
    ((h3 _ _).mpr (Or.inr (by
      simp only
      rcases mod_cases (i.val + cy.length - 1) cy.length (by omega) with ⟨_, e2⟩ | ⟨_, e2⟩ <;> rw [e2] <;>
      rcases mod_cases (i.val + cy.length - 1 + 1) cy.length (by omega) with ⟨_, e3⟩ | ⟨_, e3⟩ <;>
      rcases mod_cases (i.val + cy.length - 1 - cy.length + 1) cy.length (by omega) with ⟨_, e4⟩ | ⟨_, e4⟩ <;> omega)))
  rw [h3] at a1 a2
  simp only at a1 a2
  rcases mod_cases (i.val + 1) cy.length (by omega) with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
  rcases mod_cases (i.val + cy.length - 1) cy.length (by omega) with ⟨_, e2⟩ | ⟨_, e2⟩ <;>
  rcases mod_cases (j.val + 1) cy.length (by omega) with ⟨_, e3⟩ | ⟨_, e3⟩ <;>
  rcases mod_cases ((i.val + 1) % cy.length + 1) cy.length (by omega) with ⟨_, e4⟩ | ⟨_, e4⟩ <;>
  rcases mod_cases ((i.val + cy.length - 1) % cy.length + 1) cy.length (by omega) with ⟨_, e5⟩ | ⟨_, e5⟩ <;> omega
end SPGT.MJ4
namespace SPGT.MJ4
def HP {W : Type*} [DecidableEq W] (H : SimpleGraph W) : Prop :=
  ∀ (s : Finset W) (k : ℕ), (∀ K : Finset W, H.IsClique (K : Set W) → (K ∩ s).card ≤ k) →
    ∃ f : W → ℕ, (∀ x ∈ s, f x < k) ∧ ∀ x ∈ s, ∀ y ∈ s, H.Adj x y → f x ≠ f y
theorem lemmaW0 {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) (hP : HP H)
    (u : W → ℕ) (k : ℕ) (hu1 : ∀ v, u v ≤ 1)
    (hK : ∀ K : Finset W, H.IsClique (K : Set W) → ∑ v ∈ K, u v ≤ k) :
    ∃ F : W → Finset ℕ, (∀ v, (F v).card = u v) ∧ (∀ v, F v ⊆ Finset.range k) ∧
      ∀ x y, H.Adj x y → Disjoint (F x) (F y) := by
  set s := Finset.univ.filter (fun v => u v = 1) with hs
  obtain ⟨f, hf1, hf2⟩ := hP s k (by
    intro K hKc
    have := hK K hKc
    have e : ∑ v ∈ K, u v = (K ∩ s).card := by
      rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
      apply Finset.sum_congr rfl
      intro v _
      have := hu1 v
      by_cases h : u v = 1
      · simp [hs, h]
      · have h0 : u v = 0 := by omega
        simp [hs, h, h0]
    omega)
  refine ⟨fun v => if u v = 1 then {f v} else ∅, ?_, ?_, ?_⟩
  · intro v
    have := hu1 v
    by_cases h : u v = 1 <;> simp [h] ; omega
  · intro v
    by_cases h : u v = 1
    · simp only [h, if_true, Finset.singleton_subset_iff, Finset.mem_range]
      exact hf1 v (by simp [hs, h])
    · simp [h]
  · intro x y hxy
    by_cases hx : u x = 1
    · by_cases hy : u y = 1
      · simp only [hx, hy, if_true, Finset.disjoint_singleton]
        exact hf2 x (by simp [hs, hx]) y (by simp [hs, hy]) hxy
      · simp [hy]
    · simp [hx]
end SPGT.MJ4
namespace SPGT.MJ4
theorem sum_dec {W : Type*} [Fintype W] [DecidableEq W] (K : Finset W) (u : W → ℕ) (x : W)
    (hx : x ∈ K) (hux : 1 ≤ u x) :
    ∑ v ∈ K, (if v = x then u v - 1 else u v) + 1 = ∑ v ∈ K, u v := by
  rw [← Finset.add_sum_erase K _ hx, ← Finset.add_sum_erase K _ hx]
  have : ∑ v ∈ K.erase x, (if v = x then u v - 1 else u v) = ∑ v ∈ K.erase x, u v := by
    apply Finset.sum_congr rfl
    intro v hv
    simp [Finset.ne_of_mem_erase hv]
  rw [this]; simp; omega
theorem lemmaW {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) (hP : HP H) :
    ∀ (N : ℕ) (u : W → ℕ) (k : ℕ), ∑ v, u v ≤ N →
    (∀ K : Finset W, H.IsClique (K : Set W) → ∑ v ∈ K, u v ≤ k) →
    ∃ F : W → Finset ℕ, (∀ v, (F v).card = u v) ∧ (∀ v, F v ⊆ Finset.range k) ∧
      ∀ x y, H.Adj x y → Disjoint (F x) (F y) := by
  intro N
  induction N with
  | zero =>
    intro u k hN hK
    apply lemmaW0 H hP u k _ hK
    intro v
    have : u v ≤ ∑ v, u v := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    omega
  | succ N ih =>
    intro u k hN hK
    by_cases hx : ∃ x, 2 ≤ u x
    swap
    · apply lemmaW0 H hP u k _ hK
      intro v; push Not at hx; have := hx v; omega
    obtain ⟨x, hx2⟩ := hx
    set w : W → ℕ := fun v => if v = x then u v - 1 else u v with hw
    have hwle : ∀ v, w v ≤ u v := by intro v; simp only [hw]; split_ifs <;> omega
    have hwsum : ∑ v, w v + 1 = ∑ v, u v := sum_dec _ u x (Finset.mem_univ x) (by omega)
    obtain ⟨F1, hF1c, hF1s, hF1d⟩ := ih w k (by omega) (by
      intro K hKc
      exact (Finset.sum_le_sum (fun v _ => hwle v)).trans (hK K hKc))
    have hx1 : (F1 x).Nonempty := by
      rw [← Finset.card_pos, hF1c x]; simp [hw]; omega
    obtain ⟨col, hcol⟩ := hx1
    have hcolk : col < k := Finset.mem_range.mp (hF1s x hcol)
    set w' : W → ℕ := fun v => w v - (if v ≠ x ∧ col ∈ F1 v then 1 else 0) with hw'
    have hw'le : ∀ v, w' v ≤ w v := by intro v; simp only [hw']; omega
    obtain ⟨F2, hF2c, hF2s, hF2d⟩ := ih w' (k - 1) (by
      have := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => hw'le v)
      omega) (by
      intro K hKc
      by_cases hxK : x ∈ K
      · have h1 := sum_dec K u x hxK (by omega)
        have h2 := hK K hKc
        have h3 : ∑ v ∈ K, w' v ≤ ∑ v ∈ K, w v := Finset.sum_le_sum (fun v _ => hw'le v)
        have h4 : ∑ v ∈ K, w v = ∑ v ∈ K, (if v = x then u v - 1 else u v) := rfl
        omega
      · by_cases hS : ∃ v0 ∈ K, col ∈ F1 v0
        · obtain ⟨v0, hv0K, hv0c⟩ := hS
          have hv0x : v0 ≠ x := fun h => hxK (h ▸ hv0K)
          have hwv0 : 1 ≤ w v0 := by
            rw [← hF1c v0]; exact Finset.card_pos.mpr ⟨col, hv0c⟩
          have e1 : w' v0 + 1 = w v0 := by simp only [hw']; simp [hv0x, hv0c]; omega
          have h3 : ∑ v ∈ K, w' v + 1 ≤ ∑ v ∈ K, w v := by
            rw [← Finset.add_sum_erase K _ hv0K, ← Finset.add_sum_erase K _ hv0K]
            have := Finset.sum_le_sum (fun v (_ : v ∈ K.erase v0) => hw'le v)
            omega
          have h4 : ∑ v ∈ K, w v ≤ ∑ v ∈ K, u v := Finset.sum_le_sum (fun v _ => hwle v)
          have h2 := hK K hKc
          omega
        · push Not at hS
          have h3 : ∑ v ∈ K, w' v ≤ ∑ v ∈ K, w v := Finset.sum_le_sum (fun v _ => hw'le v)
          have h5 : ∑ v ∈ K, w v = (K.biUnion F1).card := by
            rw [Finset.card_biUnion]
            · exact Finset.sum_congr rfl (fun v _ => (hF1c v).symm)
            · intro a ha b hb hab
              exact hF1d a b (hKc ha hb hab)
          have h6 : K.biUnion F1 ⊆ (Finset.range k).erase col := by
            intro j hj
            obtain ⟨v, hvK, hjv⟩ := Finset.mem_biUnion.mp hj
            refine Finset.mem_erase.mpr ⟨?_, hF1s v hjv⟩
            rintro rfl; exact hS v hvK hjv
          have h7 := Finset.card_le_card h6
          rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hcolk), Finset.card_range] at h7
          omega)
    refine ⟨fun v => if col ∈ F1 v then insert (k - 1) (F2 v) else F2 v, ?_, ?_, ?_⟩
    · intro v
      have hnot : k - 1 ∉ F2 v := fun h => by
        have := Finset.mem_range.mp (hF2s v h); omega
      by_cases hv : col ∈ F1 v
      · simp only [hv, if_true]
        rw [Finset.card_insert_of_notMem hnot, hF2c v]
        by_cases hvx : v = x
        · subst hvx; simp [hw', hw]; omega
        · have hwv : 1 ≤ w v := by rw [← hF1c v]; exact Finset.card_pos.mpr ⟨col, hv⟩
          simp only [hw', hw] at hwv ⊢
          simp [hvx, hv] at hwv ⊢; omega
      · simp only [hv, if_false]
        have hvx : v ≠ x := fun h => hv (h ▸ hcol)
        rw [hF2c v]; simp [hw', hw, hvx, hv]
    · intro v
      by_cases hv : col ∈ F1 v
      · simp only [hv, if_true]
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Finset.mem_range.mpr (by omega)
        · have := Finset.mem_range.mp (hF2s v hj); exact Finset.mem_range.mpr (by omega)
      · simp only [hv, if_false]
        intro j hj
        have := Finset.mem_range.mp (hF2s v hj); exact Finset.mem_range.mpr (by omega)
    · intro a b hab
      have hna : k - 1 ∉ F2 a := fun h => by
        have := Finset.mem_range.mp (hF2s a h); omega
      have hnb : k - 1 ∉ F2 b := fun h => by
        have := Finset.mem_range.mp (hF2s b h); omega
      have hd := hF2d a b hab
      by_cases ha : col ∈ F1 a <;> by_cases hb : col ∈ F1 b
      · exact absurd (hF1d a b hab) (Finset.not_disjoint_iff.mpr ⟨col, ha, hb⟩)
      · simp only [ha, hb, if_true, if_false]
        exact Finset.disjoint_insert_left.mpr ⟨hnb, hd⟩
      · simp only [ha, hb, if_true, if_false]
        exact Finset.disjoint_insert_right.mpr ⟨hna, hd⟩
      · simp only [ha, hb, if_false]; exact hd
end SPGT.MJ4
namespace SPGT.MJ4
theorem berge_of_map {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V)
    (hf : Function.Injective f) (hG : IsBerge G)
    (hadj : ∀ x y, G.Adj (f x) (f y) ↔ H.Adj x y) : IsBerge H := by
  refine ⟨fun cy hc => ?_, fun cy hc => ?_⟩
  · have := hG.1 _ (hole_map H G f hf cy hc (fun x _ y _ => hadj x y))
    simpa using this
  · have := hG.2 _ (hole_map Hᶜ Gᶜ f hf cy hc (fun x _ y _ => by
      rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj, hadj, hf.ne_iff]))
    simpa using this
theorem berge_induce {V : Type*} (G : SimpleGraph V) (hB : IsBerge G) (S : Set V) :
    IsBerge (G.induce S) :=
  berge_of_map _ G Subtype.val Subtype.val_injective hB (fun x y => by simp)
theorem HP_of_small {V : Type*} [Fintype V]
    (hmin : ∀ n : ℕ, n < Fintype.card V → ∀ H : SimpleGraph (Fin n), IsBerge H → IsPerfect H)
    {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    (hcard : Fintype.card W < Fintype.card V) (hB : IsBerge H) : HP H := by
  classical
  set e := Fintype.equivFin W with he
  set H' : SimpleGraph (Fin (Fintype.card W)) := H.comap e.symm with hH'
  have hB' : IsBerge H' :=
    berge_of_map H' H e.symm e.symm.injective hB (fun x y => by simp [hH'])
  have hP' := hmin _ hcard H' hB'
  intro s k hK
  set X : Set (Fin (Fintype.card W)) := {x | e.symm x ∈ s} with hX
  have hcl : (H'.induce X).cliqueNum ≤ k := by
    obtain ⟨t, ht⟩ := (H'.induce X).exists_isNClique_cliqueNum
    let emb : X ↪ W := ⟨fun z => e.symm z.1, fun a b hab => Subtype.ext (e.symm.injective hab)⟩
    have hKc : H.IsClique ((t.map emb : Finset W) : Set W) := by
      intro a ha b hb hab
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      have hne : a' ≠ b' := fun h => hab (h ▸ rfl)
      have := ht.isClique ha' hb' hne
      simp only [SimpleGraph.induce_adj, hH', SimpleGraph.comap_adj] at this
      exact this
    have hsub : t.map emb ∩ s = t.map emb := by
      apply Finset.inter_eq_left.mpr
      intro a ha
      simp only [Finset.mem_map] at ha
      obtain ⟨a', _, rfl⟩ := ha
      exact a'.2
    have := hK _ hKc
    rw [hsub, Finset.card_map, ht.card_eq] at this
    exact this
  have hcol : (H'.induce X).Colorable k := by
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable, hP' X]
    exact_mod_cast hcl
  obtain ⟨C⟩ := hcol
  refine ⟨fun w => if h : e w ∈ X then ((C ⟨e w, h⟩ : Fin k) : ℕ) else 0, ?_, ?_⟩
  · intro x hx
    have h : e x ∈ X := by simp [hX, hx]
    simp only [h, dif_pos]
    exact (C _).2
  · intro x hx y hy hxy
    have h1 : e x ∈ X := by simp [hX, hx]
    have h2 : e y ∈ X := by simp [hX, hy]
    simp only [h1, h2, dif_pos]
    intro heq
    have hadj : (H'.induce X).Adj ⟨e x, h1⟩ ⟨e y, h2⟩ := by simpa [hH'] using hxy
    exact C.valid hadj (Fin.ext heq)
theorem chrom_le_of_HP {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) (hP : HP H) :
    H.chromaticNumber ≤ H.cliqueNum := by
  obtain ⟨f, hf1, hf2⟩ := hP Finset.univ H.cliqueNum (by
    intro K hK
    rw [Finset.inter_univ]
    exact SimpleGraph.IsClique.card_le_cliqueNum (tc := hK))
  have : H.Colorable H.cliqueNum :=
    ⟨SimpleGraph.Coloring.mk (fun v => ⟨f v, hf1 v (Finset.mem_univ v)⟩) (by
      intro a b hab heq
      exact hf2 a (Finset.mem_univ a) b (Finset.mem_univ b) hab (congrArg Fin.val heq))⟩
  exact SimpleGraph.chromaticNumber_le_iff_colorable.mpr this
theorem inj_into (s t : Finset ℕ) (h : s.card ≤ t.card) :
    ∃ f : ℕ → ℕ, Set.InjOn f s ∧ ∀ j ∈ s, f j ∈ t := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := s) (β := t) (by simpa using h)
  refine ⟨fun j => if hj : j ∈ s then (e ⟨j, hj⟩ : ℕ) else 0, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.mem_coe] at ha hb
    simp only [ha, hb, dif_pos] at hab
    have := e.injective (Subtype.ext hab)
    exact congrArg Subtype.val this
  · intro j hj; simp [hj]
theorem assign3 (S1 S2 S T1 T2 T3 : Finset ℕ) (c1 : S1.card ≤ T1.card) (c2 : S2.card ≤ T2.card)
    (c3 : (S \ (S1 ∪ S2)).card ≤ T3.card) (d12 : Disjoint T1 T2) (d13 : Disjoint T1 T3)
    (d23 : Disjoint T2 T3) :
    ∃ τ : ℕ → ℕ, Set.InjOn τ S ∧ ∀ j ∈ S, (j ∈ S1 → τ j ∈ T1) ∧ (j ∈ S2 → j ∉ S1 → τ j ∈ T2) ∧
      (j ∉ S1 → j ∉ S2 → τ j ∈ T3) := by
  obtain ⟨f1, i1, m1⟩ := inj_into S1 T1 c1
  obtain ⟨f2, i2, m2⟩ := inj_into S2 T2 c2
  obtain ⟨f3, i3, m3⟩ := inj_into _ T3 c3
  refine ⟨fun j => if j ∈ S1 then f1 j else if j ∈ S2 then f2 j else f3 j, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.mem_coe] at ha hb
    have ha3 : a ∉ S1 → a ∉ S2 → a ∈ S \ (S1 ∪ S2) := fun h1 h2 => by simp [ha, h1, h2]
    have hb3 : b ∉ S1 → b ∉ S2 → b ∈ S \ (S1 ∪ S2) := fun h1 h2 => by simp [hb, h1, h2]
    by_cases a1 : a ∈ S1 <;> by_cases b1 : b ∈ S1 <;> by_cases a2 : a ∈ S2 <;>
      by_cases b2 : b ∈ S2 <;> simp only [a1, b1, a2, b2, if_true, if_false] at hab <;>
      first
      | exact i1 a1 b1 hab
      | exact i2 a2 b2 hab
      | exact i3 (ha3 a1 a2) (hb3 b1 b2) hab
      | exact absurd hab (fun h => Finset.disjoint_left.mp d12 (m1 a a1) (h ▸ m2 b b2))
      | exact absurd hab (fun h => Finset.disjoint_left.mp d12 (m1 b b1) (h ▸ m2 a a2))
      | exact absurd hab (fun h => Finset.disjoint_left.mp d13 (m1 a a1) (h ▸ m3 b (hb3 b1 b2)))
      | exact absurd hab (fun h => Finset.disjoint_left.mp d13 (m1 b b1) (h ▸ m3 a (ha3 a1 a2)))
      | exact absurd hab (fun h => Finset.disjoint_left.mp d23 (m2 a a2) (h ▸ m3 b (hb3 b1 b2)))
      | exact absurd hab (fun h => Finset.disjoint_left.mp d23 (m2 b b2) (h ▸ m3 a (ha3 a1 a2)))
  · intro j hj
    refine ⟨fun h1 => by simp [h1, m1 j h1], fun h2 h1 => by simp [h1, h2, m2 j h2],
      fun h1 h2 => by simp only [h1, h2, if_false]; exact m3 j (by simp [hj, h1, h2])⟩
end SPGT.MJ4
namespace SPGT.MJ4
theorem exists_max_clique {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) :
    ∃ K ⊆ S, G.IsClique (K : Set V) ∧
      ∀ K' ⊆ S, G.IsClique (K' : Set V) → K'.card ≤ K.card := by
  classical
  obtain ⟨K, hK, hmax⟩ := Finset.exists_max_image
    ((S.powerset).filter (fun K : Finset V => G.IsClique (K : Set V))) (fun K : Finset V => K.card) ⟨∅, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hK
  exact ⟨K, hK.1, hK.2, fun K' h1 h2 => hmax K' (by simp [h1, h2])⟩
theorem clique_union_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (K L : Finset V) (hK : G.IsClique (K : Set V)) (hL : G.IsClique (L : Set V))
    (hKL : ∀ x ∈ K, ∀ y ∈ L, G.Adj x y) : K.card + L.card ≤ G.cliqueNum := by
  have hd : Disjoint K L :=
    Finset.disjoint_left.mpr (fun x hx hxL => G.ne_of_adj (hKL x hx x hxL) rfl)
  rw [← Finset.card_union_of_disjoint hd]
  have hc : G.IsClique ((K ∪ L : Finset V) : Set V) := by
    intro x hx y hy hxy
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hK hx hy hxy
    · exact hKL x hx y hy
    · exact (hKL y hy x hx).symm
    · exact hL hx hy hxy
  exact SimpleGraph.IsClique.card_le_cliqueNum (tc := hc)
theorem step1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hB : IsBerge G)
    (hmin : ∀ n : ℕ, n < Fintype.card V → ∀ H : SimpleGraph (Fin n), IsBerge H → IsPerfect H)
    (A B : Finset V) (hAB : Disjoint A B)
    (hAn : ∀ a ∈ A, (∃ b ∈ B, G.Adj a b) ∧ ∃ b ∈ B, ¬ G.Adj a b)
    (hBn : ∀ b ∈ B, (∃ a ∈ A, G.Adj b a) ∧ ∃ a ∈ A, ¬ G.Adj b a)
    (hO : ∀ v, v ∉ A → v ∉ B → ((∀ a ∈ A, G.Adj v a) ∨ (∀ a ∈ A, ¬ G.Adj v a)) ∧
      ((∀ b ∈ B, G.Adj v b) ∨ (∀ b ∈ B, ¬ G.Adj v b)))
    (hA0 : A.Nonempty) :
    ∃ φ : V → ℕ, ∃ fA fB : Finset ℕ,
      (∀ v, v ∉ A → v ∉ B → φ v < G.cliqueNum) ∧
      (∀ x y, x ∉ A → x ∉ B → y ∉ A → y ∉ B → G.Adj x y → φ x ≠ φ y) ∧
      fA ⊆ Finset.range G.cliqueNum ∧ fB ⊆ Finset.range G.cliqueNum ∧
      (∀ j ∈ fA, ∀ o, o ∉ A → o ∉ B → (∃ a ∈ A, G.Adj o a) → φ o ≠ j) ∧
      (∀ j ∈ fB, ∀ o, o ∉ A → o ∉ B → (∃ b ∈ B, G.Adj o b) → φ o ≠ j) ∧
      (∀ K : Finset V, G.IsClique (K : Set V) → K ⊆ A → K.card ≤ fA.card) ∧
      (∀ K : Finset V, G.IsClique (K : Set V) → K ⊆ B → K.card ≤ fB.card) ∧
      (∀ K : Finset V, G.IsClique (K : Set V) → K ⊆ A ∪ B → K.card ≤ (fA ∪ fB).card) := by
  classical
  obtain ⟨a0, ha0⟩ := hA0
  obtain ⟨⟨b, hb, hab⟩, ⟨b', hb', hab'⟩⟩ := hAn a0 ha0
  have hbA : b ∉ A := fun h => Finset.disjoint_left.mp hAB h hb
  have hb'A : b' ∉ A := fun h => Finset.disjoint_left.mp hAB h hb'
  have ha0B : a0 ∉ B := fun h => Finset.disjoint_left.mp hAB ha0 h
  have hbb' : b ≠ b' := fun h => hab' (h ▸ hab)
  have ha0b : a0 ≠ b := fun h => hbA (h ▸ ha0)
  have ha0b' : a0 ≠ b' := fun h => hb'A (h ▸ ha0)
  obtain ⟨a1, ha1, hba1⟩ := (hBn b hb).2
  have ha1a0 : a1 ≠ a0 := fun h => hba1 (h ▸ hab.symm)
  have ha1B : a1 ∉ B := fun h => Finset.disjoint_left.mp hAB ha1 h
  obtain ⟨KA, hKAs, hKAc, hKAm⟩ := exists_max_clique G A
  obtain ⟨KB, hKBs, hKBc, hKBm⟩ := exists_max_clique G B
  obtain ⟨KAB, hKABs, hKABc, hKABm⟩ := exists_max_clique G (A ∪ B)
  have hpr : KA.card ≤ KAB.card := hKABm KA (hKAs.trans Finset.subset_union_left) hKAc
  have hqr : KB.card ≤ KAB.card := hKABm KB (hKBs.trans Finset.subset_union_right) hKBc
  have hrpq : KAB.card ≤ KA.card + KB.card := by
    have h1 : KAB ⊆ KAB.filter (· ∈ A) ∪ KAB.filter (· ∈ B) := by
      intro v hv
      have := hKABs hv
      rw [Finset.mem_union] at this
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      tauto
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h3 := hKAm (KAB.filter (· ∈ A)) (fun v hv => (Finset.mem_filter.mp hv).2)
      (hKABc.subset (by rw [Finset.coe_subset]; exact Finset.filter_subset _ _))
    have h4 := hKBm (KAB.filter (· ∈ B)) (fun v hv => (Finset.mem_filter.mp hv).2)
      (hKABc.subset (by rw [Finset.coe_subset]; exact Finset.filter_subset _ _))
    omega
  set p := KA.card with hp
  set q := KB.card with hq
  set r := KAB.card with hr
  set S1 : Finset V := Finset.univ.filter (fun v => (v ∉ A ∧ v ∉ B) ∨ v = a0 ∨ v = b ∨ v = b')
    with hS1
  have mem1 : ∀ v, v ∈ S1 ↔ (v ∉ A ∧ v ∉ B) ∨ v = a0 ∨ v = b ∨ v = b' := by
    intro v; simp [hS1]
  let H1 : SimpleGraph {v // v ∈ S1} :=
    SimpleGraph.fromRel (fun x y => G.Adj x.1 y.1 ∨ (x.1 = b ∧ y.1 = b'))
  have hH1 : ∀ x y : {v // v ∈ S1}, H1.Adj x y ↔
      G.Adj x.1 y.1 ∨ (x.1 = b ∧ y.1 = b') ∨ (x.1 = b' ∧ y.1 = b) := by
    intro x y
    simp only [H1, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases h with h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
    · intro h
      refine ⟨?_, ?_⟩
      · rintro rfl
        rcases h with h | h | h
        · exact G.ne_of_adj h rfl
        · exact hbb' (h.1.symm.trans h.2)
        · exact hbb' (h.2.symm.trans h.1)
      · rcases h with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
  have hBH1 : IsBerge H1 := by
    constructor
    · intro cy hc
      by_cases hboth : (∃ x ∈ cy, x.1 = b) ∧ (∃ y ∈ cy, y.1 = b')
      · exfalso
        obtain ⟨⟨xb, hxb, hxb1⟩, ⟨xb', hxb', hxb'1⟩⟩ := hboth
        have hadj : H1.Adj xb' xb := (hH1 _ _).mpr (Or.inr (Or.inr ⟨hxb'1, hxb1⟩))
        obtain ⟨z, _, hzne, hz1, hz2⟩ := hole_other_nbr H1 cy hc xb' xb hxb' hxb hadj
        rw [hH1, hxb'1] at hz1
        rw [hH1, hxb1] at hz2
        have hzb : z.1 ≠ b := fun h => hzne (Subtype.ext (h.trans hxb1.symm))
        have hG1 : G.Adj b' z.1 := by
          rcases hz1 with h | h | h
          · exact h
          · exact absurd h.1 hbb'.symm
          · exact absurd h.2 hzb
        have hG2 : ¬ G.Adj b z.1 := fun h => hz2 (Or.inl h)
        rcases (mem1 z.1).mp z.2 with hzO | hz0 | hz0 | hz0
        · rcases (hO z.1 hzO.1 hzO.2).2 with hcB | hcB
          · exact hG2 (hcB b hb).symm
          · exact hcB b' hb' hG1.symm
        · exact hab' (hz0 ▸ hG1.symm)
        · exact hzb hz0
        · exact G.ne_of_adj hG1 hz0.symm
      · have := hB.1 _ (hole_map H1 G Subtype.val Subtype.val_injective cy hc (by
          intro x hx y hy
          rw [hH1]
          constructor
          · exact Or.inl
          · rintro (h | h | h)
            · exact h
            · exact absurd ⟨⟨x, hx, h.1⟩, ⟨y, hy, h.2⟩⟩ hboth
            · exact absurd ⟨⟨y, hy, h.2⟩, ⟨x, hx, h.1⟩⟩ hboth))
        simpa using this
    · intro cy hc
      by_cases hboth : (∃ x ∈ cy, x.1 = b) ∧ (∃ y ∈ cy, y.1 = b')
      · obtain ⟨⟨xb, hxb, hxb1⟩, ⟨xb', hxb', hxb'1⟩⟩ := hboth
        have hne : xb ≠ xb' := fun h =>
          hbb' (hxb1.symm.trans ((congrArg Subtype.val h).trans hxb'1))
        have h4 := hole_len_four H1ᶜ cy hc xb xb' hxb hxb' hne (by
          intro w _ hbw
          rw [SimpleGraph.compl_adj] at hbw ⊢
          obtain ⟨hne1, hna⟩ := hbw
          rw [hH1, hxb1] at hna
          rw [hH1, hxb'1]
          have hna1 : ¬ G.Adj b w.1 := fun h => hna (Or.inl h)
          have hna2 : w.1 ≠ b' := fun h => hna (Or.inr (Or.inl ⟨rfl, h⟩))
          rcases (mem1 w.1).mp w.2 with hwO | hw0 | hw0 | hw0
          · have hnb : ¬ G.Adj w.1 b' := by
              rcases (hO w.1 hwO.1 hwO.2).2 with hcB | hcB
              · exact absurd (hcB b hb).symm hna1
              · exact hcB b' hb'
            refine ⟨fun h => hwO.2 ((congrArg Subtype.val h).symm.trans hxb'1 ▸ hb'), ?_⟩
            rintro (h | h | h)
            · exact hnb h.symm
            · exact hbb' h.1.symm
            · exact hwO.2 (h.2 ▸ hb)
          · exact absurd (hw0 ▸ hab.symm) hna1
          · exact absurd (Subtype.ext (hxb1.trans hw0.symm)) hne1
          · exact absurd hw0 hna2)
        rw [h4]; exact ⟨2, rfl⟩
      · have := hB.2 _ (hole_map H1ᶜ Gᶜ Subtype.val Subtype.val_injective cy hc (by
          intro x hx y hy
          rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj, hH1, Subtype.val_injective.ne_iff]
          have : (x.1 = b ∧ y.1 = b') ∨ (x.1 = b' ∧ y.1 = b) → False := by
            rintro (h | h)
            · exact hboth ⟨⟨x, hx, h.1⟩, ⟨y, hy, h.2⟩⟩
            · exact hboth ⟨⟨y, hy, h.2⟩, ⟨x, hx, h.1⟩⟩
          tauto))
        simpa using this
  have hcard1 : Fintype.card {v // v ∈ S1} < Fintype.card V := by
    apply Fintype.card_subtype_lt (x := a1)
    rw [mem1]
    push Not
    exact ⟨fun h => absurd ha1 h, ha1a0, fun h => hbA (h ▸ ha1), fun h => hb'A (h ▸ ha1)⟩
  have hP1 := HP_of_small hmin H1 hcard1 hBH1
  set u1 : V → ℕ := fun v => (if v = a0 then p else 0) + (if v = b then r - p else 0) +
    (if v = b' then p + q - r else 0) + (if v ∉ A ∧ v ∉ B then 1 else 0) with hu1
  have hclq : ∀ K : Finset {v // v ∈ S1}, H1.IsClique (K : Set {v // v ∈ S1}) →
      ∑ v ∈ K, u1 v.1 ≤ G.cliqueNum := by
    intro K hK
    set K' := K.map (Function.Embedding.subtype _) with hK'
    have hsum : ∑ v ∈ K, u1 v.1 = ∑ v ∈ K', u1 v := by
      rw [hK', Finset.sum_map]; rfl
    have hK'adj : ∀ x ∈ K', ∀ y ∈ K', x ≠ y →
        G.Adj x y ∨ (x = b ∧ y = b') ∨ (x = b' ∧ y = b) := by
      intro x hx y hy hxy
      simp only [hK', Finset.mem_map, Function.Embedding.coe_subtype] at hx hy
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      exact (hH1 x' y').mp (hK hx' hy' (fun h => hxy (h ▸ rfl)))
    set OK := K'.filter (fun v => v ∉ A ∧ v ∉ B) with hOK
    have hOKc : G.IsClique (OK : Set V) := by
      intro x hx y hy hxy
      simp only [hOK, Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
      rcases hK'adj x hx.1 y hy.1 hxy with h | h | h
      · exact h
      · exact absurd (h.1 ▸ hb) hx.2.2
      · exact absurd (h.1 ▸ hb') hx.2.2
    have hOKadj : ∀ o ∈ OK, ∀ t ∈ K', (t ∈ A ∨ t ∈ B) → G.Adj o t := by
      intro o ho t ht htAB
      simp only [hOK, Finset.mem_filter] at ho
      have hot : o ≠ t := by rintro rfl; tauto
      rcases hK'adj o ho.1 t ht hot with h | h | h
      · exact h
      · exact absurd (h.1 ▸ hb) ho.2.2
      · exact absurd (h.1 ▸ hb') ho.2.2
    have hcompA : a0 ∈ K' → ∀ o ∈ OK, ∀ a ∈ A, G.Adj o a := by
      intro ha0K o ho
      have h1 := hOKadj o ho a0 ha0K (Or.inl ha0)
      have ho' := (Finset.mem_filter.mp ho).2
      rcases (hO o ho'.1 ho'.2).1 with h | h
      · exact h
      · exact absurd h1 (h a0 ha0)
    have hcompB : (b ∈ K' ∨ b' ∈ K') → ∀ o ∈ OK, ∀ x ∈ B, G.Adj o x := by
      intro hbK o ho
      have ho' := (Finset.mem_filter.mp ho).2
      have h1 : G.Adj o b ∨ G.Adj o b' := by
        rcases hbK with h | h
        · exact Or.inl (hOKadj o ho b h (Or.inr hb))
        · exact Or.inr (hOKadj o ho b' h (Or.inr hb'))
      rcases (hO o ho'.1 ho'.2).2 with h | h
      · exact h
      · rcases h1 with h1 | h1
        · exact absurd h1 (h b hb)
        · exact absurd h1 (h b' hb')
    have hsum2 : ∑ v ∈ K', u1 v = (if a0 ∈ K' then p else 0) + (if b ∈ K' then r - p else 0) +
        (if b' ∈ K' then p + q - r else 0) + OK.card := by
      rw [hOK, Finset.card_filter]
      simp only [hu1, Finset.sum_add_distrib, Finset.sum_ite_eq']
    rw [hsum, hsum2]
    have hOKle : OK.card ≤ G.cliqueNum := SimpleGraph.IsClique.card_le_cliqueNum (tc := hOKc)
    by_cases ha0K : a0 ∈ K'
    · by_cases hb'K : b' ∈ K'
      · exfalso
        rcases hK'adj a0 ha0K b' hb'K ha0b' with h | h | h
        · exact hab' h
        · exact ha0b h.1
        · exact ha0b' h.1
      · have hcA := hcompA ha0K
        by_cases hbK : b ∈ K'
        · have hcB := hcompB (Or.inl hbK)
          have := clique_union_le G OK KAB hOKc hKABc (by
            intro o ho y hy
            rcases Finset.mem_union.mp (hKABs hy) with h | h
            · exact hcA o ho y h
            · exact hcB o ho y h)
          simp only [ha0K, hbK, hb'K, if_true, if_false]
          omega
        · have := clique_union_le G OK KA hOKc hKAc (fun o ho y hy => hcA o ho y (hKAs hy))
          simp only [ha0K, hbK, hb'K, if_true, if_false]
          omega
    · by_cases hbb : b ∈ K' ∨ b' ∈ K'
      · have hcB := hcompB hbb
        have := clique_union_le G OK KB hOKc hKBc (fun o ho y hy => hcB o ho y (hKBs hy))
        simp only [ha0K, if_false]
        split_ifs <;> omega
      · push Not at hbb
        simp only [ha0K, hbb.1, hbb.2, if_false]
        omega
  obtain ⟨f1, hf1c, hf1s, hf1d⟩ :=
    lemmaW H1 hP1 _ (fun x => u1 x.1) G.cliqueNum le_rfl hclq
  have hOS : ∀ v, v ∉ A → v ∉ B → v ∈ S1 := fun v h1 h2 => (mem1 v).mpr (Or.inl ⟨h1, h2⟩)
  set φ : V → ℕ := fun v => if h : v ∈ S1 then ∑ j ∈ f1 ⟨v, h⟩, j else 0 with hφ
  have hφmem : ∀ v (h : v ∈ S1), v ∉ A → v ∉ B → φ v ∈ f1 ⟨v, h⟩ := by
    intro v h h1 h2
    have hc1 : (f1 ⟨v, h⟩).card = 1 := by
      rw [hf1c]
      have e1 : v ≠ a0 := fun e => h1 (e ▸ ha0)
      have e2 : v ≠ b := fun e => h2 (e ▸ hb)
      have e3 : v ≠ b' := fun e => h2 (e ▸ hb')
      simp [hu1, e1, e2, e3, h1, h2]
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc1
    simp only [hφ, dif_pos h, hj, Finset.sum_singleton, Finset.mem_singleton]
  have mA0 : a0 ∈ S1 := (mem1 a0).mpr (Or.inr (Or.inl rfl))
  have mB : b ∈ S1 := (mem1 b).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have mB' : b' ∈ S1 := (mem1 b').mpr (Or.inr (Or.inr (Or.inr rfl)))
  have cA0 : (f1 ⟨a0, mA0⟩).card = p := by
    rw [hf1c]; simp [hu1, ha0b, ha0b', ha0]
  have cB : (f1 ⟨b, mB⟩).card = r - p := by
    rw [hf1c]; simp [hu1, ha0b.symm, hbb', hb]
  have cB' : (f1 ⟨b', mB'⟩).card = p + q - r := by
    rw [hf1c]; simp [hu1, ha0b'.symm, hbb'.symm, hb']
  have dA0B : Disjoint (f1 ⟨a0, mA0⟩) (f1 ⟨b, mB⟩) := hf1d _ _ ((hH1 _ _).mpr (Or.inl hab))
  have dBB' : Disjoint (f1 ⟨b, mB⟩) (f1 ⟨b', mB'⟩) :=
    hf1d _ _ ((hH1 _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  refine ⟨φ, f1 ⟨a0, mA0⟩, f1 ⟨b, mB⟩ ∪ f1 ⟨b', mB'⟩, ?_, ?_, hf1s _,
    Finset.union_subset (hf1s _) (hf1s _), ?_, ?_, ?_, ?_, ?_⟩
  · intro v h1 h2
    exact Finset.mem_range.mp (hf1s _ (hφmem v (hOS v h1 h2) h1 h2))
  · intro x y hx1 hx2 hy1 hy2 hxy heq
    have hd := hf1d ⟨x, hOS x hx1 hx2⟩ ⟨y, hOS y hy1 hy2⟩ ((hH1 _ _).mpr (Or.inl hxy))
    exact Finset.disjoint_left.mp hd (hφmem x _ hx1 hx2) (heq ▸ hφmem y _ hy1 hy2)
  · intro j hj o ho1 ho2 ⟨a, ha, hoa⟩ heq
    have hcA : G.Adj o a0 := by
      rcases (hO o ho1 ho2).1 with h | h
      · exact h a0 ha0
      · exact absurd hoa (h a ha)
    have hd := hf1d ⟨o, hOS o ho1 ho2⟩ ⟨a0, mA0⟩ ((hH1 _ _).mpr (Or.inl hcA))
    exact Finset.disjoint_left.mp hd (hφmem o _ ho1 ho2) (heq ▸ hj)
  · intro j hj o ho1 ho2 ⟨x, hx, hox⟩ heq
    have hcB : ∀ y ∈ B, G.Adj o y := by
      rcases (hO o ho1 ho2).2 with h | h
      · exact h
      · exact absurd hox (h x hx)
    rcases Finset.mem_union.mp hj with hj | hj
    · have hd := hf1d ⟨o, hOS o ho1 ho2⟩ ⟨b, mB⟩ ((hH1 _ _).mpr (Or.inl (hcB b hb)))
      exact Finset.disjoint_left.mp hd (hφmem o _ ho1 ho2) (heq ▸ hj)
    · have hd := hf1d ⟨o, hOS o ho1 ho2⟩ ⟨b', mB'⟩ ((hH1 _ _).mpr (Or.inl (hcB b' hb')))
      exact Finset.disjoint_left.mp hd (hφmem o _ ho1 ho2) (heq ▸ hj)
  · intro K hK hKA
    rw [cA0]; exact hKAm K hKA hK
  · intro K hK hKB
    rw [Finset.card_union_of_disjoint dBB', cB, cB']
    have := hKBm K hKB hK
    omega
  · intro K hK hKAB
    have h1 := hKABm K hKAB hK
    have h2 : f1 ⟨a0, mA0⟩ ∪ f1 ⟨b, mB⟩ ⊆ f1 ⟨a0, mA0⟩ ∪ (f1 ⟨b, mB⟩ ∪ f1 ⟨b', mB'⟩) :=
      Finset.union_subset_union (le_refl _) Finset.subset_union_left
    have h3 := Finset.card_le_card h2
    rw [Finset.card_union_of_disjoint dA0B, cA0, cB] at h3
    omega
end SPGT.MJ4
namespace SPGT.MJ4
theorem step2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hB : IsBerge G)
    (hmin : ∀ n : ℕ, n < Fintype.card V → ∀ H : SimpleGraph (Fin n), IsBerge H → IsPerfect H)
    (A B : Finset V) (hAB : Disjoint A B)
    (c d f0 : V) (hcA : c ∉ A) (hcB : c ∉ B) (hc1 : ∀ a ∈ A, G.Adj c a)
    (hc2 : ∀ b ∈ B, ¬ G.Adj c b)
    (hdA : d ∉ A) (hdB : d ∉ B) (hd1 : ∀ a ∈ A, ¬ G.Adj d a) (hd2 : ∀ b ∈ B, G.Adj d b)
    (hcd : G.Adj c d) (hfA : f0 ∉ A) (hfB : f0 ∉ B) (hfc : f0 ≠ c) (hfd : f0 ≠ d)
    (φ : V → ℕ) (fA fB : Finset ℕ)
    (hφ1 : ∀ v, v ∉ A → v ∉ B → φ v < G.cliqueNum)
    (hφ2 : ∀ x y, x ∉ A → x ∉ B → y ∉ A → y ∉ B → G.Adj x y → φ x ≠ φ y)
    (hfAr : fA ⊆ Finset.range G.cliqueNum) (hfBr : fB ⊆ Finset.range G.cliqueNum)
    (hfA1 : ∀ j ∈ fA, ∀ o, o ∉ A → o ∉ B → (∃ a ∈ A, G.Adj o a) → φ o ≠ j)
    (hfB1 : ∀ j ∈ fB, ∀ o, o ∉ A → o ∉ B → (∃ b ∈ B, G.Adj o b) → φ o ≠ j)
    (hKA : ∀ K : Finset V, G.IsClique (K : Set V) → K ⊆ A → K.card ≤ fA.card)
    (hKB : ∀ K : Finset V, G.IsClique (K : Set V) → K ⊆ B → K.card ≤ fB.card)
    (hKAB : ∀ K : Finset V, G.IsClique (K : Set V) → K ⊆ A ∪ B → K.card ≤ (fA ∪ fB).card) :
    ∃ col : V → ℕ, (∀ v, col v < G.cliqueNum) ∧ ∀ x y, G.Adj x y → col x ≠ col y := by
  classical
  set x := (fA \ fB).card with hx
  set y := (fB \ fA).card with hy
  set k := (fA ∪ fB).card with hk
  have hk1 : fA.card + y = k := by
    rw [hy, hk, ← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_self_eq_union]
  have hk2 : fB.card + x = k := by
    rw [hx, hk, ← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_self_eq_union, Finset.union_comm]
  have hk3 : x + (fA ∩ fB).card = fA.card := Finset.card_sdiff_add_card_inter fA fB
  have dxy : Disjoint (fA \ fB) (fB \ fA) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_sdiff] at h1 h2; exact h1.2 h2.1
  have hcd' : c ≠ d := G.ne_of_adj hcd
  set S2 : Finset V := Finset.univ.filter (fun v => v ∈ A ∨ v ∈ B ∨ v = c ∨ v = d) with hS2
  have mem2 : ∀ v, v ∈ S2 ↔ v ∈ A ∨ v ∈ B ∨ v = c ∨ v = d := by intro v; simp [hS2]
  let H2 : SimpleGraph {v // v ∈ S2} := G.comap Subtype.val
  have hH2 : ∀ u v : {v // v ∈ S2}, H2.Adj u v ↔ G.Adj u.1 v.1 := fun _ _ => Iff.rfl
  have hBH2 : IsBerge H2 := berge_of_map H2 G Subtype.val Subtype.val_injective hB hH2
  have hcard2 : Fintype.card {v // v ∈ S2} < Fintype.card V := by
    apply Fintype.card_subtype_lt (x := f0)
    rw [mem2]; push Not
    exact ⟨hfA, hfB, hfc, hfd⟩
  have hP2 := HP_of_small hmin H2 hcard2 hBH2
  set u2 : V → ℕ := fun v => (if v = c then y else 0) + (if v = d then x else 0) +
    (if v ∈ A ∨ v ∈ B then 1 else 0) with hu2
  have hclq : ∀ K : Finset {v // v ∈ S2}, H2.IsClique (K : Set {v // v ∈ S2}) →
      ∑ v ∈ K, u2 v.1 ≤ k := by
    intro K hK
    set K' := K.map (Function.Embedding.subtype _) with hK'
    have hsum : ∑ v ∈ K, u2 v.1 = ∑ v ∈ K', u2 v := by
      rw [hK', Finset.sum_map]; rfl
    have hK'c : G.IsClique (K' : Set V) := by
      intro a ha b hb hab
      simp only [hK', Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
        Finset.mem_coe] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      exact hK ha' hb' (fun h => hab (h ▸ rfl))
    set L := K'.filter (fun v => v ∈ A ∨ v ∈ B) with hL
    have hLc : G.IsClique (L : Set V) :=
      hK'c.subset (by rw [Finset.coe_subset]; exact Finset.filter_subset _ _)
    have hsum2 : ∑ v ∈ K', u2 v = (if c ∈ K' then y else 0) + (if d ∈ K' then x else 0) +
        L.card := by
      rw [hL, Finset.card_filter]
      simp only [hu2, Finset.sum_add_distrib, Finset.sum_ite_eq']
    rw [hsum, hsum2]
    have hLmem : ∀ v ∈ L, v ∈ K' ∧ (v ∈ A ∨ v ∈ B) := fun v hv => Finset.mem_filter.mp hv
    by_cases hcK : c ∈ K' <;> by_cases hdK : d ∈ K'
    · have hL0 : L = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro v hv
        obtain ⟨hvK, hvAB⟩ := hLmem v hv
        rcases hvAB with hvA | hvB
        · exact hd1 v hvA (hK'c hdK hvK (fun h => hdA (h ▸ hvA)))
        · exact hc2 v hvB (hK'c hcK hvK (fun h => hcB (h ▸ hvB)))
      simp only [hcK, hdK, hL0, if_true, Finset.card_empty]
      have h1 := Finset.card_union_of_disjoint dxy
      have h2 : fA \ fB ∪ fB \ fA ⊆ fA ∪ fB := Finset.union_subset
        (Finset.sdiff_subset.trans Finset.subset_union_left)
        (Finset.sdiff_subset.trans Finset.subset_union_right)
      have h3 := Finset.card_le_card h2
      omega
    · have hLA : L ⊆ A := by
        intro v hv
        obtain ⟨hvK, hvAB⟩ := hLmem v hv
        rcases hvAB with hvA | hvB
        · exact hvA
        · exact absurd (hK'c hcK hvK (fun h => hcB (h ▸ hvB))) (hc2 v hvB)
      have := hKA L hLc hLA
      simp only [hcK, hdK, if_true, if_false]
      omega
    · have hLB : L ⊆ B := by
        intro v hv
        obtain ⟨hvK, hvAB⟩ := hLmem v hv
        rcases hvAB with hvA | hvB
        · exact absurd (hK'c hdK hvK (fun h => hdA (h ▸ hvA))) (hd1 v hvA)
        · exact hvB
      have := hKB L hLc hLB
      simp only [hcK, hdK, if_true, if_false]
      omega
    · have hLAB : L ⊆ A ∪ B := by
        intro v hv
        exact Finset.mem_union.mpr (hLmem v hv).2
      have := hKAB L hLc hLAB
      simp only [hcK, hdK, if_false]
      omega
  obtain ⟨g, hgc, hgs, hgd⟩ := lemmaW H2 hP2 _ (fun v => u2 v.1) k le_rfl hclq
  have mc : c ∈ S2 := (mem2 c).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have md : d ∈ S2 := (mem2 d).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have mAB : ∀ v, v ∈ A ∨ v ∈ B → v ∈ S2 := fun v h => (mem2 v).mpr (by tauto)
  have cgc : (g ⟨c, mc⟩).card = y := by
    rw [hgc]; simp [hu2, hcd', hcA, hcB]
  have cgd : (g ⟨d, md⟩).card = x := by
    rw [hgc]; simp [hu2, hcd'.symm, hdA, hdB]
  have dcd : Disjoint (g ⟨c, mc⟩) (g ⟨d, md⟩) := hgd _ _ ((hH2 _ _).mpr hcd)
  have c3 : (Finset.range k \ (g ⟨c, mc⟩ ∪ g ⟨d, md⟩)).card ≤ (fA ∩ fB).card := by
    have hsub : g ⟨c, mc⟩ ∪ g ⟨d, md⟩ ⊆ Finset.range k :=
      Finset.union_subset (hgs _) (hgs _)
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_range,
      Finset.card_union_of_disjoint dcd, cgc, cgd]
    omega
  have d12 : Disjoint (fB \ fA) (fA \ fB) := dxy.symm
  have d13 : Disjoint (fB \ fA) (fA ∩ fB) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_sdiff, Finset.mem_inter] at h1 h2; exact h1.2 h2.1
  have d23 : Disjoint (fA \ fB) (fA ∩ fB) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_sdiff, Finset.mem_inter] at h1 h2; exact h1.2 h2.2
  obtain ⟨τ, hτi, hτm⟩ := assign3 (g ⟨c, mc⟩) (g ⟨d, md⟩) (Finset.range k) (fB \ fA) (fA \ fB)
    (fA ∩ fB) (by rw [cgc]) (by rw [cgd]) c3 d12 d13 d23
  have hτA : ∀ j ∈ Finset.range k, j ∉ g ⟨c, mc⟩ → τ j ∈ fA := by
    intro j hj hjc
    by_cases hjd : j ∈ g ⟨d, md⟩
    · exact (Finset.mem_sdiff.mp ((hτm j hj).2.1 hjd hjc)).1
    · exact (Finset.mem_inter.mp ((hτm j hj).2.2 hjc hjd)).1
  have hτB : ∀ j ∈ Finset.range k, j ∉ g ⟨d, md⟩ → τ j ∈ fB := by
    intro j hj hjd
    by_cases hjc : j ∈ g ⟨c, mc⟩
    · exact (Finset.mem_sdiff.mp ((hτm j hj).1 hjc)).1
    · exact (Finset.mem_inter.mp ((hτm j hj).2.2 hjc hjd)).2
  set sel : V → ℕ := fun v => if h : v ∈ S2 then ∑ j ∈ g ⟨v, h⟩, j else 0 with hsel
  have hselm : ∀ v (h : v ∈ S2), v ∈ A ∨ v ∈ B → sel v ∈ g ⟨v, h⟩ := by
    intro v h hv
    have hc1' : (g ⟨v, h⟩).card = 1 := by
      rw [hgc]
      have e1 : v ≠ c := fun e => by rw [e] at hv; tauto
      have e2 : v ≠ d := fun e => by rw [e] at hv; tauto
      simp [hu2, e1, e2, hv]
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc1'
    simp only [hsel, dif_pos h, hj, Finset.sum_singleton, Finset.mem_singleton]
  have hselr : ∀ v, v ∈ A ∨ v ∈ B → sel v ∈ Finset.range k :=
    fun v hv => hgs _ (hselm v (mAB v hv) hv)
  have hselA : ∀ v, v ∈ A → τ (sel v) ∈ fA := by
    intro v hv
    have hvAB : v ∈ A ∨ v ∈ B := Or.inl hv
    apply hτA _ (hselr v hvAB)
    intro hj
    have hd := hgd ⟨c, mc⟩ ⟨v, mAB v hvAB⟩ ((hH2 _ _).mpr (hc1 v hv))
    exact Finset.disjoint_left.mp hd hj (hselm v _ hvAB)
  have hselB : ∀ v, v ∈ B → τ (sel v) ∈ fB := by
    intro v hv
    have hvAB : v ∈ A ∨ v ∈ B := Or.inr hv
    apply hτB _ (hselr v hvAB)
    intro hj
    have hd := hgd ⟨d, md⟩ ⟨v, mAB v hvAB⟩ ((hH2 _ _).mpr (hd2 v hv))
    exact Finset.disjoint_left.mp hd hj (hselm v _ hvAB)
  refine ⟨fun v => if v ∈ A ∨ v ∈ B then τ (sel v) else φ v, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ A ∨ v ∈ B
    · simp only [hv, if_true]
      rcases hv with hv | hv
      · exact Finset.mem_range.mp (hfAr (hselA v hv))
      · exact Finset.mem_range.mp (hfBr (hselB v hv))
    · simp only [hv, if_false]
      push Not at hv
      exact hφ1 v hv.1 hv.2
  · intro a b hab
    by_cases ha : a ∈ A ∨ a ∈ B <;> by_cases hb : b ∈ A ∨ b ∈ B
    · simp only [ha, hb, if_true]
      intro heq
      have hj := hτi (Finset.mem_coe.mpr (hselr a ha)) (Finset.mem_coe.mpr (hselr b hb)) heq
      have hd := hgd ⟨a, mAB a ha⟩ ⟨b, mAB b hb⟩ ((hH2 _ _).mpr hab)
      exact Finset.disjoint_left.mp hd (hselm a _ ha) (hj ▸ hselm b _ hb)
    · simp only [ha, hb, if_true, if_false]
      push Not at hb
      rcases ha with ha | ha
      · exact fun h => hfA1 _ (hselA a ha) b hb.1 hb.2 ⟨a, ha, hab.symm⟩ h.symm
      · exact fun h => hfB1 _ (hselB a ha) b hb.1 hb.2 ⟨a, ha, hab.symm⟩ h.symm
    · simp only [ha, hb, if_true, if_false]
      push Not at ha
      rcases hb with hb | hb
      · exact fun h => hfA1 _ (hselA b hb) a ha.1 ha.2 ⟨b, hb, hab⟩ h
      · exact fun h => hfB1 _ (hselB b hb) a ha.1 ha.2 ⟨b, hb, hab⟩ h
    · simp only [ha, hb, if_false]
      push Not at ha hb
      exact hφ2 a b ha.1 ha.2 hb.1 hb.2 hab
end SPGT.MJ4
namespace SPGT.MJ4
theorem perfect_of_col {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hmin : ∀ n : ℕ, n < Fintype.card V → ∀ H : SimpleGraph (Fin n), IsBerge H → IsPerfect H)
    (hB : IsBerge G) (col : V → ℕ) (h1 : ∀ v, col v < G.cliqueNum)
    (h2 : ∀ x y, G.Adj x y → col x ≠ col y) : IsPerfect G := by
  classical
  intro X
  refine le_antisymm ?_ SimpleGraph.cliqueNum_le_chromaticNumber
  by_cases hX : X = Set.univ
  · subst hX
    have hle : G.cliqueNum ≤ (G.induce Set.univ).cliqueNum := by
      obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
      let emb : V ↪ (Set.univ : Set V) :=
        ⟨fun v => ⟨v, Set.mem_univ v⟩, fun a b h => congrArg Subtype.val h⟩
      have hc : (G.induce Set.univ).IsClique ((s.map emb : Finset _) : Set _) := by
        intro a ha b hb hab
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
        obtain ⟨a', ha', rfl⟩ := ha
        obtain ⟨b', hb', rfl⟩ := hb
        exact hs.isClique ha' hb' (fun h => hab (h ▸ rfl))
      have := SimpleGraph.IsClique.card_le_cliqueNum (tc := hc)
      rw [Finset.card_map, hs.card_eq] at this
      exact this
    have hcol : (G.induce Set.univ).Colorable (G.induce Set.univ).cliqueNum :=
      ⟨SimpleGraph.Coloring.mk (fun v => ⟨col v.1, lt_of_lt_of_le (h1 v.1) hle⟩) (by
        intro a b hab heq
        exact h2 a.1 b.1 hab (congrArg Fin.val heq))⟩
    exact SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol
  · obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem X).mp hX
    have hcard : Fintype.card X < Fintype.card V := Fintype.card_subtype_lt hv
    exact chrom_le_of_HP _ (HP_of_small hmin (G.induce X) hcard (berge_induce G hB X))
theorem core_set {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hB : IsBerge G)
    (hmin : ∀ n : ℕ, n < Fintype.card V → ∀ H : SimpleGraph (Fin n), IsBerge H → IsPerfect H)
    (A B : Set V) (hA0 : A.Nonempty) (hAB : Disjoint A B)
    (hAn : ∀ a ∈ A, (∃ b ∈ B, G.Adj a b) ∧ ∃ b ∈ B, ¬ G.Adj a b)
    (hBn : ∀ b ∈ B, (∃ a ∈ A, G.Adj b a) ∧ ∃ a ∈ A, ¬ G.Adj b a)
    (hO : ∀ v, v ∉ A → v ∉ B →
      (IsCompleteTo G v A ∨ IsAnticompleteTo G v A) ∧
      (IsCompleteTo G v B ∨ IsAnticompleteTo G v B))
    (c d f0 : V) (hc : c ∉ A ∧ c ∉ B ∧ IsCompleteTo G c A ∧ IsAnticompleteTo G c B)
    (hd : d ∉ A ∧ d ∉ B ∧ IsAnticompleteTo G d A ∧ IsCompleteTo G d B) (hcd : G.Adj c d)
    (hf : f0 ∉ A ∧ f0 ∉ B ∧ f0 ≠ c ∧ f0 ≠ d) : IsPerfect G := by
  classical
  set Af : Finset V := Finset.univ.filter (· ∈ A) with hAf
  set Bf : Finset V := Finset.univ.filter (· ∈ B) with hBf
  have mA : ∀ v, v ∈ Af ↔ v ∈ A := fun v => by simp [hAf]
  have mB : ∀ v, v ∈ Bf ↔ v ∈ B := fun v => by simp [hBf]
  have hABf : Disjoint Af Bf := by
    rw [Finset.disjoint_left]; intro v h1 h2
    exact Set.disjoint_left.mp hAB ((mA v).mp h1) ((mB v).mp h2)
  have hAnf : ∀ a ∈ Af, (∃ b ∈ Bf, G.Adj a b) ∧ ∃ b ∈ Bf, ¬ G.Adj a b := by
    intro a ha
    obtain ⟨⟨b, hb, h⟩, ⟨b', hb', h'⟩⟩ := hAn a ((mA a).mp ha)
    exact ⟨⟨b, (mB b).mpr hb, h⟩, ⟨b', (mB b').mpr hb', h'⟩⟩
  have hBnf : ∀ b ∈ Bf, (∃ a ∈ Af, G.Adj b a) ∧ ∃ a ∈ Af, ¬ G.Adj b a := by
    intro b hb
    obtain ⟨⟨a, ha, h⟩, ⟨a', ha', h'⟩⟩ := hBn b ((mB b).mp hb)
    exact ⟨⟨a, (mA a).mpr ha, h⟩, ⟨a', (mA a').mpr ha', h'⟩⟩
  have hOf : ∀ v, v ∉ Af → v ∉ Bf → ((∀ a ∈ Af, G.Adj v a) ∨ (∀ a ∈ Af, ¬ G.Adj v a)) ∧
      ((∀ b ∈ Bf, G.Adj v b) ∨ (∀ b ∈ Bf, ¬ G.Adj v b)) := by
    intro v h1 h2
    rw [mA] at h1; rw [mB] at h2
    obtain ⟨hA', hB'⟩ := hO v h1 h2
    refine ⟨?_, ?_⟩
    · rcases hA' with h | h
      · exact Or.inl (fun a ha => h a ((mA a).mp ha))
      · exact Or.inr (fun a ha => h a ((mA a).mp ha))
    · rcases hB' with h | h
      · exact Or.inl (fun a ha => h a ((mB a).mp ha))
      · exact Or.inr (fun a ha => h a ((mB a).mp ha))
  obtain ⟨a0, ha0⟩ := hA0
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hc
  obtain ⟨hd1, hd2, hd3, hd4⟩ := hd
  obtain ⟨hf1, hf2, hf3, hf4⟩ := hf
  obtain ⟨φ, fA, fB, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ :=
    step1 G hB hmin Af Bf hABf hAnf hBnf hOf ⟨a0, (mA a0).mpr ha0⟩
  obtain ⟨col, h1, h2⟩ := step2 G hB hmin Af Bf hABf c d f0
    (fun h => hc1 ((mA c).mp h)) (fun h => hc2 ((mB c).mp h))
    (fun a ha => hc3 a ((mA a).mp ha)) (fun a ha => hc4 a ((mB a).mp ha))
    (fun h => hd1 ((mA d).mp h)) (fun h => hd2 ((mB d).mp h))
    (fun a ha => hd3 a ((mA a).mp ha)) (fun a ha => hd4 a ((mB a).mp ha)) hcd
    (fun h => hf1 ((mA f0).mp h)) (fun h => hf2 ((mB f0).mp h)) hf3 hf4
    φ fA fB s1 s2 s3 s4 s5 s6 s7 s8 s9
  exact perfect_of_col G hmin hB col h1 h2
theorem no_mjoin {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsMinimumImperfect G) : ¬ IsMJoin G := by
  classical
  rintro ⟨A, B, hAne, hBne, hAB, hA, hB', hO, ⟨vF, hF1, hF2, hF3, hF4⟩,
    ⟨vC, hC1, hC2, hC3, hC4⟩, ⟨vD, hD1, hD2, hD3, hD4⟩, -⟩
  obtain ⟨hBerge, hnp, hmin⟩ := hG
  obtain ⟨a0, ha0⟩ := hAne
  obtain ⟨b0, hb0⟩ := hBne
  have hFC : vF ≠ vC := fun h => hC4 b0 hb0 (h ▸ hF4 b0 hb0)
  have hFD : vF ≠ vD := fun h => hD3 a0 ha0 (h ▸ hF3 a0 ha0)
  have hCD : vC ≠ vD := fun h => hD3 a0 ha0 (h ▸ hC3 a0 ha0)
  by_cases hadj : G.Adj vC vD
  · exact hnp (core_set G hBerge hmin A B ⟨a0, ha0⟩ hAB hA hB' hO vC vD vF
      ⟨hC1, hC2, hC3, hC4⟩ ⟨hD1, hD2, hD3, hD4⟩ hadj ⟨hF1, hF2, hFC, hFD⟩)
  · have hBc : IsBerge Gᶜ := ⟨hBerge.2, by simpa using hBerge.1⟩
    have toC : ∀ v (X : Set V), v ∉ X → IsAnticompleteTo G v X → IsCompleteTo Gᶜ v X :=
      fun v X hv h x hx => (SimpleGraph.compl_adj G v x).mpr ⟨fun e => hv (e ▸ hx), h x hx⟩
    have toA : ∀ v (X : Set V), IsCompleteTo G v X → IsAnticompleteTo Gᶜ v X :=
      fun v X h x hx hc => ((SimpleGraph.compl_adj G v x).mp hc).2 (h x hx)
    have hAc : ∀ a ∈ A, (∃ b ∈ B, Gᶜ.Adj a b) ∧ ∃ b ∈ B, ¬ Gᶜ.Adj a b := by
      intro a ha
      obtain ⟨⟨b, hb, h⟩, ⟨b', hb', h'⟩⟩ := hA a ha
      refine ⟨⟨b', hb', (SimpleGraph.compl_adj G a b').mpr
        ⟨fun e => Set.disjoint_left.mp hAB ha (e ▸ hb'), h'⟩⟩, ⟨b, hb, fun hc => ?_⟩⟩
      exact ((SimpleGraph.compl_adj G a b).mp hc).2 h
    have hBc' : ∀ b ∈ B, (∃ a ∈ A, Gᶜ.Adj b a) ∧ ∃ a ∈ A, ¬ Gᶜ.Adj b a := by
      intro b hb
      obtain ⟨⟨a, ha, h⟩, ⟨a', ha', h'⟩⟩ := hB' b hb
      refine ⟨⟨a', ha', (SimpleGraph.compl_adj G b a').mpr
        ⟨fun e => Set.disjoint_left.mp hAB ha' (e ▸ hb), h'⟩⟩, ⟨a, ha, fun hc => ?_⟩⟩
      exact ((SimpleGraph.compl_adj G b a).mp hc).2 h
    have hOc : ∀ v, v ∉ A → v ∉ B →
        (IsCompleteTo Gᶜ v A ∨ IsAnticompleteTo Gᶜ v A) ∧
        (IsCompleteTo Gᶜ v B ∨ IsAnticompleteTo Gᶜ v B) := by
      intro v h1 h2
      obtain ⟨hA', hB''⟩ := hO v h1 h2
      refine ⟨?_, ?_⟩
      · rcases hA' with h | h
        · exact Or.inr (toA v A h)
        · exact Or.inl (toC v A h1 h)
      · rcases hB'' with h | h
        · exact Or.inr (toA v B h)
        · exact Or.inl (toC v B h2 h)
    have hP := core_set Gᶜ hBc hmin A B ⟨a0, ha0⟩ hAB hAc hBc' hOc vD vC vF
      ⟨hD1, hD2, toC vD A hD1 hD3, toA vD B hD4⟩ ⟨hC1, hC2, toA vC A hC3, toC vC B hC2 hC4⟩
      ((SimpleGraph.compl_adj G vD vC).mpr ⟨hCD.symm, fun h => hadj h.symm⟩)
      ⟨hF1, hF2, hFD, hFC⟩
    have := complement_perfect Gᶜ hP
    rw [compl_compl] at this
    exact hnp this
end SPGT.MJ4
open SPGT StrongPerfectGraph.Main in
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsMinimumImperfect G) : ¬ IsMJoin G :=
  SPGT.MJ4.no_mjoin G hG
