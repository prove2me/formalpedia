-- Prove2me | solution 1 for SeymourMFMC.Binary.claim_5_18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:51:34.312135+00:00
-- url     : https://prove2.me/submissions/62224654-e300-4aaa-ab7e-afbe2c4ecc7e

import Mathlib
import Definitions.hex_ca.hex_63.Def_SMFC_Basic
import Theorems.hex_d5.hex_b5.Thm_SeymourMFMC_Binary_claim_5_11
import Theorems.hex_88.hex_76.Thm_SeymourMFMC_Binary_claim_5_12
import Theorems.hex_71.hex_79.Thm_SeymourMFMC_Binary_claim_5_17
import Theorems.hex_f8.hex_94.Thm_SeymourMFMC_Binary_zblock_spec

namespace SeymourMFMC.Binary

private lemma c518_Zset_sub {α : Type*} [DecidableEq α] (L : Finset (Finset α)) :
    Zset L ⊆ ground L := Finset.filter_subset _ _

private lemma c518_mem_Zblocks {α : Type*} [DecidableEq α] {L : Finset (Finset α)}
    {Zi : Finset α} (h : Zi ∈ Zblocks L) : ∃ z ∈ Zset L, Zblock L z = Zi := by
  unfold Zblocks at h
  exact Finset.mem_image.mp h

private lemma c518_mb_contr {α : Type*} [DecidableEq α] {L : Finset (Finset α)}
    {Zi B : Finset α} (htau : tau (contraction L Zi) = tau L)
    (hB : B ∈ mb (contraction L Zi)) : B ∈ mb L ∧ Disjoint B Zi := by
  rw [mem_mb] at hB
  rw [mem_blocker_contraction] at hB
  exact ⟨mem_mb.mpr ⟨hB.1.1, hB.2.trans htau⟩, hB.1.2⟩

private lemma c518_card_image_le {β γ δ : Type*} [DecidableEq γ] [DecidableEq δ]
    (s : Finset β) (f : β → γ) (g : β → δ)
    (h : ∀ a ∈ s, ∀ b ∈ s, f a = f b → g a = g b) :
    (s.image g).card ≤ (s.image f).card := by
  classical
  rcases s.eq_empty_or_nonempty with hs | ⟨a0, ha0⟩
  · simp [hs]
  let G : δ → γ := fun d => if hd : ∃ a ∈ s, g a = d then f hd.choose else f a0
  refine Finset.card_le_card_of_injOn G ?_ ?_
  · intro d hd
    rw [Finset.mem_coe, Finset.mem_image] at hd
    have hd' : ∃ a ∈ s, g a = d := hd
    simp only [G, hd', dite_true]
    exact Finset.mem_image_of_mem f hd'.choose_spec.1
  · intro d1 hd1 d2 hd2 heq
    rw [Finset.mem_coe, Finset.mem_image] at hd1 hd2
    have h1 : ∃ a ∈ s, g a = d1 := hd1
    have h2 : ∃ a ∈ s, g a = d2 := hd2
    simp only [G, h1, h2, dite_true] at heq
    have := h _ h1.choose_spec.1 _ h2.choose_spec.1 heq
    rw [← h1.choose_spec.2, ← h2.choose_spec.2, this]

private lemma c518_sum {α : Type*} [DecidableEq α] (B : Finset α) (x x1 a : α)
    (h1 : x ≠ x1) (h2 : x ≠ a) (h3 : x1 ≠ a) :
    ∑ u ∈ B, (if u = x then 0 else if u = x1 ∨ u = a then 2 else 1) +
        (if x ∈ B then 1 else 0) =
      B.card + (if x1 ∈ B then 1 else 0) + (if a ∈ B then 1 else 0) := by
  have hpt : ∀ u, (if u = x then 0 else if u = x1 ∨ u = a then 2 else 1) +
      (if u = x then 1 else 0) = 1 + ((if u = x1 then 1 else 0) + (if u = a then 1 else 0)) := by
    intro u
    by_cases hx : u = x
    · subst hx; simp [h1, h2]
    · by_cases hx1 : u = x1
      · subst hx1; simp [hx, h3]
      · by_cases ha : u = a
        · subst ha; simp [hx, hx1]
        · simp [hx, hx1, ha]
  have e1 : ∑ u ∈ B, (if u = x then (1:ℕ) else 0) = if x ∈ B then 1 else 0 := by
    rw [Finset.sum_ite_eq']
  have e2 : ∑ u ∈ B, (if u = x1 then (1:ℕ) else 0) = if x1 ∈ B then 1 else 0 := by
    rw [Finset.sum_ite_eq']
  have e3 : ∑ u ∈ B, (if u = a then (1:ℕ) else 0) = if a ∈ B then 1 else 0 := by
    rw [Finset.sum_ite_eq']
  rw [← e1, ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun u _ => hpt u),
    Finset.sum_add_distrib, Finset.sum_add_distrib, e2, e3]
  simp [add_assoc]

private lemma c518_cover {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (z : α) (hzZ : z ∈ Zset L) (x : α) (hx : x ∈ ground L) (hxn : x ∉ Zblock L z) :
    ∃ B ∈ mb L, x ∈ B ∧ Disjoint B (Zblock L z) := by
  have hz : z ∈ ground L := c518_Zset_sub L hzZ
  obtain ⟨-, -, -, harr, hmbsub⟩ := zblock_spec L hL z hzZ
  by_cases hA : Arrow L x z
  · exact absurd ((harr x (claim_5_12 L hL z x hzZ hA)).1 hA).1 hxn
  · by_cases hp : z ∈ point L x
    · exact absurd (Finset.mem_union_left _ (mem_point_comm hL.clutter hL.binary hx hp)) hxn
    · have h' : ¬ ∀ B ∈ mb L, x ∈ B → z ∈ B := fun h => hA ⟨hx, hz, h, hp⟩
      push Not at h'
      obtain ⟨B, hB, hxB, hzB⟩ := h'
      refine ⟨B, hB, hxB, ?_⟩
      by_contra hnd
      have hne : (B ∩ Zblock L z).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hnd
      exact hzB (hmbsub B hB hne (Finset.mem_union_left _ (mem_point_self L z)))

private lemma c518_sdiff_erase {α : Type*} [DecidableEq α] (B : Finset α) (x z a : α) :
    B \ {x, z, a} = (B \ {x, a}).erase z := by
  ext u
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
  tauto

private lemma c518_iff {α : Type*} [DecidableEq α] (B : Finset α) (x a z y : α)
    (hxz : x ≠ z) (hxy : x ≠ y) (haz : a ≠ z) (hay : a ≠ y)
    (h : (B \ {x, z, a}).card % 2 = (B \ {x, y, a}).card % 2) : z ∈ B ↔ y ∈ B := by
  rw [c518_sdiff_erase, c518_sdiff_erase] at h
  have mz : z ∈ B \ {x, a} ↔ z ∈ B := by
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · intro h; exact ⟨h, by rintro (h' | h') <;> [exact hxz h'.symm; exact haz h'.symm]⟩
  have my : y ∈ B \ {x, a} ↔ y ∈ B := by
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · intro h; exact ⟨h, by rintro (h' | h') <;> [exact hxy h'.symm; exact hay h'.symm]⟩
  have cz := Finset.card_erase_add_one (s := B \ {x, a}) (a := z)
  have cy := Finset.card_erase_add_one (s := B \ {x, a}) (a := y)
  by_cases hzB : z ∈ B <;> by_cases hyB : y ∈ B
  · exact iff_of_true hzB hyB
  · have h1 := cz (mz.mpr hzB)
    rw [Finset.erase_eq_of_notMem (fun h => hyB (my.mp h))] at h
    omega
  · have h1 := cy (my.mpr hyB)
    rw [Finset.erase_eq_of_notMem (fun h => hzB (mz.mp h))] at h
    omega
  · exact iff_of_false hzB hyB

theorem solution_inner {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (Zi : Finset α) (hZi : Zi ∈ Zblocks L) :
    ground (contraction L Zi) = ground L \ Zi ∧ tau (contraction L Zi) = tau L ∧
      IsClutter (contraction L Zi) ∧ IsBinary (contraction L Zi) ∧
      IsMengerian (contraction L Zi) ∧ IsCritical (contraction L Zi) ∧
      ∀ x, IsInitial (contraction L Zi) x → x ∈ Zset L ∪ Ublock L Zi := by
  obtain ⟨z, hzZ, rfl⟩ := c518_mem_Zblocks hZi
  have hzG : z ∈ ground L := c518_Zset_sub L hzZ
  obtain ⟨⟨y, hyZ, hyz, hzy, hZeq, hdisj, -⟩, hsub, hclos, harr, hmbsub⟩ :=
    zblock_spec L hL z hzZ
  have hzZi : z ∈ Zblock L z := Finset.mem_union_left _ (mem_point_self L z)
  have hyZi : y ∈ Zblock L z := by rw [hZeq]; exact Finset.mem_union_right _ (mem_point_self L y)
  set L1 := contraction L (Zblock L z) with hL1
  have hG := c518_cover L hL z hzZ
  -- ground
  have hground : ground L1 = ground L \ Zblock L z := by
    apply subset_antisymm (ground_contraction_subset _ _)
    intro x hx
    rw [Finset.mem_sdiff] at hx
    obtain ⟨B, hB, hxB, hd⟩ := hG x hx.1 hx.2
    have hB1 : B ∈ blocker L1 := mem_blocker_contraction.mpr ⟨(mem_mb.mp hB).1, hd⟩
    exact blocker_subset_ground hB1 hxB
  have hex : ∃ x ∈ ground L, x ∉ Zblock L z := by
    have h4 := claim_5_17 L hL
    obtain ⟨Zj, hZj, hne⟩ := Finset.exists_mem_ne (s := Zblocks L) (by omega) (Zblock L z)
    obtain ⟨z', hz', rfl⟩ := c518_mem_Zblocks hZj
    exact ⟨z', c518_Zset_sub L hz', fun hmem => hne (hclos z' hmem)⟩
  -- tau
  have htau : tau L1 = tau L := by
    obtain ⟨x, hx, hxn⟩ := hex
    obtain ⟨B, hB, hxB, hd⟩ := hG x hx hxn
    have hB1 : B ∈ blocker L1 := mem_blocker_contraction.mpr ⟨(mem_mb.mp hB).1, hd⟩
    apply le_antisymm
    · exact (tau_le_card hB1).trans (mem_mb.mp hB).2.le
    · obtain ⟨B', hB', -⟩ := exists_mem_mb ⟨B, hB1⟩
      rw [mem_mb] at hB'
      have := tau_le_card (mem_blocker_contraction.mp hB'.1).1
      omega
  have hcl : IsClutter L1 := contraction_isClutter _ _
  have hbin1 : IsBinary L1 := contraction_isBinary hL.binary _
  -- critical
  have hcrit : IsCritical L1 := by
    unfold IsCritical
    apply subset_antisymm
    · intro u hu
      rw [mem_ground] at hu
      obtain ⟨B, hB, huB⟩ := hu
      exact blocker_subset_ground (mem_mb.mp hB).1 huB
    · intro u hu
      rw [hground, Finset.mem_sdiff] at hu
      obtain ⟨B, hB, huB, hd⟩ := hG u hu.1 hu.2
      rw [mem_ground]
      exact ⟨B, mem_mb.mpr ⟨mem_blocker_contraction.mpr ⟨(mem_mb.mp hB).1, hd⟩,
        (mem_mb.mp hB).2.trans htau.symm⟩, huB⟩
  -- fewer points
  have hnpts : npts L1 < npts L := by
    unfold npts
    rw [hground]
    calc ((ground L \ Zblock L z).image (point L1)).card
        ≤ ((ground L \ Zblock L z).image (point L)).card := by
          apply c518_card_image_le
          intro a ha b hb hab
          have ha1 : a ∈ ground L1 := by rw [hground]; exact ha
          have hb1 : b ∈ ground L1 := by rw [hground]; exact hb
          rw [Finset.mem_sdiff] at ha
          have hbp : b ∈ point L a := hab ▸ mem_point_self L b
          have hbp' := (mem_point_iff hL.clutter hL.binary ha.1).mp hbp
          have hbp1 : b ∈ point L1 a :=
            (mem_point_iff hcl hbin1 ha1).mpr ⟨hb1, fun B hB =>
              hbp'.2 B (mem_blocker_contraction.mp hB).1⟩
          exact (point_eq_of_mem hcl hbin1 ha1 hbp1).symm
      _ < ((ground L).image (point L)).card := by
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.image_subset_image Finset.sdiff_subset, ?_⟩
          intro heq
          have hzimg : point L z ∈ (ground L).image (point L) := Finset.mem_image_of_mem _ hzG
          rw [← heq, Finset.mem_image] at hzimg
          obtain ⟨a, ha, hpa⟩ := hzimg
          rw [Finset.mem_sdiff] at ha
          apply ha.2
          have : a ∈ point L z := hpa ▸ mem_point_self L a
          exact Finset.mem_union_left _ this
  -- Mengerian
  have hMen : IsMengerian L1 := by
    apply hL.smaller_mengerian L1 hcl hbin1 _ hnpts
    intro hQ
    apply hL.noQ6
    obtain ⟨L'', hmin, f, hf⟩ := hQ
    refine ⟨L'', ?_, f, hf⟩
    unfold IsMinor at hmin ⊢
    exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single ⟨Zblock L z, Or.inr rfl⟩) hmin
  refine ⟨hground, htau, hcl, hbin1, hMen, hcrit, ?_⟩
  -- initial elements
  intro x hxI
  by_contra hxn
  rw [Finset.mem_union, not_or] at hxn
  have hx1 : x ∈ ground L1 := hxI.1
  have hx1' := hx1
  rw [hground, Finset.mem_sdiff] at hx1'
  obtain ⟨hxG, hxZi⟩ := hx1'
  have hS : ∃ a ∈ Zset L, Arrow L a x ∧ a ∉ Zblock L z := by
    by_contra hcon
    push Not at hcon
    apply hxn.2
    unfold Ublock
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_sdiff.mpr ⟨hxG, hxn.1⟩, ?_⟩
    obtain ⟨z0, hz0, hz0x⟩ := claim_5_11 L hL x hxG hxn.1
    have hz0Zi := hcon z0 hz0 hz0x
    ext z'
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hz', ha⟩
      exact hcon z' hz' ha
    · intro hz'Zi
      have hz'Z : z' ∈ Zset L := hsub hz'Zi
      refine ⟨hz'Z, c518_Zset_sub L hz'Z, hxG, ?_, ?_⟩
      · intro B hB hz'B
        have hZB : Zblock L z ⊆ B :=
          hmbsub B hB ⟨z', Finset.mem_inter.mpr ⟨hz'B, hz'Zi⟩⟩
        exact hz0x.2.2.1 B hB (hZB hz0Zi)
      · intro hxp
        have hxz' : x ∈ Zblock L z' := Finset.mem_union_left _ hxp
        rw [hclos z' hz'Zi] at hxz'
        exact hxZi hxz'
  obtain ⟨a, haZ, hax, haZi⟩ := hS
  have haG : a ∈ ground L := c518_Zset_sub L haZ
  have ha1 : a ∈ ground L1 := by rw [hground]; exact Finset.mem_sdiff.mpr ⟨haG, haZi⟩
  have hxpa : x ∈ point L1 a := by
    by_contra hnp
    apply hxI.2 a ha1
    refine ⟨ha1, hx1, ?_, hnp⟩
    intro B hB haB
    obtain ⟨hBmb, -⟩ := c518_mb_contr htau hB
    exact hax.2.2.1 B hBmb haB
  have hpar : ∀ B ∈ blocker L, Disjoint B (Zblock L z) → (a ∈ B ↔ x ∈ B) := by
    intro B hB hd
    exact ((mem_point_iff hcl hbin1 ha1).mp hxpa).2 B (mem_blocker_contraction.mpr ⟨hB, hd⟩)
  have hmbZ : ∀ B ∈ mb L, x ∈ B → a ∉ B → Zblock L z ⊆ B := by
    intro B hB hxB haB
    apply hmbsub B hB
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hd : Disjoint B (Zblock L z) := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    exact haB ((hpar B (mem_mb.mp hB).1 hd).mpr hxB)
  have hBx : ∃ B ∈ mb L, x ∈ B ∧ a ∉ B := by
    have hna : ¬ Arrow L x a := fun h => hxn.1 (claim_5_12 L hL a x haZ h)
    have hnp : a ∉ point L x := by
      intro h
      have h' := mem_point_comm hL.clutter hL.binary hxG h
      have hxa : x ∈ Zblock L a := Finset.mem_union_left _ h'
      exact hxn.1 ((zblock_spec L hL a haZ).2.1 hxa)
    have h' : ¬ ∀ B ∈ mb L, x ∈ B → a ∈ B := fun h => hna ⟨hxG, haG, h, hnp⟩
    push Not at h'
    exact h'
  obtain ⟨Bx, hBxmb, hxBx, haBx⟩ := hBx
  have hZBx := hmbZ Bx hBxmb hxBx haBx
  have hxa : x ≠ a := fun h => hxn.1 (h ▸ haZ)
  have hne : (blocker L).Nonempty := blocker_nonempty hL.clutter hL.ne_single
  -- key parity
  have key : ∀ x1 ∈ Zblock L z, ∀ B ∈ blocker L,
      (B \ {x, x1, a}).card % 2 = tau L % 2 := by
    intro x1 hx1Zi
    have hxx1 : x ≠ x1 := fun h => hxZi (h ▸ hx1Zi)
    have hx1a : x1 ≠ a := fun h => haZi (h ▸ hx1Zi)
    set w : α → ℕ := fun u => if u = x then 0 else if u = x1 ∨ u = a then 2 else 1 with hw
    have hsum : ∀ B : Finset α, ∑ u ∈ B, w u + (if x ∈ B then 1 else 0) =
        B.card + (if x1 ∈ B then 1 else 0) + (if a ∈ B then 1 else 0) :=
      fun B => c518_sum B x x1 a hxx1 hxa hx1a
    have hge : ∀ B ∈ blocker L, tau L ≤ ∑ u ∈ B, w u := by
      intro B hB
      have hs := hsum B
      have hc := tau_le_card hB
      by_cases hxB : x ∈ B
      · by_cases hcard : B.card = tau L
        · by_cases haB : a ∈ B
          · simp only [hxB, haB, if_true] at hs
            split_ifs at hs <;> omega
          · have hx1B : x1 ∈ B := hmbZ B (mem_mb.mpr ⟨hB, hcard⟩) hxB haB hx1Zi
            simp only [hxB, haB, hx1B, if_true, if_false] at hs
            omega
        · simp only [hxB, if_true] at hs
          split_ifs at hs <;> omega
      · simp only [hxB, if_false] at hs
        split_ifs at hs <;> omega
    have hwBx : ∑ u ∈ Bx, w u = tau L := by
      have hs := hsum Bx
      have hc := (mem_mb.mp hBxmb).2
      simp only [hxBx, haBx, hZBx hx1Zi, if_true, if_false] at hs
      omega
    have htw : tauW L w = tau L := by
      apply le_antisymm
      · rw [← hwBx]; exact tauW_le w (mem_mb.mp hBxmb).1
      · obtain ⟨B, hB, hBeq⟩ := exists_tauW w hne
        rw [← hBeq]
        exact hge B hB
    have hcw : CritW L w := by
      intro u hu _
      rw [htw]
      by_cases huZ : u ∈ Zblock L z
      · exact ⟨Bx, (mem_mb.mp hBxmb).1, hZBx huZ, hwBx⟩
      · have hu1 : u ∈ ground L1 := by rw [hground]; exact Finset.mem_sdiff.mpr ⟨hu, huZ⟩
        obtain ⟨B, hB, huB⟩ := exists_mb_of_critical hcrit hu1
        obtain ⟨hBmb, hd⟩ := c518_mb_contr htau hB
        refine ⟨B, (mem_mb.mp hBmb).1, huB, ?_⟩
        have hx1B : x1 ∉ B := fun h => Finset.disjoint_left.mp hd h hx1Zi
        have hiff := hpar B (mem_mb.mp hBmb).1 hd
        have hs := hsum B
        have hc := (mem_mb.mp hBmb).2
        by_cases hxB : x ∈ B
        · simp only [hxB, hiff.mpr hxB, hx1B, if_true, if_false] at hs
          omega
        · have haB : a ∉ B := fun h => hxB (hiff.mp h)
          simp only [hxB, haB, hx1B, if_false] at hs
          omega
    have hx1G : x1 ∈ ground L := c518_Zset_sub L (hsub hx1Zi)
    have hsumG : (ground L).card < ∑ u ∈ ground L, w u := by
      have hs := hsum (ground L)
      simp only [hxG, hx1G, haG, if_true] at hs
      omega
    have hp := hL.ground_max w htw hcw hsumG
    have hpar2 := parity_of_packsW hL.binary hp hcw
    intro B hB
    have h := hpar2 B hB
    rw [htw] at h
    rw [← h]
    congr 2
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, hw]
    by_cases h1 : u = x
    · simp [h1]
    · by_cases h2 : u = x1
      · simp [h2, hxx1.symm]
      · by_cases h3 : u = a
        · simp [h3, hxa.symm, hx1a.symm]
        · simp [h1, h2, h3]
  -- final contradiction: z and y parallel
  have hyG : y ∈ ground L := c518_Zset_sub L hyZ
  have hyp : y ∈ point L z := by
    refine (mem_point_iff hL.clutter hL.binary hzG).mpr ⟨hyG, fun B hB => ?_⟩
    have hxz : x ≠ z := fun h => hxZi (h ▸ hzZi)
    have hxy : x ≠ y := fun h => hxZi (h ▸ hyZi)
    have haz : a ≠ z := fun h => haZi (h ▸ hzZi)
    have hay : a ≠ y := fun h => haZi (h ▸ hyZi)
    exact c518_iff B x a z y hxz hxy haz hay ((key z hzZi B hB).trans (key y hyZi B hB).symm)
  exact Finset.disjoint_left.mp hdisj hyp (mem_point_self L y)

end SeymourMFMC.Binary

open SeymourMFMC.Binary in
theorem solution {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (Zi : Finset α) (hZi : Zi ∈ Zblocks L) :
    ground (contraction L Zi) = ground L \ Zi ∧ tau (contraction L Zi) = tau L ∧
      IsClutter (contraction L Zi) ∧ IsBinary (contraction L Zi) ∧
      IsMengerian (contraction L Zi) ∧ IsCritical (contraction L Zi) ∧
      ∀ x, IsInitial (contraction L Zi) x → x ∈ Zset L ∪ Ublock L Zi := by
  exact SeymourMFMC.Binary.solution_inner L hL Zi hZi
