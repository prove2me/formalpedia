-- Prove2me | solution 1 for SPGT.S10.lemma_10_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:50:27.928229+00:00
-- url     : https://prove2.me/submissions/544954a5-495e-4b0b-872b-7ffbcf7f8c7f

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_28.hex_d7.Def_SPGT_S10
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Theorems.hex_54.hex_44.Thm_SPGT_S10_lemma_7_3
import Theorems.hex_9d.hex_45.Thm_SPGT_S10_lemma_7_4
import Theorems.hex_7a.hex_5e.Thm_SPGT_S10_lemma_10_3
import Theorems.hex_4b.hex_3a.Thm_SPGT_Tools_lemma_4_2
import Theorems.hex_d6.hex_66.Thm_SPGT_Tools_prism_parity

set_option autoImplicit false

open StrongPerfectGraph.Main SPGT SPGT.S10 SPGT.RR

namespace SPGT.S10c5
variable {V : Type*}

theorem fin3_third : ∀ (i j : Fin 3), i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ m, m = i ∨ m = j ∨ m = k := by
  decide

theorem fin3_meet : ∀ (i j i' j' : Fin 3), i ≠ j → i' ≠ j' → i' = i ∨ i' = j ∨ j' = i ∨ j' = j := by
  decide

theorem getD_mem {l : List V} {t : ℕ} (d : V) (h : t < l.length) : l.getD t d ∈ l := by
  rw [getD_eq_getElem' d h]; exact List.getElem_mem h

theorem getD_inj {l : List V} (hnd : l.Nodup) {s t : ℕ} (d : V) (hs : s < l.length)
    (ht : t < l.length) (h : l.getD s d = l.getD t d) : s = t := by
  rw [getD_eq_getElem' d hs, getD_eq_getElem' d ht] at h
  exact hnd.getElem_inj_iff.mp h

theorem getD_zero_of_head {l : List V} {x : V} (h : l.head? = some x) (d : V) : l.getD 0 d = x := by
  cases l with
  | nil => simp at h
  | cons y l => simpa using h

theorem getD_last_of_getLast {l : List V} {x : V} (h : l.getLast? = some x) (d : V) :
    l.getD (l.length - 1) d = x := by
  have hne : l ≠ [] := by rintro rfl; simp at h
  have hp : 0 < l.length := List.length_pos_iff.mpr hne
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
  rw [getD_eq_getElem' d (by omega)]
  exact Option.some_inj.mp h

theorem mem_iff_getD {l : List V} {x : V} (d : V) : x ∈ l ↔ ∃ t, t < l.length ∧ l.getD t d = x := by
  constructor
  · intro hx
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
    exact ⟨t, ht, getD_eq_getElem' d ht⟩
  · rintro ⟨t, ht, rfl⟩; exact getD_mem d ht

theorem pr_adj {G : SimpleGraph V} {R : Fin 3 → List V} {a b : Fin 3 → V} (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i)) {i j : Fin 3}
    (hij : i ≠ j) {x y : V} (hx : x ∈ R i) (hy : y ∈ R j) :
    G.Adj x y ↔ (x = a i ∧ y = a j) ∨ (x = b i ∧ y = b j) := by
  rw [hR.2.2 i j hij x hx y hy, ha i, ha j, hb i, hb j]
  simp only [Option.some.injEq]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all

theorem isInducedPath_rev {G : SimpleGraph V} {P : List V} (h : IsInducedPath G P) :
    IsInducedPath G P.reverse := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j
  have hi := i.2; have hj := j.2
  simp only [List.length_reverse] at hi hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hadj ⟨P.length - 1 - i, by omega⟩ ⟨P.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]; omega

theorem prism_rev {G : SimpleGraph V} {R : Fin 3 → List V} (hR : IsPrism G R) :
    IsPrism G (revP R) := by
  refine ⟨fun i => ⟨isInducedPath_rev (hR.1 i).1, by simpa [revP] using (hR.1 i).2⟩,
    fun i j hij x hx => ?_, fun i j hij x hx y hy => ?_⟩
  · simp only [revP, List.mem_reverse] at hx ⊢
    exact hR.2.1 i j hij x hx
  · simp only [revP, List.mem_reverse, List.head?_reverse, List.getLast?_reverse] at hx hy ⊢
    rw [hR.2.2 i j hij x hx y hy]; tauto

theorem pverts_rev {R : Fin 3 → List V} {v : V} : v ∈ pverts (revP R) ↔ v ∈ pverts R := by
  simp [pverts, revP]

theorem major_swap {G : SimpleGraph V} {a b : Fin 3 → V} {y : V} :
    IsMajor G b a y ↔ IsMajor G a b y := by
  unfold IsMajor Saturates; exact And.comm


theorem fin3_two : ∀ (i j l m : Fin 3), i ≠ j → i ≠ l → j ≠ l → m ≠ l → m = i ∨ m = j := by
  decide

theorem ip_drop {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) {s : ℕ}
    (hs : s < l.length) : IsInducedPath G (l.drop s) := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨?_, hnd.sublist (List.drop_sublist _ _), ?_⟩
  · intro h; have := congrArg List.length h; simp at this; omega
  · intro i j
    have hi := i.2; have hj := j.2
    simp only [List.length_drop] at hi hj
    simp only [List.get_eq_getElem, List.getElem_drop]
    have := hadj ⟨s + i, by omega⟩ ⟨s + j, by omega⟩
    simp only [List.get_eq_getElem] at this
    rw [this]; omega

theorem ip_append {G : SimpleGraph V} {l1 l2 : List V} (h1 : IsInducedPath G l1)
    (h2 : IsInducedPath G l2) (hd : ∀ x ∈ l1, x ∉ l2)
    (hc : ∀ x ∈ l1, ∀ y ∈ l2, (G.Adj x y ↔ (l1.getLast? = some x ∧ l2.head? = some y))) :
    IsInducedPath G (l1 ++ l2) := by
  obtain ⟨n1, d1, a1⟩ := h1
  obtain ⟨n2, d2, a2⟩ := h2
  have p1 : 0 < l1.length := List.length_pos_iff.mpr n1
  refine ⟨by simp [n1], List.nodup_append.mpr ⟨d1, d2, fun x hx y hy hxy => hd x hx (hxy ▸ hy)⟩, ?_⟩
  intro ⟨i, hi⟩ ⟨j, hj⟩
  simp only [List.length_append] at hi hj
  simp only [List.get_eq_getElem]
  have last_iff : ∀ t (ht : t < l1.length), l1.getLast? = some l1[t] ↔ t = l1.length - 1 := by
    intro t ht
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some_inj]
    exact ⟨fun h => (d1.getElem_inj_iff.mp h).symm, fun h => by subst h; rfl⟩
  have head_iff : ∀ t (ht : t < l2.length), l2.head? = some l2[t] ↔ t = 0 := by
    intro t ht
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some_inj]
    exact ⟨fun h => (d2.getElem_inj_iff.mp h).symm, fun h => by subst h; rfl⟩
  by_cases ci : i < l1.length <;> by_cases cj : j < l1.length
  · rw [List.getElem_append_left ci, List.getElem_append_left cj]
    have := a1 ⟨i, ci⟩ ⟨j, cj⟩
    simp only [List.get_eq_getElem] at this
    exact this
  · rw [List.getElem_append_left ci, List.getElem_append_right (by omega)]
    rw [hc _ (List.getElem_mem _) _ (List.getElem_mem _), last_iff i ci, head_iff _ (by omega)]
    omega
  · rw [List.getElem_append_right (by omega), List.getElem_append_left cj, G.adj_comm]
    rw [hc _ (List.getElem_mem _) _ (List.getElem_mem _), last_iff j cj, head_iff _ (by omega)]
    omega
  · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    have := a2 ⟨i - l1.length, by omega⟩ ⟨j - l1.length, by omega⟩
    simp only [List.get_eq_getElem] at this
    rw [this]
    omega

theorem prism_replace {G : SimpleGraph V} {R : Fin 3 → List V} {a b : Fin 3 → V}
    (hR : IsPrism G R) (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (l : Fin 3) (P : List V) (a' : V) (hP : IsInducedPath G P) (hP2 : 2 ≤ P.length)
    (hPa : P.head? = some a') (hPb : P.getLast? = some (b l))
    (hPd : ∀ x ∈ P, ∀ j, j ≠ l → x ∉ R j)
    (hPc : ∀ x ∈ P, ∀ j, j ≠ l → ∀ y ∈ R j,
      (G.Adj x y ↔ (x = a' ∧ y = a j) ∨ (x = b l ∧ y = b j))) :
    IsPrism G (Function.update R l P) := by
  refine ⟨fun i => ?_, fun i j hij x hx => ?_, fun i j hij x hx y hy => ?_⟩
  · by_cases hi : i = l
    · rw [hi, Function.update_self]; exact ⟨hP, hP2⟩
    · rw [Function.update_of_ne hi]; exact hR.1 i
  · by_cases hi : i = l
    · rw [hi, Function.update_self] at hx
      rw [Function.update_of_ne (by rw [← hi]; exact Ne.symm hij)]
      exact hPd x hx j (by rw [← hi]; exact Ne.symm hij)
    · by_cases hj : j = l
      · rw [Function.update_of_ne hi] at hx
        rw [hj, Function.update_self]
        intro hxP; exact hPd x hxP i hi hx
      · rw [Function.update_of_ne hi] at hx; rw [Function.update_of_ne hj]
        exact hR.2.1 i j hij x hx
  · by_cases hi : i = l
    · have hjl : j ≠ l := by rw [← hi]; exact Ne.symm hij
      rw [hi, Function.update_self] at hx ⊢
      rw [Function.update_of_ne hjl] at hy ⊢
      rw [hPc x hx j hjl y hy, hPa, hPb, ha j, hb j]
      simp only [Option.some.injEq]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨h1.symm, h2.symm⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨h1.symm, h2.symm⟩
    · by_cases hj : j = l
      · rw [hj, Function.update_self] at hy ⊢
        rw [Function.update_of_ne hi] at hx ⊢
        rw [G.adj_comm, hPc y hy i hi x hx, hPa, hPb, ha i, hb i]
        simp only [Option.some.injEq]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inl ⟨h2.symm, h1.symm⟩
          · exact Or.inr ⟨h2.symm, h1.symm⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inl ⟨h2.symm, h1.symm⟩
          · exact Or.inr ⟨h2.symm, h1.symm⟩
      · rw [Function.update_of_ne hi] at hx ⊢; rw [Function.update_of_ne hj] at hy ⊢
        exact hR.2.2 i j hij x hx y hy

theorem exch [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (heven : ∀ i, Even ((R i).length - 1)) (l : Fin 3) (f : List V) (hf : IsInducedPath G f)
    (hfK : ∀ v ∈ f, v ∉ pverts R) (hout : Out4At G R a l f) :
    ∃ (R' : Fin 3 → List V) (f1 : V), f.head? = some f1 ∧ IsPrism G R' ∧
      (∀ i, (R' i).head? = some (Function.update a l f1 i)) ∧
      (∀ i, (R' i).getLast? = some (b i)) ∧
      (∀ i, Even ((R' i).length - 1)) ∧ (∀ v ∈ pverts R', v ∈ pverts R ∨ v ∈ f) ∧
      (∀ y, IsMajor G a b y → IsMajor G (Function.update a l f1) b y) := by
  obtain ⟨i, j, hij, hil, hjl, hhead, ⟨v, k, hv, hk, hka, hvk⟩, hedges⟩ := hout
  have hfne : f ≠ [] := hf.1
  obtain ⟨f1, hf1⟩ : ∃ f1, f.head? = some f1 := ⟨f.head hfne, List.head?_eq_some_head hfne⟩
  have hlong : ∀ m, 3 ≤ (R m).length := fun m => by
    have := (hR.1 m).2; obtain ⟨r, hr⟩ := heven m; omega
  have hn := hlong l
  obtain ⟨tk, htk, hgk⟩ := (mem_iff_getD (a l)).mp hk
  have hr0 := getD_zero_of_head (ha l) (a l)
  have hrl := getD_last_of_getLast (hb l) (a l)
  have hinj : ∀ s t, s < (R l).length → t < (R l).length →
      (R l).getD s (a l) = (R l).getD t (a l) → s = t :=
    fun s t hs ht h => getD_inj (hR.1 l).1.2.1 (a l) hs ht h
  have htk0 : tk ≠ 0 := by rintro rfl; exact hka (hgk.symm.trans hr0)
  obtain ⟨s, hs1, hs2, hsadj, hsmax⟩ := exists_max (P := fun t => G.Adj v ((R l).getD t (a l)))
    (i := 1) (j := (R l).length - 1) ⟨tk, by omega, by omega, by rw [hgk]; exact hvk⟩
  have hsmem : ∀ x, x ∈ (R l).drop s ↔ ∃ t, s ≤ t ∧ t < (R l).length ∧ (R l).getD t (a l) = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
      simp only [List.length_drop] at ht
      refine ⟨s + t, by omega, by omega, ?_⟩
      rw [List.getElem_drop, getD_eq_getElem' _ (by omega)]
    · rintro ⟨t, h1, h2, rfl⟩
      rw [getD_eq_getElem' _ h2]
      have : (R l)[t] = ((R l).drop s)[t - s]'(by simp; omega) := by
        rw [List.getElem_drop]; congr 1; omega
      rw [this]; exact List.getElem_mem _
  have hsegR : ∀ x ∈ (R l).drop s, x ∈ R l := fun x hx => List.mem_of_mem_drop hx
  have hsegIP := ip_drop (hR.1 l).1 (s := s) (by omega)
  have hseg_head : ((R l).drop s).head? = some ((R l).getD s (a l)) := by
    rw [List.head?_drop, List.getElem?_eq_getElem (by omega), getD_eq_getElem' _ (by omega)]
  have hseg_last : ((R l).drop s).getLast? = some (b l) := by
    rw [List.getLast?_drop, if_neg (by omega), hb l]
  have hseg_len : 1 ≤ ((R l).drop s).length := by simp; omega
  have hsega : ∀ x ∈ (R l).drop s, x ≠ a l := by
    intro x hx hxa
    obtain ⟨t, h1, h2, rfl⟩ := (hsmem x).mp hx
    have := hinj t 0 h2 (by omega) (hxa.trans hr0.symm); omega
  have hpv : ∀ m, ∀ x ∈ R m, x ∈ pverts R := fun m x hx => ⟨m, hx⟩
  have hfR : ∀ x ∈ f, ∀ m, x ∉ R m := fun x hx m hxm => hfK x hx (hpv m x hxm)
  have hf1f : f1 ∈ f := List.mem_of_mem_head? hf1
  have hvf : v ∈ f := List.mem_of_getLast? hv
  -- the new path
  have hPIP : IsInducedPath G (f ++ (R l).drop s) := by
    refine ip_append hf hsegIP (fun x hx hx' => hfR x hx l (hsegR x hx')) ?_
    intro x hx y hy
    obtain ⟨t, h1, h2, rfl⟩ := (hsmem y).mp hy
    rw [hseg_head]
    constructor
    · intro hadj
      rcases hedges x hx _ (hpv l _ (hsegR _ hy)) (hsega _ hy) hadj with ⟨_, hh⟩ | ⟨hl, _⟩
      · exfalso
        rcases hh with hh | hh
        · exact hR.2.1 l i (Ne.symm hil) _ (hsegR _ hy) (by rw [hh]; exact List.mem_of_mem_head? (ha i))
        · exact hR.2.1 l j (Ne.symm hjl) _ (hsegR _ hy) (by rw [hh]; exact List.mem_of_mem_head? (ha j))
      · have hxv : x = v := Option.some_inj.mp (hl.symm.trans hv)
        rw [hxv] at hadj
        have hts : t ≤ s := by
          by_contra hlt
          exact hsmax t (by omega) (by omega) hadj
        refine ⟨hl, ?_⟩
        rw [show t = s by omega]
    · rintro ⟨hl, he⟩
      have hxv : x = v := Option.some_inj.mp (hl.symm.trans hv)
      rw [hxv, ← Option.some_inj.mp he]
      exact hsadj
  have hP2 : 2 ≤ (f ++ (R l).drop s).length := by
    have : 1 ≤ f.length := List.length_pos_iff.mpr hfne
    simp only [List.length_append]; omega
  have hPa : (f ++ (R l).drop s).head? = some f1 := by
    rw [List.head?_append, hf1]; rfl
  have hPb : (f ++ (R l).drop s).getLast? = some (b l) := by
    rw [List.getLast?_append, hseg_last]; rfl
  have hPd : ∀ x ∈ f ++ (R l).drop s, ∀ m, m ≠ l → x ∉ R m := by
    intro x hx m hm
    rcases List.mem_append.mp hx with hx | hx
    · exact hfR x hx m
    · exact hR.2.1 l m (Ne.symm hm) x (hsegR x hx)
  have hPc : ∀ x ∈ f ++ (R l).drop s, ∀ m, m ≠ l → ∀ y ∈ R m,
      (G.Adj x y ↔ (x = f1 ∧ y = a m) ∨ (x = b l ∧ y = b m)) := by
    intro x hx m hm y hy
    have hbl : b l ∈ pverts R := hpv l _ (List.mem_of_getLast? (hb l))
    rcases List.mem_append.mp hx with hx | hx
    · have hxb : x ≠ b l := fun h => hfK x hx (h ▸ hbl)
      have hyal : y ≠ a l := fun h => hR.2.1 m l hm y hy (by rw [h]; exact List.mem_of_mem_head? (ha l))
      constructor
      · intro hadj
        rcases hedges x hx y (hpv m y hy) hyal hadj with ⟨hh, hy'⟩ | ⟨_, hyl⟩
        · have hx1 : x = f1 := Option.some_inj.mp (hh.symm.trans hf1)
          left; refine ⟨hx1, ?_⟩
          rcases hy' with hy' | hy'
          · by_cases him : i = m
            · rw [hy', him]
            · exact absurd (by rw [hy']; exact List.mem_of_mem_head? (ha i)) (hR.2.1 m i (Ne.symm him) y hy)
          · by_cases hjm : j = m
            · rw [hy', hjm]
            · exact absurd (by rw [hy']; exact List.mem_of_mem_head? (ha j)) (hR.2.1 m j (Ne.symm hjm) y hy)
        · exact absurd hyl (hR.2.1 m l hm y hy)
      · rintro (⟨hx1, hya⟩ | ⟨hxb', _⟩)
        · rw [hx1, hya]
          rcases fin3_two i j l m hij hil hjl hm with h | h
          · rw [h]; exact (hhead f1 hf1).1
          · rw [h]; exact (hhead f1 hf1).2
        · exact absurd hxb' hxb
    · have hxa := hsega x hx
      have hxf : x ≠ f1 := fun h => hfK f1 hf1f (h ▸ hpv l x (hsegR x hx))
      rw [pr_adj hR ha hb (Ne.symm hm) (hsegR x hx) hy]
      constructor
      · rintro (⟨h1, _⟩ | h)
        · exact absurd h1 hxa
        · exact Or.inr h
      · rintro (⟨h1, _⟩ | h)
        · exact absurd h1 hxf
        · exact Or.inr h
  have hR' := prism_replace hR ha hb l _ f1 hPIP hP2 hPa hPb hPd hPc
  refine ⟨Function.update R l (f ++ (R l).drop s), f1, hf1, hR', fun m => ?_, fun m => ?_,
    fun m => ?_, fun x hx => ?_, fun y hy => ?_⟩
  · by_cases hm : m = l
    · rw [hm, Function.update_self, Function.update_self]; exact hPa
    · rw [Function.update_of_ne hm, Function.update_of_ne hm]; exact ha m
  · by_cases hm : m = l
    · rw [hm, Function.update_self]; exact hPb
    · rw [Function.update_of_ne hm]; exact hb m
  · have hev : Even ((Function.update R l (f ++ (R l).drop s) i).length - 1) := by
      rw [Function.update_of_ne hil]; exact heven i
    exact (SPGT.Tools.prism_parity G hG _ hR' m i).mpr hev
  · obtain ⟨m, hxm⟩ := hx
    by_cases hm : m = l
    · rw [hm, Function.update_self] at hxm
      rcases List.mem_append.mp hxm with h | h
      · exact Or.inr h
      · exact Or.inl ⟨l, hsegR x h⟩
    · rw [Function.update_of_ne hm] at hxm; exact Or.inl ⟨m, hxm⟩
  · refine ⟨?_, hy.2⟩
    obtain ⟨j', k', hjk, h1, h2⟩ := SPGT.S10.lemma_7_4 G hG R a b hR ha hb
      (fun m => ⟨heven m, hlong m⟩) l _ f1 hPa hPb hR' y hy
    exact ⟨j', k', hjk, h1, h2⟩


def Cand (G : SimpleGraph V) (R : Fin 3 → List V) (a b : Fin 3 → V) (Y : Set V) : Prop :=
  IsPrism G R ∧ (∀ i, (R i).head? = some (a i)) ∧ (∀ i, (R i).getLast? = some (b i)) ∧
  (∀ i, Even ((R i).length - 1)) ∧ Y.Nonempty ∧ IsConnectedSet Gᶜ Y ∧
  (∀ v ∈ pverts R, v ∉ Y) ∧ ∀ y ∈ Y, IsMajor G a b y

open Classical in
noncomputable def cnt (G : SimpleGraph V) (a b : Fin 3 → V) (Y : Set V) : ℕ :=
  (Finset.univ.filter fun m => IsCompleteTo G (a m) Y).card +
  (Finset.univ.filter fun m => IsCompleteTo G (b m) Y).card

noncomputable def sz (Y : Set V) : ℕ := Y.ncard

noncomputable def key [Fintype V] (G : SimpleGraph V) (a b : Fin 3 → V) (Y : Set V) : ℕ :=
  cnt G a b Y * (Fintype.card V + 1) + (Fintype.card V - sz Y)

theorem cnt_mono {G : SimpleGraph V} {a b : Fin 3 → V} {Y Y' : Set V} (h : Y ⊆ Y') :
    cnt G a b Y' ≤ cnt G a b Y := by
  unfold cnt
  apply add_le_add <;> apply Finset.card_le_card <;> intro m <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;> exact fun hc x hx => hc x (h hx)

theorem cnt_lt_a {G : SimpleGraph V} {a a' b : Fin 3 → V} {Y : Set V} {l : Fin 3}
    (hl : IsCompleteTo G (a l) Y) (hl' : ¬ IsCompleteTo G (a' l) Y)
    (hm : ∀ m, m ≠ l → a' m = a m) : cnt G a' b Y < cnt G a b Y := by
  classical
  unfold cnt
  have hsub : (Finset.univ.filter fun m => IsCompleteTo G (a' m) Y) ⊆
      (Finset.univ.filter fun m => IsCompleteTo G (a m) Y).erase l := by
    intro m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    intro hc
    by_cases h : m = l
    · rw [h] at hc; exact absurd hc hl'
    · exact ⟨h, by rw [← hm m h]; exact hc⟩
  have h2 := Finset.card_le_card hsub
  have hmem : l ∈ (Finset.univ.filter fun m => IsCompleteTo G (a m) Y) := by simp [hl]
  rw [Finset.card_erase_of_mem hmem] at h2
  have h3 := Finset.card_pos.mpr ⟨l, hmem⟩
  omega

theorem cnt_swap {G : SimpleGraph V} {a b : Fin 3 → V} {Y : Set V} :
    cnt G a b Y = cnt G b a Y := by
  unfold cnt; omega

theorem sz_insert [Finite V] {Y : Set V} {v : V} (hv : v ∉ Y) : sz (insert v Y) = sz Y + 1 := by
  unfold sz; exact Set.ncard_insert_of_notMem hv

theorem sz_le [Fintype V] (Y : Set V) : sz Y ≤ Fintype.card V := by
  unfold sz
  have := Set.ncard_le_ncard (Set.subset_univ Y)
  rwa [Set.ncard_univ, Nat.card_eq_fintype_card] at this

theorem insert_conn {H : SimpleGraph V} {Y : Set V} (hY : IsConnectedSet H Y) {v y0 : V}
    (hy0 : y0 ∈ Y) (hadj : H.Adj v y0) : IsConnectedSet H (insert v Y) := by
  let f : H.induce Y →g H.induce (insert v Y) :=
    ⟨fun x => ⟨x.1, Set.mem_insert_of_mem _ x.2⟩, fun h => h⟩
  have hv : v ∈ insert v Y := Set.mem_insert _ _
  have rY : ∀ y (hy : y ∈ Y),
      (H.induce (insert v Y)).Reachable ⟨v, hv⟩ ⟨y, Set.mem_insert_of_mem _ hy⟩ := by
    intro y hy
    have e : (H.induce (insert v Y)).Adj ⟨v, hv⟩ ⟨y0, Set.mem_insert_of_mem _ hy0⟩ := hadj
    exact e.reachable.trans ((hY y0 hy0 y hy).map f)
  intro u hu w hw
  rcases hu with rfl | hu <;> rcases hw with rfl | hw
  · exact SimpleGraph.Reachable.refl _
  · exact rY w hw
  · exact (rY u hu).symm
  · exact (hY u hu w hw).map f

theorem reach_closed {H : SimpleGraph V} {D : Set V} {P : V → Prop}
    (hstep : ∀ u w, u ∈ D → w ∈ D → P u → H.Adj u w → P w) (hD : IsConnectedSet H D)
    {u w : V} (hu : u ∈ D) (hw : w ∈ D) (hp : P u) : P w := by
  have hr := hD u hu w hw
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  suffices h : ∀ x : D, Relation.ReflTransGen (H.induce D).Adj ⟨u, hu⟩ x → P x.1 from
    h ⟨w, hw⟩ hr
  intro x hx
  induction hx with
  | refl => exact hp
  | tail _ hbc ih => exact hstep _ _ (Subtype.prop _) (Subtype.prop _) ih hbc

theorem seg_conn {G : SimpleGraph V} {q : ℕ → V} {ℓ s0 : ℕ}
    (hq : ∀ t, s0 < t → t < ℓ → G.Adj (q t) (q (t + 1))) :
    IsConnectedSet G {x | ∃ t, s0 < t ∧ t ≤ ℓ ∧ q t = x} := by
  have mem : ∀ t, s0 < t → t ≤ ℓ → q t ∈ {x | ∃ t, s0 < t ∧ t ≤ ℓ ∧ q t = x} :=
    fun t h1 h2 => ⟨t, h1, h2, rfl⟩
  have key : ∀ t t' (h1 : s0 < t) (h2 : t ≤ t') (h3 : t' ≤ ℓ),
      (G.induce {x | ∃ t, s0 < t ∧ t ≤ ℓ ∧ q t = x}).Reachable
        ⟨q t, mem t h1 (by omega)⟩ ⟨q t', mem t' (by omega) h3⟩ := by
    intro t t' h1 h2 h3
    induction t', h2 using Nat.le_induction with
    | base => exact SimpleGraph.Reachable.refl _
    | succ n hn ih =>
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      exact hq n (by omega) (by omega)
  intro u hu w hw
  obtain ⟨t, h1, h2, rfl⟩ := hu
  obtain ⟨t', h1', h2', rfl⟩ := hw
  rcases le_total t t' with h | h
  · exact key t t' h1 h h2'
  · exact (key t' t h1' h h2).symm

theorem prism_facts {G : SimpleGraph V} {R : Fin 3 → List V} {a b : Fin 3 → V}
    (hR : IsPrism G R) (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (hlong : ∀ i, 3 ≤ (R i).length) :
    (∀ m, a m ∈ R m) ∧ (∀ m, b m ∈ R m) ∧ (∀ m m', a m ≠ b m') ∧
    (∀ m m', m ≠ m' → a m ≠ a m') ∧ (∀ m m', m ≠ m' → b m ≠ b m') := by
  have haR : ∀ m, a m ∈ R m := fun m => List.mem_of_mem_head? (ha m)
  have hbR : ∀ m, b m ∈ R m := fun m => List.mem_of_getLast? (hb m)
  refine ⟨haR, hbR, fun m m' h => ?_, fun m m' hm h => ?_, fun m m' hm h => ?_⟩
  · by_cases hmm : m = m'
    · rw [← hmm] at h
      have := getD_inj (hR.1 m).1.2.1 (a m) (s := 0) (t := (R m).length - 1)
        (by have := hlong m; omega) (by have := hlong m; omega)
        ((getD_zero_of_head (ha m) (a m)).trans (h.trans (getD_last_of_getLast (hb m) (a m)).symm))
      have := hlong m; omega
    · exact hR.2.1 m m' hmm (a m) (haR m) (by rw [h]; exact hbR m')
  · exact hR.2.1 m m' hm (a m) (haR m) (by rw [h]; exact haR m')
  · exact hR.2.1 m m' hm (b m) (hbR m) (by rw [h]; exact hbR m')

theorem core105 [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (hnd : ¬ AppearsK4Nondegenerate G) (R : Fin 3 → List V) (a b : Fin 3 → V) (Y : Set V)
    (hC : Cand G R a b Y)
    (hopt : ∀ R' a' b' Y', Cand G R' a' b' Y' → key G a b Y ≤ key G a' b' Y') :
    AdmitsBalancedSkewPartition G := by
  classical
  obtain ⟨hR, ha, hb, heven, hYne, hY, hYK, hsat⟩ := hC
  have hlong : ∀ m, 3 ≤ (R m).length := fun m => by
    have := (hR.1 m).2; obtain ⟨r, hr⟩ := heven m; omega
  obtain ⟨haR, hbR, habne, hane, hbne⟩ := prism_facts hR ha hb hlong
  have hpv : ∀ m, ∀ x ∈ R m, x ∈ pverts R := fun m x hx => ⟨m, hx⟩
  have haY : ∀ m, a m ∉ Y := fun m => hYK _ (hpv m _ (haR m))
  have hsatX := SPGT.S10.lemma_7_3 G hG R a b hR ha hb Y hY hYK hlong hsat
  obtain ⟨⟨i1, j1, hij1, hi1, hj1⟩, ⟨i2, j2, hij2, hi2, hj2⟩⟩ := hsatX
  have hi1' : IsCompleteTo G (a i1) Y := hi1
  have hj1' : IsCompleteTo G (a j1) Y := hj1
  have hi2' : IsCompleteTo G (b i2) Y := hi2
  have hj2' : IsCompleteTo G (b j2) Y := hj2
  obtain ⟨l, hal, hbl⟩ : ∃ l, IsCompleteTo G (a l) Y ∧ IsCompleteTo G (b l) Y := by
    rcases fin3_meet i1 j1 i2 j2 hij1 hij2 with h | h | h | h
    · exact ⟨i2, by rw [h]; exact hi1', hi2'⟩
    · exact ⟨i2, by rw [h]; exact hj1', hi2'⟩
    · exact ⟨j2, by rw [h]; exact hi1', hj2'⟩
    · exact ⟨j2, by rw [h]; exact hj1', hj2'⟩
  obtain ⟨jx, hjxl, hajx⟩ : ∃ j, j ≠ l ∧ IsCompleteTo G (a j) Y := by
    by_cases h : i1 = l
    · exact ⟨j1, fun h' => hij1 (h.trans h'.symm), hj1'⟩
    · exact ⟨i1, h, hi1'⟩
  obtain ⟨B, hB⟩ : ∃ B : Set V, B = {x | (x ∉ pverts R ∧ IsCompleteTo G x Y) ∨ x = a l ∨
      x = b l ∨ x ∈ Y} := ⟨_, rfl⟩
  have hBm : ∀ x, x ∈ B ↔ (x ∉ pverts R ∧ IsCompleteTo G x Y) ∨ x = a l ∨ x = b l ∨ x ∈ Y :=
    fun x => by rw [hB]; rfl
  obtain ⟨W, hW⟩ : ∃ W : Set V, W = {x | x ∉ pverts R ∧ x ∉ B} := ⟨_, rfl⟩
  have hWm : ∀ x, x ∈ W ↔ x ∉ pverts R ∧ x ∉ B := fun x => by rw [hW]; rfl
  obtain ⟨Ri, hRi⟩ : ∃ Ri : Set V, Ri = {x | x ∈ R l ∧ x ≠ a l ∧ x ≠ b l} := ⟨_, rfl⟩
  have hRim : ∀ x, x ∈ Ri ↔ x ∈ R l ∧ x ≠ a l ∧ x ≠ b l := fun x => by rw [hRi]; rfl
  obtain ⟨T, hT⟩ : ∃ T : Finset V, T = Finset.univ.filter (fun x => x ∈ Ri ∨ x ∈ W) := ⟨_, rfl⟩
  have hTm : ∀ x, x ∈ T ↔ x ∈ Ri ∨ x ∈ W := fun x => by rw [hT]; simp
  obtain ⟨L, hL⟩ : ∃ L : Set V, L = {x | (x ∈ Ri ∨ x ∈ W) ∧ ∃ x0 ∈ Ri,
      (Hgraph G T).Reachable x0 x} := ⟨_, rfl⟩
  have hLm : ∀ x, x ∈ L ↔ (x ∈ Ri ∨ x ∈ W) ∧ ∃ x0 ∈ Ri, (Hgraph G T).Reachable x0 x :=
    fun x => by rw [hL]; rfl
  have hYB : ∀ y ∈ Y, y ∈ B := fun y hy => (hBm y).mpr (Or.inr (Or.inr (Or.inr hy)))
  -- claim (1)
  have claim1 : ∀ F : Set V, IsConnectedSet G F → (∀ x ∈ F, x ∈ W) →
      (∃ x1 ∈ Ri, ∃ f ∈ F, G.Adj f x1) → (∃ m, m ≠ l ∧ ∃ x2 ∈ R m, ∃ f ∈ F, G.Adj f x2) →
      False := by
    intro F hF hFW ⟨x1, hx1, f0, hf0, hf0x1⟩ ⟨m, hml, x2, hx2, f2, hf2, hf2x2⟩
    have hFK : ∀ x ∈ F, x ∉ pverts R := fun x hx => ((hWm x).mp (hFW x hx)).1
    have hFB : ∀ x ∈ F, x ∉ B := fun x hx => ((hWm x).mp (hFW x hx)).2
    have hFY : ∀ x ∈ F, x ∉ Y := fun x hx h => hFB x hx (hYB x h)
    have hFX : ∀ x ∈ F, ¬ IsCompleteTo G x Y := fun x hx h =>
      hFB x hx ((hBm x).mpr (Or.inl ⟨hFK x hx, h⟩))
    have hmaj : ∀ x ∈ F, ¬ IsMajor G a b x := by
      intro x hx hxm
      have hnc := hFX x hx
      unfold IsCompleteTo at hnc
      push Not at hnc
      obtain ⟨y0, hy0, hny⟩ := hnc
      have hxy0 : x ≠ y0 := fun h => hFY x hx (h ▸ hy0)
      have hC' : Cand G R a b (insert x Y) := by
        refine ⟨hR, ha, hb, heven, ⟨x, Set.mem_insert _ _⟩,
          insert_conn hY hy0 ((SimpleGraph.compl_adj _ _ _).mpr ⟨hxy0, hny⟩),
          fun w hw hw' => ?_, fun y hy => ?_⟩
        · rcases hw' with hw' | hw'
          · rw [hw'] at hw; exact hFK x hx hw
          · exact hYK w hw hw'
        · rcases hy with hy | hy
          · rw [hy]; exact hxm
          · exact hsat y hy
      have h1 := hopt _ _ _ _ hC'
      have h2 : cnt G a b (insert x Y) ≤ cnt G a b Y := cnt_mono (Set.subset_insert _ _)
      have h3 : sz (insert x Y) = sz Y + 1 := sz_insert (hFY x hx)
      have h4 : sz (insert x Y) ≤ Fintype.card V := sz_le _
      unfold key at h1
      have h5 := Nat.mul_le_mul_right (Fintype.card V + 1) h2
      omega
    have hx1' := (hRim x1).mp hx1
    obtain ⟨f, hf, hfF, hout⟩ := SPGT.S10.lemma_10_3 G hG R a b hR ha hb hnd F hFK hF hmaj l x1
      ⟨hpv l x1 hx1'.1, f0, hf0, hf0x1⟩ hx1'.1 hx1'.2.1 hx1'.2.2 x2 ⟨hpv m x2 hx2, f2, hf2, hf2x2⟩
      (fun h => hR.2.1 m l hml x2 hx2 h)
    have hfK : ∀ v ∈ f, v ∉ pverts R := fun v hv => hFK v (hfF v hv)
    rcases hout with hout | hout
    · obtain ⟨R', f1, hf1, hR', ha', hb', hev', hpv', hmaj'⟩ :=
        exch G hG R a b hR ha hb heven l f hf hfK hout
      have hf1F : f1 ∈ F := hfF f1 (List.mem_of_mem_head? hf1)
      have hC' : Cand G R' (Function.update a l f1) b Y := by
        refine ⟨hR', ha', hb', hev', hYne, hY, fun w hw hwY => ?_, fun y hy => hmaj' y (hsat y hy)⟩
        rcases hpv' w hw with h | h
        · exact hYK w h hwY
        · exact hFY w (hfF w h) hwY
      have h1 := hopt _ _ _ _ hC'
      have h2 : cnt G (Function.update a l f1) b Y < cnt G a b Y :=
        cnt_lt_a hal (by rw [Function.update_self]; exact hFX f1 hf1F)
          (fun m hm => Function.update_of_ne hm _ _)
      unfold key at h1
      have h5 := Nat.mul_le_mul_right (Fintype.card V + 1) (Nat.succ_le_of_lt h2)
      rw [Nat.succ_mul] at h5
      have h6 := Nat.sub_le (Fintype.card V) (sz Y)
      omega
    · obtain ⟨R', f1, hf1, hR', ha', hb', hev', hpv', hmaj'⟩ :=
        exch G hG (revP R) b a (prism_rev hR) (fun m => by simp [revP, hb])
          (fun m => by simp [revP, ha]) (fun m => by simpa [revP] using heven m) l f hf
          (fun v hv h => hfK v hv (pverts_rev.mp h)) hout
      have hf1F : f1 ∈ F := hfF f1 (List.mem_of_mem_head? hf1)
      have hC' : Cand G R' (Function.update b l f1) a Y := by
        refine ⟨hR', ha', hb', hev', hYne, hY, fun w hw hwY => ?_,
          fun y hy => hmaj' y (major_swap.mpr (hsat y hy))⟩
        rcases hpv' w hw with h | h
        · exact hYK w (pverts_rev.mp h) hwY
        · exact hFY w (hfF w h) hwY
      have h1 := hopt _ _ _ _ hC'
      have h2 : cnt G (Function.update b l f1) a Y < cnt G b a Y :=
        cnt_lt_a hbl (by rw [Function.update_self]; exact hFX f1 hf1F)
          (fun m hm => Function.update_of_ne hm _ _)
      replace h2 : cnt G (Function.update b l f1) a Y < cnt G a b Y := by
        rw [cnt_swap (a := a) (b := b)]; exact h2
      unfold key at h1
      have h5 := Nat.mul_le_mul_right (Fintype.card V + 1) (Nat.succ_le_of_lt h2)
      rw [Nat.succ_mul] at h5
      have h6 := Nat.sub_le (Fintype.card V) (sz Y)
      omega
  -- no edges between L and the rest of A
  have noedge : ∀ u ∈ L, ∀ w, w ∉ B → w ∉ L → ¬ G.Adj u w := by
    intro u hu w hwB hwL huw
    obtain ⟨hu1, x0, hx0, hreach⟩ := (hLm u).mp hu
    have huT : u ∈ T := (hTm u).mpr hu1
    by_cases hwT : w ∈ Ri ∨ w ∈ W
    · exact hwL ((hLm w).mpr ⟨hwT, x0, hx0,
        hreach.trans (SimpleGraph.Adj.reachable ⟨huw, huT, (hTm w).mpr hwT⟩)⟩)
    · push Not at hwT
      have hwK : w ∈ pverts R := by
        by_contra h; exact hwT.2 ((hWm w).mpr ⟨h, hwB⟩)
      obtain ⟨m, hwm⟩ := hwK
      have hml : m ≠ l := by
        intro hml
        rw [hml] at hwm
        apply hwT.1
        exact (hRim w).mpr ⟨hwm, fun h => hwB ((hBm w).mpr (Or.inr (Or.inl h))),
          fun h => hwB ((hBm w).mpr (Or.inr (Or.inr (Or.inl h))))⟩
      rcases hu1 with hu1 | hu1
      · obtain ⟨hul, hua, hub⟩ := (hRim u).mp hu1
        rcases (pr_adj hR ha hb (Ne.symm hml) hul hwm).mp huw with ⟨h, _⟩ | ⟨h, _⟩
        · exact hua h
        · exact hub h
      · obtain ⟨ℓ, q, hq, hq0, hqℓ, hqT⟩ :=
          exists_induced_path G T ((hTm x0).mpr (Or.inl hx0)) huT hreach
        obtain ⟨s0, -, hs0ℓ, hs0R, hs0max⟩ := exists_max (P := fun t => q t ∈ Ri) (i := 0) (j := ℓ)
          ⟨0, le_rfl, Nat.zero_le _, by rw [hq0]; exact hx0⟩
        have huR : u ∉ Ri := fun h => ((hWm u).mp hu1).1 ⟨l, ((hRim u).mp h).1⟩
        have hs0lt : s0 < ℓ := by
          by_contra h
          have h' : s0 = ℓ := by omega
          rw [h', hqℓ] at hs0R; exact huR hs0R
        refine claim1 {x | ∃ t, s0 < t ∧ t ≤ ℓ ∧ q t = x}
          (seg_conn (fun t h1 h2 => (hq.adj t (t + 1) (by omega) (by omega)).mpr (Or.inl rfl)))
          ?_ ⟨q s0, hs0R, q (s0 + 1), ⟨s0 + 1, by omega, by omega, rfl⟩, ?_⟩
          ⟨m, hml, w, hwm, u, ⟨ℓ, hs0lt, le_rfl, hqℓ⟩, huw⟩
        · rintro x ⟨t, h1, h2, rfl⟩
          rcases (hTm (q t)).mp (hqT t h2) with h | h
          · exact absurd h (hs0max t h1 h2)
          · exact h
        · exact (hq.adj (s0 + 1) s0 (by omega) (by omega)).mpr (Or.inr rfl)
  -- the skew partition (Bᶜ, B)
  have hx1R : (R l).getD 1 (a l) ∈ Ri := by
    have hinj : ∀ s t, s < (R l).length → t < (R l).length →
        (R l).getD s (a l) = (R l).getD t (a l) → s = t :=
      fun s t hs ht h => getD_inj (hR.1 l).1.2.1 (a l) hs ht h
    have hl3 := hlong l
    refine (hRim _).mpr ⟨getD_mem _ (by omega), fun h => ?_, fun h => ?_⟩
    · have := hinj 1 0 (by omega) (by omega) (h.trans (getD_zero_of_head (ha l) (a l)).symm)
      omega
    · have := hinj 1 _ (by omega) (by omega) (h.trans (getD_last_of_getLast (hb l) (a l)).symm)
      omega
  have hRiB : ∀ x ∈ Ri, x ∉ B := by
    intro x hx hxB
    obtain ⟨hxl, hxa, hxb⟩ := (hRim x).mp hx
    rcases (hBm x).mp hxB with h | h | h | h
    · exact h.1 (hpv l x hxl)
    · exact hxa h
    · exact hxb h
    · exact hYK x (hpv l x hxl) h
  have hajB : a jx ∉ B := by
    intro hxB
    rcases (hBm _).mp hxB with h | h | h | h
    · exact h.1 (hpv jx _ (haR jx))
    · exact hane jx l hjxl h
    · exact habne jx l h
    · exact haY jx h
  have hajL : a jx ∉ L := by
    intro h
    rcases ((hLm _).mp h).1 with h | h
    · exact hR.2.1 jx l hjxl (a jx) (haR jx) ((hRim _).mp h).1
    · exact ((hWm _).mp h).1 (hpv jx _ (haR jx))
  have hAconn : ¬ IsConnectedSet G Bᶜ := by
    intro hconn
    have hx1L : (R l).getD 1 (a l) ∈ L :=
      (hLm _).mpr ⟨Or.inl hx1R, _, hx1R, SimpleGraph.Reachable.refl _⟩
    exact hajL (reach_closed (H := G) (D := Bᶜ) (P := fun x => x ∈ L)
      (fun u w _ hw hPu huw => by
        by_contra hwL; exact noedge u hPu w hw hwL huw) hconn (hRiB _ hx1R) hajB hx1L)
  have hstepY : ∀ u w, u ∈ B → w ∈ B → u ∈ Y → Gᶜ.Adj u w → w ∈ Y := by
    intro u w _ hw huY huw
    by_contra hwY
    have hwX : IsCompleteTo G w Y := by
      rcases (hBm w).mp hw with h | h | h | h
      · exact h.2
      · rw [h]; exact hal
      · rw [h]; exact hbl
      · exact absurd h hwY
    exact ((SimpleGraph.compl_adj _ _ _).mp huw).2 (hwX u huY).symm
  obtain ⟨y0, hy0⟩ := hYne
  have hBconn : ¬ IsConnectedSet Gᶜ B := by
    intro hc
    exact haY l (reach_closed hstepY hc (hYB y0 hy0) ((hBm _).mpr (Or.inr (Or.inl rfl))) hy0)
  have hcomp : IsComponentOf Gᶜ B Y := by
    refine ⟨⟨y0, hy0⟩, hYB, hY, fun D hYD hDB hD d hd => ?_⟩
    exact reach_closed (fun u w hu hw => hstepY u w (hDB hu) (hDB hw)) hD (hYD hy0) hd hy0
  exact SPGT.Tools.lemma_4_2 G hG Bᶜ B ⟨disjoint_compl_left, Set.compl_union_self B, hAconn, hBconn⟩
    (Or.inr ⟨a jx, hajB, Y, hcomp, hajx⟩)

theorem main105 [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (hnd : ¬ AppearsK4Nondegenerate G) (heven : ∀ i, Even ((R i).length - 1))
    (v : V) (hv : IsMajor G a b v) : AdmitsBalancedSkewPartition G := by
  classical
  have hlong : ∀ m, 3 ≤ (R m).length := fun m => by
    have := (hR.1 m).2; obtain ⟨r, hr⟩ := heven m; omega
  obtain ⟨haR, hbR, habne, hane, hbne⟩ := prism_facts hR ha hb hlong
  have hvK : v ∉ pverts R := by
    rintro ⟨m, hvm⟩
    obtain ⟨⟨i1, j1, hij1, hi1, hj1⟩, ⟨i2, j2, hij2, hi2, hj2⟩⟩ := hv
    have hi1' : G.Adj v (a i1) := hi1
    have hj1' : G.Adj v (a j1) := hj1
    have hi2' : G.Adj v (b i2) := hi2
    have hj2' : G.Adj v (b j2) := hj2
    obtain ⟨i', hi'm, hi'⟩ : ∃ i', i' ≠ m ∧ G.Adj v (a i') := by
      by_cases h : i1 = m
      · exact ⟨j1, fun h' => hij1 (h.trans h'.symm), hj1'⟩
      · exact ⟨i1, h, hi1'⟩
    obtain ⟨k', hk'm, hk'⟩ : ∃ k', k' ≠ m ∧ G.Adj v (b k') := by
      by_cases h : i2 = m
      · exact ⟨j2, fun h' => hij2 (h.trans h'.symm), hj2'⟩
      · exact ⟨i2, h, hi2'⟩
    have hva : v = a m := by
      rcases (pr_adj hR ha hb (Ne.symm hi'm) hvm (haR i')).mp hi' with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · exact absurd h (habne i' i')
    have hvb : v = b m := by
      rcases (pr_adj hR ha hb (Ne.symm hk'm) hvm (hbR k')).mp hk' with ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd h (habne k' k').symm
      · exact h
    exact habne m m (hva.symm.trans hvb)
  have hsing : IsConnectedSet Gᶜ ({v} : Set V) := by
    intro u hu w hw
    have h1 : u = v := hu
    have h2 : w = v := hw
    subst h1; subst h2
    exact SimpleGraph.Reachable.refl _
  have hC : Cand G R a b {v} := by
    refine ⟨hR, ha, hb, heven, ⟨v, rfl⟩, hsing, fun x hx hxv => ?_, fun y hy => ?_⟩
    · have : x = v := hxv
      rw [this] at hx; exact hvK hx
    · have : y = v := hy
      rw [this]; exact hv
  have hex : ∃ n, ∃ (R' : Fin 3 → List V) (a' b' : Fin 3 → V) (Y' : Set V),
      Cand G R' a' b' Y' ∧ key G a' b' Y' = n := ⟨_, R, a, b, {v}, hC, rfl⟩
  obtain ⟨R', a', b', Y', hC', hk⟩ := Nat.find_spec hex
  exact core105 G hG hnd R' a' b' Y' hC' (fun R'' a'' b'' Y'' hC'' => by
    rw [hk]; exact Nat.find_min' hex ⟨R'', a'', b'', Y'', hC'', rfl⟩)

end SPGT.S10c5

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (hnd : ¬ AppearsK4Nondegenerate G) (heven : ∀ i, Even ((R i).length - 1))
    (v : V) (hv : IsMajor G a b v) : AdmitsBalancedSkewPartition G :=
  SPGT.S10c5.main105 G hG R a b hR ha hb hnd heven v hv
