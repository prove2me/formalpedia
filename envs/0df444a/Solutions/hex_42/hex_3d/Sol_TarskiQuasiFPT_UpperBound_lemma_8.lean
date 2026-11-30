-- Prove2me | solution 1 for TarskiQuasiFPT.UpperBound.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:10:13.75196+00:00
-- url     : https://prove2.me/submissions/19c688f4-1e33-42ba-a37c-17463e009a47

import Mathlib
import Definitions.hex_e3.hex_d6.Def_TarskiQuasiFPT_UpperBound_Grid
import Definitions.hex_8a.hex_5e.Def_TarskiQuasiFPT_UpperBound_QueryAnswerSets

set_option autoImplicit false

open TarskiQuasiFPT.UpperBound

namespace TQC

variable {n k : ℕ}

theorem le_Js [NeZero n] {Q : QASet n k} {s : Slice n k} {y : Point n k}
    (hy : IsPostfixed Q s y) : y ≤ Js Q s := by
  unfold Js
  exact Finset.le_sup (f := id) (by simpa using hy)

theorem Js_le [NeZero n] {Q : QASet n k} {s : Slice n k} {x : Point n k}
    (h : ∀ y, IsPostfixed Q s y → y ≤ x) : Js Q s ≤ x := by
  unfold Js
  exact Finset.sup_le fun y hy => h y (by simpa using hy)

theorem Ms_le [NeZero n] {Q : QASet n k} {s : Slice n k} {y : Point n k}
    (hy : IsPrefixed Q s y) : Ms Q s ≤ y := by
  unfold Ms
  exact Finset.inf_le (f := id) (by simpa using hy)

theorem le_Ms [NeZero n] {Q : QASet n k} {s : Slice n k} {x : Point n k}
    (h : ∀ y, IsPrefixed Q s y → x ≤ y) : x ≤ Ms Q s := by
  unfold Ms
  exact Finset.le_inf fun y hy => h y (by simpa using hy)

theorem post_sup [NeZero n] {Q : QASet n k} {s : Slice n k} {a b : Point n k}
    (ha : IsPostfixed Q s a) (hb : IsPostfixed Q s b) : IsPostfixed Q s (a ⊔ b) := by
  constructor
  · intro i c hc
    have h1 := ha.1 i c hc
    have h2 := hb.1 i c hc
    simp [Pi.sup_apply, h1, h2]
  · intro h hm hc i hi
    have h1 := ha.2 h hm hc i hi
    have h2 := hb.2 h hm hc i hi
    have h3 := (hm (show a ≤ a ⊔ b from le_sup_left)).1 i
    have h4 := (hm (show b ≤ a ⊔ b from le_sup_right)).1 i
    exact sup_le (le_trans h1 h3) (le_trans h2 h4)

theorem pre_inf [NeZero n] {Q : QASet n k} {s : Slice n k} {a b : Point n k}
    (ha : IsPrefixed Q s a) (hb : IsPrefixed Q s b) : IsPrefixed Q s (a ⊓ b) := by
  constructor
  · intro i c hc
    have h1 := ha.1 i c hc
    have h2 := hb.1 i c hc
    simp [Pi.inf_apply, h1, h2]
  · intro h hm hc i hi
    have h1 := ha.2 h hm hc i hi
    have h2 := hb.2 h hm hc i hi
    have h3 := (hm (show a ⊓ b ≤ a from inf_le_left)).1 i
    have h4 := (hm (show a ⊓ b ≤ b from inf_le_right)).1 i
    exact le_inf (le_trans h3 h1) (le_trans h4 h2)

theorem post_lo [NeZero n] (Q : QASet n k) (s : Slice n k) :
    IsPostfixed Q s (fun i => (s i).getD ⊥) := by
  refine ⟨?_, ?_⟩
  · intro i a hs; simp [hs]
  · intro h hm hc i hs; simp [hs]

theorem pre_hi [NeZero n] (Q : QASet n k) (s : Slice n k) :
    IsPrefixed Q s (fun i => (s i).getD ⊤) := by
  refine ⟨?_, ?_⟩
  · intro i a hs; simp [hs]
  · intro h hm hc i hs; simp [hs]

theorem post_Js [NeZero n] (Q : QASet n k) (s : Slice n k) : IsPostfixed Q s (Js Q s) := by
  classical
  unfold Js
  set S := Finset.univ.filter fun y => IsPostfixed Q s y with hS
  have hmem : ∀ y, y ∈ S ↔ IsPostfixed Q s y := by intro y; simp [hS]
  have hne : S.Nonempty := ⟨_, (hmem _).2 (post_lo Q s)⟩
  rw [← Finset.sup'_eq_sup hne]
  exact Finset.sup'_mem {y | IsPostfixed Q s y} (fun a ha b hb => post_sup ha hb) S hne id
    (fun y hy => (hmem y).1 hy)

theorem pre_Ms [NeZero n] (Q : QASet n k) (s : Slice n k) : IsPrefixed Q s (Ms Q s) := by
  classical
  unfold Ms
  set S := Finset.univ.filter fun y => IsPrefixed Q s y with hS
  have hmem : ∀ y, y ∈ S ↔ IsPrefixed Q s y := by intro y; simp [hS]
  have hne : S.Nonempty := ⟨_, (hmem _).2 (pre_hi Q s)⟩
  rw [← Finset.inf'_eq_inf hne]
  exact Finset.inf'_mem {y | IsPrefixed Q s y} (fun a ha b hb => pre_inf ha hb) S hne id
    (fun y hy => (hmem y).1 hy)

/-- the slice map `f_s` of a function `h` -/
def sliceMap (h : Point n k → Point n k × Label) (s : Slice n k) (z : Point n k) : Point n k :=
  fun i => match s i with
    | none => (h z).1 i
    | some a => a

theorem sliceMap_mono {h : Point n k → Point n k × Label} (hh : Monotone h) (s : Slice n k) :
    Monotone (sliceMap h s) := by
  intro a b hab i
  simp only [sliceMap]
  cases s i with
  | none => exact (hh hab).1 i
  | some a => exact le_rfl

theorem sliceMap_in (h : Point n k → Point n k × Label) (s : Slice n k) (z : Point n k) :
    InSlice s (sliceMap h s z) := by
  intro i a hi; simp [sliceMap, hi]

theorem fixed_of_sliceMap {h : Point n k → Point n k × Label} {s : Slice n k} {z : Point n k}
    (hz : sliceMap h s z = z) : IsSliceFixed h s z := by
  intro i hi
  have := congrFun hz i
  simpa [sliceMap, hi] using this

/-- every postfixed point lies below every slice fixed point of a safe consistent function -/
theorem post_le_fixed {Q : QASet n k} {h : Point n k → Point n k × Label} (hh : IsSafe h)
    (hhQ : Consistent h Q) {s : Slice n k} {x : Point n k} (hx : InSlice s x)
    (hfx : IsSliceFixed h s x) {y : Point n k} (hy : IsPostfixed Q s y) : y ≤ x := by
  classical
  set F := sliceMap h s with hF
  have Fmono : Monotone F := sliceMap_mono hh.1 s
  have hyF : y ≤ F y := by
    intro i
    simp only [hF, sliceMap]
    cases hsi : s i with
    | none => exact hy.2 h hh.1 hhQ i hsi
    | some a => exact le_of_eq (hy.1 i a hsi)
  set T : Finset (Point n k) := Finset.univ.filter (fun z => InSlice s z ∧ y ≤ z ∧ z ≤ F z)
    with hT
  have hyT : y ∈ T := by simp [hT, hy.1, hyF]
  obtain ⟨z, hz⟩ := Finset.exists_maximal ⟨y, hyT⟩
  have hzT : z ∈ T := hz.1
  simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hzT
  obtain ⟨hzs, hyz, hzF⟩ := hzT
  have hFT : F z ∈ T := by
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨sliceMap_in h s z, le_trans hyz hzF, Fmono hzF⟩
  have hFz : F z = z := le_antisymm (hz.2 hFT hzF) hzF
  have hzfix : IsSliceFixed h s z := fixed_of_sliceMap hFz
  obtain ⟨w, _, hw⟩ := hh.2 s
  have e1 := hw z ⟨hzs, hzfix⟩
  have e2 := hw x ⟨hx, hfx⟩
  rw [e2, ← e1]; exact hyz

theorem fixed_le_pre {Q : QASet n k} {h : Point n k → Point n k × Label} (hh : IsSafe h)
    (hhQ : Consistent h Q) {s : Slice n k} {x : Point n k} (hx : InSlice s x)
    (hfx : IsSliceFixed h s x) {y : Point n k} (hy : IsPrefixed Q s y) : x ≤ y := by
  classical
  set F := sliceMap h s with hF
  have Fmono : Monotone F := sliceMap_mono hh.1 s
  have hyF : F y ≤ y := by
    intro i
    simp only [hF, sliceMap]
    cases hsi : s i with
    | none => exact hy.2 h hh.1 hhQ i hsi
    | some a => exact le_of_eq (hy.1 i a hsi).symm
  set T : Finset (Point n k) := Finset.univ.filter (fun z => InSlice s z ∧ z ≤ y ∧ F z ≤ z)
    with hT
  have hyT : y ∈ T := by simp [hT, hy.1, hyF]
  obtain ⟨z, hz⟩ := Finset.exists_minimal ⟨y, hyT⟩
  have hzT : z ∈ T := hz.1
  simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hzT
  obtain ⟨hzs, hyz, hzF⟩ := hzT
  have hFT : F z ∈ T := by
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨sliceMap_in h s z, le_trans hzF hyz, Fmono hzF⟩
  have hFz : F z = z := le_antisymm hzF (hz.2 hFT hzF)
  have hzfix : IsSliceFixed h s z := fixed_of_sliceMap hFz
  obtain ⟨w, _, hw⟩ := hh.2 s
  have e1 := hw z ⟨hzs, hzfix⟩
  have e2 := hw x ⟨hx, hfx⟩
  rw [e2, ← e1]; exact hyz

theorem lemma_3 [NeZero n] (Q : QASet n k) (hQ : IsSafeQA Q)
    (h : Point n k → Point n k × Label) (hh : IsSafe h) (hhQ : Consistent h Q)
    (s : Slice n k) :
    (∀ x : Point n k, InSlice s x → IsSliceFixed h s x → Js Q s ≤ x ∧ x ≤ Ms Q s) ∧
    Js Q s ≤ Ms Q s := by
  have key : ∀ x : Point n k, InSlice s x → IsSliceFixed h s x → Js Q s ≤ x ∧ x ≤ Ms Q s :=
    fun x hx hfx => ⟨Js_le fun y hy => post_le_fixed hh hhQ hx hfx hy,
      le_Ms fun y hy => fixed_le_pre hh hhQ hx hfx hy⟩
  refine ⟨key, ?_⟩
  obtain ⟨x, ⟨hx, hfx⟩, _⟩ := hh.2 s
  exact le_trans (key x hx hfx).1 (key x hx hfx).2

/-- `J(Q) = J_s(Q)` for every slice through `J(Q)` -/
theorem Js_eq_J [NeZero n] (Q : QASet n k) (s : Slice n k) (hs : InSlice s (J Q)) :
    Js Q s = J Q := by
  set a := J Q with ha
  set b := Js Q s with hb
  have hapost : IsPostfixed Q allStar a := post_Js Q allStar
  have hbpost : IsPostfixed Q s b := post_Js Q s
  have hab : a ≤ b := le_Js ⟨hs, fun h hm hc i _ => hapost.2 h hm hc i rfl⟩
  have hbglob : IsPostfixed Q allStar b := by
    refine ⟨fun i c hc => by simp [allStar] at hc, ?_⟩
    intro h hm hc i _
    cases hsi : s i with
    | none => exact hbpost.2 h hm hc i hsi
    | some c =>
      have e1 : b i = c := hbpost.1 i c hsi
      have e2 : a i = c := hs i c hsi
      calc b i = a i := by rw [e1, e2]
        _ ≤ (h a).1 i := hapost.2 h hm hc i rfl
        _ ≤ (h b).1 i := (hm hab).1 i
  exact le_antisymm (le_Js hbglob) hab

theorem Ms_eq_M [NeZero n] (Q : QASet n k) (s : Slice n k) (hs : InSlice s (M Q)) :
    Ms Q s = M Q := by
  set a := M Q with ha
  set b := Ms Q s with hb
  have hapre : IsPrefixed Q allStar a := pre_Ms Q allStar
  have hbpre : IsPrefixed Q s b := pre_Ms Q s
  have hab : b ≤ a := Ms_le ⟨hs, fun h hm hc i _ => hapre.2 h hm hc i rfl⟩
  have hbglob : IsPrefixed Q allStar b := by
    refine ⟨fun i c hc => by simp [allStar] at hc, ?_⟩
    intro h hm hc i _
    cases hsi : s i with
    | none => exact hbpre.2 h hm hc i hsi
    | some c =>
      have e1 : b i = c := hbpre.1 i c hsi
      have e2 : a i = c := hs i c hsi
      calc (h b).1 i ≤ (h a).1 i := (hm hab).1 i
        _ ≤ a i := hapre.2 h hm hc i rfl
        _ = b i := by rw [e1, e2]
  exact le_antisymm hab (Ms_le hbglob)

theorem lemma_5 [NeZero n] (Q : QASet n k) (hQ : IsSafeQA Q) :
    J Q ∈ Fix Q ∧ M Q ∈ Fix Q := by
  obtain ⟨h, hh, hhQ⟩ := hQ
  constructor
  · unfold TarskiQuasiFPT.UpperBound.Fix
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro s hs
    rw [Js_eq_J Q s hs]
    refine ⟨le_rfl, ?_⟩
    have := (lemma_3 Q ⟨h, hh, hhQ⟩ h hh hhQ s).2
    rwa [Js_eq_J Q s hs] at this
  · unfold TarskiQuasiFPT.UpperBound.Fix
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro s hs
    rw [Ms_eq_M Q s hs]
    refine ⟨?_, le_rfl⟩
    have := (lemma_3 Q ⟨h, hh, hhQ⟩ h hh hhQ s).2
    rwa [Ms_eq_M Q s hs] at this

theorem lemma_8 [NeZero n] (Q : QASet n k) (hQ : IsSafeQA Q) :
    (FixMinus Q = ∅ → ∀ g : Point n k → Point n k × Label, IsSafe g → Consistent g Q →
        IsPosSolution g (J Q)) ∧
    (FixPlus Q = ∅ → ∀ g : Point n k → Point n k × Label, IsSafe g → Consistent g Q →
        IsNegSolution g (M Q)) := by
  classical
  obtain ⟨hJ, hM⟩ := lemma_5 Q hQ
  constructor
  · intro hempty g hg hgQ
    have hnot : J Q ∉ FixMinus Q := by rw [hempty]; simp
    have hex : ∃ y r, Q y = some r ∧ y ≤ J Q ∧ r.2 = Label.pos := by
      by_contra hc
      exact hnot (by unfold FixMinus; simp only [Finset.mem_filter]; exact ⟨hJ, hc⟩)
    obtain ⟨y, r, hy, hyJ, hr⟩ := hex
    refine ⟨fun i => (post_Js Q allStar).2 g hg.1 hgQ i rfl, ?_⟩
    have h1 : (g y).2 ≤ (g (J Q)).2 := (hg.1 hyJ).2
    rw [hgQ y r hy, hr] at h1
    cases h2 : (g (J Q)).2 with
    | pos => rfl
    | neg => rw [h2] at h1; exact absurd h1 (not_le.2 Label.neg_lt_pos)
  · intro hempty g hg hgQ
    have hnot : M Q ∉ FixPlus Q := by rw [hempty]; simp
    have hex : ∃ y r, Q y = some r ∧ M Q ≤ y ∧ r.2 = Label.neg := by
      by_contra hc
      exact hnot (by unfold FixPlus; simp only [Finset.mem_filter]; exact ⟨hM, hc⟩)
    obtain ⟨y, r, hy, hyM, hr⟩ := hex
    refine ⟨fun i => (pre_Ms Q allStar).2 g hg.1 hgQ i rfl, ?_⟩
    have h1 : (g (M Q)).2 ≤ (g y).2 := (hg.1 hyM).2
    rw [hgQ y r hy, hr] at h1
    cases h2 : (g (M Q)).2 with
    | neg => rfl
    | pos => rw [h2] at h1; exact absurd h1 (not_le.2 Label.neg_lt_pos)

end TQC

theorem solution {n k : ℕ} [NeZero n] (Q : QASet n k) (hQ : IsSafeQA Q) :
    (FixMinus Q = ∅ → ∀ g : Point n k → Point n k × Label, IsSafe g → Consistent g Q →
        IsPosSolution g (J Q)) ∧
    (FixPlus Q = ∅ → ∀ g : Point n k → Point n k × Label, IsSafe g → Consistent g Q →
        IsNegSolution g (M Q)) := by
  exact TQC.lemma_8 Q hQ
