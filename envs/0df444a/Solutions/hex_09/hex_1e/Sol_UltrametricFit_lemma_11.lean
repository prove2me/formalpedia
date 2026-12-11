-- Prove2me | solution 1 for UltrametricFit.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T16:28:38.78738+00:00
-- url     : https://prove2.me/submissions/9616b235-8f46-4e6a-9cec-a9f521cdd6da

import Definitions.hex_1a.hex_a5.Def_UltrametricFit_IsMergeNode

open scoped BigOperators

namespace UltrametricFit

private abbrev Expectation (n : ℕ) := (Fin n → ℝ) →ₗ[ℝ] ℝ

private def IsAverage {n : ℕ} (E : Expectation n) : Prop := Monotone E ∧ E 1 = 1

private noncomputable def uniform {n : ℕ} (A : Finset (Fin n)) : Expectation n where
  toFun f := avgOver f A
  map_add' f g := by simp [avgOver, Finset.sum_add_distrib, add_div]
  map_smul' c f := by
    change (∑ i ∈ A, c * f i) / (A.card : ℝ) = c * ((∑ i ∈ A, f i) / (A.card : ℝ))
    rw [← Finset.mul_sum, mul_div_assoc]

private theorem uniform_isAverage {n : ℕ} {A : Finset (Fin n)} (hA : A.Nonempty) :
    IsAverage (uniform A) := by
  constructor
  · intro f g h
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)
  · change (∑ _i ∈ A, (1 : ℝ)) / (A.card : ℝ) = 1
    simpa using (div_self (show (A.card : ℝ) ≠ 0 by exact_mod_cast hA.card_ne_zero))

private theorem map_const {n : ℕ} {E : Expectation n} (hE : IsAverage E) (c : ℝ) :
    E (fun _ => c) = c := by
  calc
    E (fun _ => c) = E (c • (1 : Fin n → ℝ)) := by congr 1; ext i; simp
    _ = c := by rw [map_smul, hE.2]; simp

private def blend (t x y : ℝ) : ℝ := t * x + (1 - t) * y

private noncomputable def mix {n : ℕ} (t : ℝ) (E F : Expectation n) : Expectation n :=
  t • E + (1 - t) • F

private theorem mix_apply {n : ℕ} (t : ℝ) (E F : Expectation n) (f : Fin n → ℝ) :
    mix t E F f = blend t (E f) (F f) := rfl

private theorem blend_le_blend {t x y X Y : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ≤ X) (hy : y ≤ Y) : blend t x y ≤ blend t X Y :=
  add_le_add (mul_le_mul_of_nonneg_left hx ht.1)
    (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht.2))

private theorem mix_isAverage {n : ℕ} {t : ℝ} {E F : Expectation n}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hE : IsAverage E) (hF : IsAverage F) :
    IsAverage (mix t E F) := by
  constructor
  · intro f g h
    simpa only [mix_apply] using blend_le_blend ht (hE.1 h) (hF.1 h)
  · rw [mix_apply, hE.2, hF.2]
    unfold blend
    ring

private theorem map_blend {n : ℕ} (E : Expectation n) (t : ℝ) (f g : Fin n → ℝ) :
    E (fun i => blend t (f i) (g i)) = blend t (E f) (E g) := by
  change E (t • f + (1 - t) • g) = _
  simp [blend]

private noncomputable def joint {n : ℕ} (E F : Expectation n) (d : Fin n → Fin n → ℝ) : ℝ :=
  E (fun i => F (d i))

private theorem joint_uniform {n : ℕ} (A B : Finset (Fin n)) (d : Fin n → Fin n → ℝ) :
    joint (uniform A) (uniform B) d = avgDist d A B := by
  change (∑ i ∈ A, (∑ j ∈ B, d i j) / (B.card : ℝ)) / (A.card : ℝ) = _
  rw [← Finset.sum_div, div_div, mul_comm (B.card : ℝ)]
  rfl

private theorem uniform_union {n : ℕ} {A B : Finset (Fin n)} (hA : A.Nonempty)
    (hB : B.Nonempty) (hdisj : Disjoint A B) :
    uniform (A ∪ B) = mix ((A.card : ℝ) / ((A.card : ℝ) + (B.card : ℝ)))
      (uniform A) (uniform B) := by
  apply LinearMap.ext
  intro f
  rw [mix_apply]
  change avgOver f (A ∪ B) = blend _ (avgOver f A) (avgOver f B)
  have ha : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hb : 0 < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hab : 0 < (A.card : ℝ) + (B.card : ℝ) := add_pos ha hb
  simp only [avgOver, blend, Finset.sum_union hdisj, Finset.card_union_of_disjoint hdisj,
    Nat.cast_add]
  field_simp
  ring

private theorem joint_mix_le {n : ℕ} {t δ : ℝ} {E F : Expectation n}
    {d : Fin n → Fin n → ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hEE : joint E E d ≤ δ) (hEF : joint E F d ≤ δ)
    (hFE : joint F E d ≤ δ) (hFF : joint F F d ≤ δ) :
    joint (mix t E F) (mix t E F) d ≤ δ := by
  simp only [joint] at hEE hEF hFE hFF ⊢
  simp only [mix_apply, map_blend]
  have h := blend_le_blend ht (blend_le_blend ht hEE hFE) (blend_le_blend ht hEF hFF)
  have hδ : blend t δ δ = δ := by unfold blend; ring
  simpa only [hδ] using h

private theorem half_le_expect_phi {n : ℕ} {E : Expectation n} (hE : IsAverage E)
    {d : Fin n → Fin n → ℝ} {f : Fin n → ℝ} {δ : ℝ}
    (hlip : ∀ i j, |f i - f j| ≤ d i j) (hhalf : E f = 1 / 2)
    (hjoint : joint E E d ≤ δ) : 1 / 2 - δ ≤ E (fun i => phi (f i)) := by
  have hpoint (i : Fin n) : 1 / 2 - E (d i) ≤ phi (f i) := by
    have hleft : E (fun j => f j - f i) ≤ E (d i) :=
      hE.1 (fun j => by linarith [(abs_le.mp (hlip i j)).1])
    have hright : E (fun j => f i - f j) ≤ E (d i) :=
      hE.1 (fun j => (abs_le.mp (hlip i j)).2)
    change E (f - (fun _ => f i)) ≤ E (d i) at hleft
    change E ((fun _ => f i) - f) ≤ E (d i) at hright
    rw [map_sub, hhalf, map_const hE] at hleft hright
    exact le_min (by linarith) (by linarith)
  have h := hE.1 hpoint
  change E ((fun _ => 1 / 2) - (fun i => E (d i))) ≤ _ at h
  rw [map_sub, map_const hE] at h
  exact (sub_le_sub_left hjoint _).trans h

private theorem blend_eq_right (t x : ℝ) : blend t x x = x := by unfold blend; ring

private theorem affine_nonneg {a b t x y : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    (ha : 0 ≤ blend a x y) (hb : 0 ≤ blend b x y) : 0 ≤ blend t x y := by
  rcases eq_or_lt_of_le (hat.trans htb) with hab | hab
  · rwa [le_antisymm (htb.trans_eq hab.symm) hat]
  · apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hab)
    calc
      0 ≤ (b - t) * blend a x y + (t - a) * blend b x y := by positivity
      _ = (b - a) * blend t x y := by unfold blend; ring

private theorem line_phi {c x y u v t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hx : c * phi x ≤ u) (hy : c * phi y ≤ v)
    (hmid : ∀ s ∈ Set.Icc (0 : ℝ) 1, blend s x y = 1 / 2 → c / 2 ≤ blend s u v) :
    c * phi (blend t x y) ≤ blend t u v := by
  wlog hxy : x ≤ y generalizing x y u v t
  · have hswap (s a b : ℝ) : blend (1 - s) b a = blend s a b := by unfold blend; ring
    rw [← hswap t x y, ← hswap t u v]
    apply this ⟨by linarith [ht.2], by linarith [ht.1]⟩ hy hx _ (le_of_not_ge hxy)
    intro s hs h
    have h' := hmid (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [hswap s y x, hswap s v u] at h'
    exact h' h
  have hleft (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hy' : y ≤ 1 / 2) :
      blend s x y ≤ 1 / 2 :=
    (blend_le_blend hs (hxy.trans hy') hy').trans_eq (blend_eq_right _ _)
  have hright (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hx' : 1 / 2 ≤ x) :
      1 / 2 ≤ blend s x y :=
    (blend_eq_right _ _).symm.le.trans (blend_le_blend hs hx' (hx'.trans hxy))
  have hφleft (z : ℝ) (hz : z ≤ 1 / 2) : phi z = z := min_eq_left (by linarith)
  have hφright (z : ℝ) (hz : 1 / 2 ≤ z) : phi z = 1 - z := min_eq_right (by linarith)
  by_cases hy' : y ≤ 1 / 2
  · rw [hφleft _ (hleft t ht hy')]
    rw [hφleft _ (hxy.trans hy')] at hx
    rw [hφleft _ hy'] at hy
    calc
      c * blend t x y = blend t (c * x) (c * y) := by unfold blend; ring
      _ ≤ blend t u v := blend_le_blend ht hx hy
  by_cases hx' : 1 / 2 ≤ x
  · rw [hφright _ (hright t ht hx')]
    rw [hφright _ hx'] at hx
    rw [hφright _ (hx'.trans hxy)] at hy
    calc
      c * (1 - blend t x y) = blend t (c * (1 - x)) (c * (1 - y)) := by unfold blend; ring
      _ ≤ blend t u v := blend_le_blend ht hx hy
  have hden : 0 < y - x := by linarith
  let s := (y - 1 / 2) / (y - x)
  have hs : s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).2 (by linarith)⟩
  have hxs : blend s x y = 1 / 2 := by
    dsimp [s, blend]
    field_simp
    ring
  have hys := hmid s hs hxs
  rw [hφleft _ (by linarith)] at hx
  rw [hφright _ (by linarith)] at hy
  by_cases hts : t ≤ s
  · have hxt : 1 / 2 ≤ blend t x y := by
      rw [← hxs]
      have h := mul_nonneg (sub_nonneg.mpr hts) (sub_nonneg.mpr hxy)
      unfold blend
      nlinarith
    rw [hφright _ hxt]
    have h := affine_nonneg ht.1 hts (x := u - c * (1 - x)) (y := v - c * (1 - y))
      (by simpa [blend] using sub_nonneg.mpr hy)
      (by unfold blend at hxs hys ⊢; nlinarith [congrArg (c * ·) hxs])
    unfold blend at h ⊢
    nlinarith
  · have hst : s ≤ t := le_of_not_ge hts
    have hxt : blend t x y ≤ 1 / 2 := by
      rw [← hxs]
      have h := mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hxy)
      unfold blend
      nlinarith
    rw [hφleft _ hxt]
    have h := affine_nonneg hst ht.2 (x := u - c * x) (y := v - c * y)
      (by unfold blend at hxs hys ⊢; nlinarith [congrArg (c * ·) hxs])
      (by simpa [blend] using sub_nonneg.mpr hx)
    unfold blend at h ⊢
    nlinarith

-- The same interpolation bound controls both self-distance and the midpoint
-- of the one-sided inverse Jensen inequality.
private theorem node_bounds {n : ℕ} {d : Fin n → Fin n → ℝ} (hd : IsPseudometric d)
    {δ : ℝ} (hδ : 0 ≤ δ) {A : Finset (Fin n)} (hA : IsMergeNode d δ A) :
    A.Nonempty ∧ joint (uniform A) (uniform A) d ≤ δ ∧
      ∀ f : Fin n → ℝ, (∀ i, f i ∈ Set.Icc (0 : ℝ) 1) →
        (∀ i j, |f i - f j| ≤ d i j) →
        (1 - 2 * δ) * phi (uniform A f) ≤ uniform A (fun i => phi (f i)) := by
  induction hA with
  | singleton i =>
    refine ⟨Finset.singleton_nonempty i, ?_, ?_⟩
    · simpa [joint_uniform, avgDist, hd.self] using hδ
    · intro f hf _
      change (1 - 2 * δ) * phi (avgOver f {i}) ≤ avgOver (fun j => phi (f j)) {i}
      simp only [avgOver, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one]
      have hp : 0 ≤ phi (f i) := le_min (hf i).1 (sub_nonneg.mpr (hf i).2)
      nlinarith
  | union L R hL hR hdisj hcross ihL ihR =>
    obtain ⟨hneL, hLL, jL⟩ := ihL
    obtain ⟨hneR, hRR, jR⟩ := ihR
    have hLR : joint (uniform L) (uniform R) d ≤ δ := by rwa [joint_uniform]
    have hRL : joint (uniform R) (uniform L) d ≤ δ := by
      rw [joint_uniform]
      convert hcross using 1
      unfold avgDist
      rw [mul_comm (R.card : ℝ), Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hd.symm j i
    let t := (L.card : ℝ) / ((L.card : ℝ) + (R.card : ℝ))
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
      have hLpos : 0 < (L.card : ℝ) := by exact_mod_cast hneL.card_pos
      have hRpos : 0 < (R.card : ℝ) := by exact_mod_cast hneR.card_pos
      exact ⟨by dsimp [t]; positivity, (div_le_one (add_pos hLpos hRpos)).2 (by linarith)⟩
    have hinterp (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
        joint (mix s (uniform L) (uniform R)) (mix s (uniform L) (uniform R)) d ≤ δ :=
      joint_mix_le hs hLL hLR hRL hRR
    refine ⟨hneL.mono Finset.subset_union_left, ?_, ?_⟩
    · rw [uniform_union hneL hneR hdisj]
      exact hinterp t ht
    · intro f hf hlip
      rw [uniform_union hneL hneR hdisj, mix_apply, mix_apply]
      apply line_phi ht (jL f hf hlip) (jR f hf hlip)
      intro s hs hhalf
      have hav := mix_isAverage hs (uniform_isAverage hneL) (uniform_isAverage hneR)
      have h := half_le_expect_phi hav hlip ((mix_apply s _ _ f).trans hhalf) (hinterp s hs)
      rw [mix_apply] at h
      linarith

end UltrametricFit

open UltrametricFit in
/-- Approximate inverse Jensen inequality for the distances between two merge nodes. -/
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : IsPseudometric d)
    (hd01 : ∀ i j, d i j ∈ Set.Icc (0 : ℝ) 1) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (A B : Finset (Fin n)) (hA : IsMergeNode d δ A) (hB : IsMergeNode d δ B) :
    (1 - 2 * δ) ^ 2 * phi (avgDist d A B) ≤ avgDist (fun i j => phi (d i j)) A B := by
  obtain ⟨hneA, _, jA⟩ := node_bounds hd hδ.le hA
  obtain ⟨hneB, _, jB⟩ := node_bounds hd hδ.le hB
  have avgA := uniform_isAverage hneA
  have avgB := uniform_isAverage hneB
  let g (i : Fin n) := uniform B (d i)
  have hg (i : Fin n) : g i ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · have h : uniform B (fun _ => 0) ≤ uniform B (d i) := avgB.1 fun j => (hd01 i j).1
      rwa [map_const avgB] at h
    · have h : uniform B (d i) ≤ uniform B (fun _ => 1) := avgB.1 fun j => (hd01 i j).2
      rwa [map_const avgB] at h
  have hgdiff (i k : Fin n) : g i - g k ≤ d i k := by
    have h : uniform B (d i - d k) ≤ uniform B (fun _ => d i k) :=
      avgB.1 fun j => by
        change d i j - d k j ≤ d i k
        linarith [hd.triangle i j k]
    rwa [map_sub, map_const avgB] at h
  have hglip (i k : Fin n) : |g i - g k| ≤ d i k := by
    apply abs_le.mpr
    have h := hgdiff k i
    rw [hd.symm k i] at h
    exact ⟨by linarith, hgdiff i k⟩
  have hrow (i : Fin n) :
      (1 - 2 * δ) * phi (g i) ≤ uniform B (fun j => phi (d i j)) := by
    apply jB (d i) (hd01 i)
    intro j k
    have h₁ := hd.triangle i j k
    have h₂ := hd.triangle i k j
    rw [hd.symm k j] at h₁
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have havg := avgA.1 hrow
  change uniform A ((1 - 2 * δ) • (fun i => phi (g i))) ≤
    joint (uniform A) (uniform B) (fun i j => phi (d i j)) at havg
  rw [map_smul, joint_uniform] at havg
  have houter := jA g hg hglip
  change (1 - 2 * δ) * phi (joint (uniform A) (uniform B) d) ≤ _ at houter
  rw [joint_uniform] at houter
  rw [pow_two, mul_assoc]
  exact (mul_le_mul_of_nonneg_left houter (by linarith)).trans havg
