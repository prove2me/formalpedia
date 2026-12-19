-- Prove2me | solution 1 for HumanAIProd.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:56:54.097383+00:00
-- url     : https://prove2.me/submissions/6e5470b3-dffd-4dba-8d3f-3d3064b531cd

import Mathlib
import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model

open HumanAIProd Set Filter

private lemma optimizer (f : ℝ → ℝ) (hf : Continuous f) (tail : ∀ᶠ x in atTop, f x < f 0) :
    IsGreatest {x : ℝ | 0 ≤ x ∧ ∀ y, 0 ≤ y → f y ≤ f x} (largestMaximizer f) := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 tail
  let S := {x : ℝ | 0 ≤ x ∧ ∀ y, 0 ≤ y → f y ≤ f x}
  have h0 : 0 ≤ max R 0 := le_max_right _ _
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 h0) hf.continuousOn
  have hne : S.Nonempty := by
    refine ⟨x, hx.1, fun y hy => ?_⟩
    rcases le_total y (max R 0) with h | h
    · exact hmax ⟨hy, h⟩
    · exact (hR y ((le_max_left _ _).trans h)).le.trans (hmax ⟨le_rfl, h0⟩)
  have hb : BddAbove S := by
    refine ⟨R, fun x hx => ?_⟩
    exact le_of_not_gt fun h => (hR x h.le).not_ge (hx.2 0 le_rfl)
  have hc : IsClosed S := by
    change IsClosed (Ici (0 : ℝ) ∩ {x | ∀ y, 0 ≤ y → f y ≤ f x})
    simp only [ofPred_forall]
    exact isClosed_Ici.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const hf)
  exact ⟨hc.csSup_mem hne hb, fun _ hx => le_csSup hb hx⟩

private lemma identify (f : ℝ → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (hm : ∀ y, 0 ≤ y → f y ≤ f x) (hs : ∀ y, x < y → f y < f x) :
    largestMaximizer f = x := by
  apply IsGreatest.csSup_eq
  exact ⟨⟨hx, hm⟩, fun y hy => le_of_not_gt fun h => (hs y h).not_ge (hy.2 x hx)⟩

private lemma growthTail {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ) (a b : ℝ) :
    ∀ᶠ e in atTop, p (e + a) - γ * e < b := by
  obtain ⟨c, hc, hh⟩ := hp.growth
  obtain ⟨R, hR⟩ := eventually_atTop.1 hh
  filter_upwards [eventually_ge_atTop (R - a),
    eventually_gt_atTop ((c * a - b) / (γ - c))] with e he he'
  have ht := (div_lt_iff₀ (sub_pos.mpr hc)).mp he'
  nlinarith [hR (e+a) (by linarith)]

private lemma shift {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ)
    (h : ℝ → ℝ → ℝ) (s a : ℝ) (ha : 0 ≤ h s a) :
    effort1 p h γ s a = max (xstar p γ - h s a) 0 ∧
      pstar1 p h γ s a = p (max (xstar p γ) (h s a)) := by
  let x := xstar p γ
  have H : IsGreatest {t : ℝ | 0 ≤ t ∧ ∀ y, 0 ≤ y → p y - γ*y ≤ p t - γ*t} x := by
    apply optimizer
    · exact hp.diff.continuous.sub (continuous_const.mul continuous_id)
    · simpa using growthTail hp 0 (p 0)
  have strict : ∀ y, x < y → p y - γ*y < p x - γ*x := by
    intro y hy
    by_contra! hn
    exact hy.not_ge (H.2 (show y ∈ _ from ⟨H.1.1.trans hy.le, fun z hz => (H.1.2 z hz).trans hn⟩))
  have E : effort1 p h γ s a = max (x - h s a) 0 := by
    rcases le_or_gt (h s a) x with hl | hl
    · rw [max_eq_left (by linarith : 0 ≤ x - h s a)]
      apply identify _ _ (by linarith)
      · intro y hy
        rw [sub_add_cancel]
        linarith [H.1.2 (y+h s a) (add_nonneg hy ha)]
      · intro y hy
        rw [sub_add_cancel]
        linarith [strict (y+h s a) (by linarith)]
    · rw [max_eq_right (by linarith : x - h s a ≤ 0)]
      have dec : ∀ y, 0 < y → p (y+h s a) - γ*y < p (0+h s a) - γ*0 := by
        intro y hy
        have hi := hp.concave.slope_anti_adjacent H.1.1 (show y+h s a ∈ Ici 0 from add_nonneg hy.le ha)
          hl (by linarith)
        have hd : (p (h s a) - p x) / (h s a - x) < γ :=
          (div_lt_iff₀ (sub_pos.mpr hl)).2 (by linarith [strict _ hl])
        have hlt := (div_lt_iff₀ (by linarith : 0 < y+h s a-h s a)).1 (hi.trans_lt hd)
        rw [zero_add]
        linarith
      apply identify _ _ le_rfl _ dec
      intro y hy
      rcases hy.eq_or_lt with rfl | hy
      · exact le_rfl
      · exact (dec y hy).le
  refine ⟨E, ?_⟩
  unfold pstar1
  rw [E, ← max_add_add_right, sub_add_cancel, zero_add]

private lemma sorted {N : ℕ} {s : ℕ → ℝ} (hs : ∀ i, 1 ≤ i → i < N → s i ≤ s (i+1))
    {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) (hk : k ≤ N) : s i ≤ s k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih => exact (ih (by omega)).trans (hs k (by omega) (by omega))

private lemma splitSum {m N : ℕ} (hm : 1 ≤ m) (hn : m < N) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc 1 N, f i) = (∑ i ∈ Finset.Icc 1 m, f i) + ∑ i ∈ Finset.Icc (m+1) N, f i := by
  simpa only [Finset.Ico_add_one_right_eq_Icc] using
    (Finset.sum_Ico_consecutive f (show 1 ≤ m+1 by omega) (show m+1 ≤ N+1 by omega)).symm

private lemma midValue {p : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {γ : ℝ} {lam : ℝ → ℝ} {μ : ℝ}
    {N : ℕ} {s : ℕ → ℝ} (hp : IsProductionFn p γ) (hh : IsInteraction h)
    (hl : IsTransition lam) (hμ : 0 < μ) (hS : IsSkillSet N s) {m : ℕ} (hm : 1 ≤ m) (hn : m < N)
    {a : ℝ} (ha : 0 ≤ a) (hlo : h (s m) a ≤ xstar p γ) (hhi : xstar p γ ≤ h (s (m+1)) a) :
    let X := xstar p γ
    let D := Dden h lam X μ N s m a
    0 < D ∧ prodSS p h γ lam μ N s a = p X +
      (∑ i ∈ Finset.Icc (m+1) N, Bcoef lam i m / μ^(i-1) * (p (h (s i) a)-p X)) / D := by
  intro X D
  let I := Finset.Icc 1 m
  let J := Finset.Icc (m+1) N
  let R := fun i => lam (effort1 p h γ (s i) a)
  let W := fun k => ∏ i ∈ Finset.Ico 1 k, R i / μ
  let L := fun i => Acoef h lam X s i m a / μ^(i-1)
  let U := fun i => Bcoef lam i m / μ^(i-1)
  let C := ∏ i ∈ I, R i
  have hs (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ N) : 0 ≤ s i := hS.2.1.trans
    (sorted (fun j hj hj' => (hS.2.2 j hj hj').le) le_rfl h1 h2)
  have hs' (i j : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ j) (h3 : j ≤ N) : h (s i) a ≤ h (s j) a :=
    (hh.mono_s a ha).monotoneOn (hs i h1 (h2.trans h3)) (hs j (h1.trans h2) h3)
      (sorted (fun k hk hk' => (hS.2.2 k hk hk').le) h1 h2 h3)
  have lo (i : ℕ) (hi : i ∈ I) : R i = lam (X-h (s i) a) ∧ pstar1 p h γ (s i) a = p X ∧ 0 < R i := by
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hi
    have hle := (hs' i m h1 h2 hn.le).trans hlo
    obtain ⟨he,hp'⟩ := shift hp h (s i) a (hh.nonneg _ _ (hs i h1 (h2.trans hn.le)) ha)
    unfold R
    rw [he,hp',max_eq_left (sub_nonneg.2 hle),max_eq_left hle]
    exact ⟨rfl,rfl,hl.pos _ (sub_nonneg.2 hle)⟩
  have hi (i : ℕ) (hj : i ∈ J) : R i = lam 0 ∧ pstar1 p h γ (s i) a = p (h (s i) a) := by
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hj
    have hle := hhi.trans (hs' _ i (by omega) h1 h2)
    obtain ⟨he,hp'⟩ := shift hp h (s i) a (hh.nonneg _ _ (hs i (by omega) h2) ha)
    unfold R
    rw [he,hp',max_eq_right (sub_nonpos.2 hle),max_eq_right hle]
    exact ⟨rfl,rfl⟩
  have hc : 0 < C := Finset.prod_pos fun i hi => (lo i hi).2.2
  have w (k : ℕ) : W k = (∏ i ∈ Finset.Ico 1 k, R i) / μ^(k-1) := by
    simp [W,Finset.prod_div_distrib]
  have wl (k : ℕ) (hk : k ∈ I) : W k = C * L k ∧ 0 < L k := by
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hk
    have sub (i : ℕ) (hi : i ∈ Finset.Icc k m) : i ∈ I := Finset.mem_Icc.mpr
      ⟨h1.trans (Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2⟩
    have he : Acoef h lam X s k m a = 1 / ∏ i ∈ Finset.Icc k m, R i := by
      unfold Acoef
      rw [Finset.prod_congr (s₁ := Finset.Icc k m) (s₂ := Finset.Icc k m) rfl
        (fun i hi => (lo i (sub i hi)).1)]
    have hr : 0 < ∏ i ∈ Finset.Icc k m, R i := Finset.prod_pos (fun i hi => (lo i (sub i hi)).2.2)
    have he' : (∏ i ∈ Finset.Ico 1 k, R i) * (∏ i ∈ Finset.Icc k m, R i) = C := by
      simpa only [Finset.Ico_add_one_right_eq_Icc] using
        Finset.prod_Ico_consecutive R h1 (show k ≤ m+1 by omega)
    unfold L
    rw [he,w,← he']
    exact ⟨by field_simp,div_pos (one_div_pos.2 hr) (pow_pos hμ _)⟩
  have wu (k : ℕ) (hk : k ∈ J) : W k = C * U k ∧ 0 < U k := by
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hk
    have hr : (∏ i ∈ Finset.Ico (m+1) k, R i) = Bcoef lam k m := by
      calc
        _ = ∏ _i ∈ Finset.Ico (m+1) k, lam 0 := Finset.prod_congr rfl fun i hi' =>
          (hi i (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hi').1,(Finset.mem_Ico.mp hi').2.le.trans h2⟩)).1
        _ = _ := by simp [Bcoef,Nat.sub_sub]
    have he : (∏ i ∈ Finset.Ico 1 k, R i) = C * Bcoef lam k m := by
      rw [← hr,← Finset.prod_Ico_consecutive R (by omega : 1 ≤ m+1) h1,Finset.Ico_add_one_right_eq_Icc]
    unfold U
    rw [w,he]
    exact ⟨by ring, div_pos (pow_pos (hl.pos _ le_rfl) _) (pow_pos hμ _)⟩
  have dpos : 0 < D := add_pos (Finset.sum_pos (fun i h => (wl i h).2)
    ⟨m,Finset.mem_Icc.mpr ⟨hm,le_rfl⟩⟩) (Finset.sum_pos (fun i h => (wu i h).2)
      ⟨m+1,Finset.mem_Icc.mpr ⟨le_rfl,hn⟩⟩)
  have total : ∑ i ∈ Finset.Icc 1 N, W i = C * D := by
    rw [splitSum hm hn]
    change _ = C * ((∑ i ∈ I, L i) + ∑ i ∈ J, U i)
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i h => (wl i h).1)
      (Finset.sum_congr rfl fun i h => (wu i h).1)
  refine ⟨dpos,?_⟩
  let P := fun i => pstar1 p h γ (s i) a
  have aux : (∑ i ∈ Finset.Icc 1 N, W i * (P i-p X)) =
      C * ∑ i ∈ J, U i * (p (h (s i) a)-p X) := by
    rw [splitSum hm hn,Finset.sum_eq_zero (s:=I) (by
      intro i h
      unfold P
      rw [(lo i h).2.1,sub_self,mul_zero]),zero_add,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hh'
    unfold P
    rw [(hi i hh').2,(wu i hh').1,mul_assoc]
  simp_rw [show ∀ i, W i * (P i-p X) = W i*P i - W i*p X from fun i => mul_sub _ _ _] at aux
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,total] at aux
  change (∑ i ∈ Finset.Icc 1 N, W i / (∑ j ∈ Finset.Icc 1 N, W j) * P i) =
    p X + (∑ i ∈ J, U i * (p (h (s i) a)-p X))/D
  rw [total]
  simp only [div_mul_eq_mul_div,← Finset.sum_div]
  field_simp
  linarith only [aux]

theorem solution (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (γ : ℝ) (lam : ℝ → ℝ) (μ : ℝ) (N : ℕ)
    (s : ℕ → ℝ) (hγ : 0 < γ) (hp : IsProductionFn p γ) (hh : IsInteraction h)
    (hlam : IsTransition lam) (hμ : 0 < μ) (hS : IsSkillSet N s)
    (m : ℕ) (hm1 : 1 ≤ m) (hmN : m < N) (a : ℝ) (ha : a ∈ Imid h (xstar p γ) N s m) :
    HasDerivWithinAt (prodSS p h γ lam μ N s) (derivFormula p h lam (xstar p γ) μ N s m a)
      (Imid h (xstar p γ) N s m) a := by
  let X := xstar p γ
  let D := Dden h lam X μ N s m
  let F := fun a => ∑ i ∈ Finset.Icc (m+1) N, Bcoef lam i m / μ^(i-1) * (p (h (s i) a)-p X)
  have eq (z : ℝ) (hz : z ∈ Imid h X N s m) : 0 < D z ∧
      prodSS p h γ lam μ N s z = p X + F z / D z := by
    simp only [Imid,if_neg (by omega : m ≠ 0),if_neg hmN.ne,mem_setOf_eq] at hz
    exact midValue hp hh hlam hμ hS hm1 hmN hz.1 hz.2.1.le hz.2.2
  have hD := (eq a ha).1
  have he := ha
  simp only [Imid,if_neg (by omega : m ≠ 0),if_neg hmN.ne,mem_setOf_eq] at he
  have hd (k : ℕ) (hk : k ∈ Finset.Icc 1 m) : DifferentiableAt ℝ (Acoef h lam X s k m) a := by
    unfold Acoef
    apply DifferentiableAt.div (differentiableAt_const _)
    · have hl := hlam.diff
      have hh' := hh.diff_a
      fun_prop
    · apply ne_of_gt
      apply Finset.prod_pos
      intro i hi
      obtain ⟨hk1,hkm⟩ := Finset.mem_Icc.mp hk
      obtain ⟨hki,him⟩ := Finset.mem_Icc.mp hi
      have hsi := hS.2.1.trans (sorted (fun j hj hj' => (hS.2.2 j hj hj').le)
        le_rfl (hk1.trans hki) (him.trans hmN.le))
      have hsm := sorted (fun j hj hj' => (hS.2.2 j hj hj').le) (hk1.trans hki) him hmN.le
      exact hlam.pos _ (sub_nonneg.2 (((hh.mono_s a he.1).monotoneOn hsi (hsi.trans hsm) hsm).trans he.2.1.le))
  have den : HasDerivAt D (∑ k ∈ Finset.Icc 1 m, deriv (Acoef h lam X s k m) a / μ^(k-1)) a := by
    have h := HasDerivAt.fun_sum (u:=Finset.Icc 1 m) (fun i hi => (hd i hi).hasDerivAt.div_const (μ^(i-1)))
    exact h.add_const _
  have num : HasDerivAt F (∑ i ∈ Finset.Icc (m+1) N, Bcoef lam i m / μ^(i-1) *
      deriv (fun b => p (h (s i) b)) a) a := by
    apply HasDerivAt.fun_sum (A:=fun i z => Bcoef lam i m / μ^(i-1) * (p (h (s i) z)-p X))
    intro i hi
    have ht : Differentiable ℝ (fun b => p (h (s i) b)) := hp.diff.comp (hh.diff_a _)
    exact ((ht a).hasDerivAt.sub_const (p X)).const_mul _
  have ht : HasDerivAt (fun z => p X + F z / D z) (derivFormula p h lam X μ N s m a) a := by
    convert! ((num.div den hD.ne').const_add (p X)) using 1
    unfold derivFormula
    rw [one_div,div_eq_mul_inv,mul_comm]
  exact ht.hasDerivWithinAt.congr (fun z hz => (eq z hz).2) (eq a ha).2
