-- Prove2me | solution 1 for MultiCorrectPAC.Demo.lemma_37
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:39:09.471412+00:00
-- url     : https://prove2.me/submissions/744b6143-f70e-4c83-9f2a-67278e3601bd

import Mathlib
import Definitions.hex_25.hex_3b.Def_MultiCorrectPAC_Demo_Hypotheses
import Definitions.hex_3e.hex_0a.Def_MultiCorrectPAC_Demo_Learning

section
open MeasureTheory
open scoped ENNReal

namespace MultiCorrectPAC.Demo

namespace Dev.L37

open Classical in
noncomputable def pick {Y : Type*} [Nonempty Y] (o : Option (Finset Y)) : Y :=
  match o with
  | some s => if h : s.Nonempty then h.choose else Classical.arbitrary Y
  | none => Classical.arbitrary Y

theorem pick_mem {Y : Type*} [Nonempty Y] (s : Finset Y) (h : s.Nonempty) : pick (some s) ∈ s := by
  classical
  simp only [pick, dif_pos h]
  exact h.choose_spec

/-- the pointwise bound of the error against `g` by the errors against the `hs a`. -/
theorem loss_le {X Y : Type*} (P : PMF X) (g : Hyp X Y) (r : ℕ) (hs : Fin r → Hyp X Y)
    (hg : ∀ x, g x = none ∨ ∃ A : Finset Y, g x = some A ∧ A.Nonempty ∧
      ∀ y, y ∈ A ↔ ∀ a, IsCorrect (hs a) x y)
    (hsupp : SupportedIn P g) (pred : X → Y) :
    predLoss P g pred ≤ ∑ a, predLoss P (hs a) pred := by
  classical
  unfold predLoss
  simp only [PMF.toOuterMeasure_apply]
  rw [← Summable.tsum_finsetSum (fun j _ => ENNReal.summable)]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : P x = 0
  · simp [Set.indicator_apply, hx]
  by_cases hi : IsInvalid g x (pred x)
  · rw [Set.indicator_of_mem (s := {x | IsInvalid g x (pred x)}) hi]
    obtain ⟨A, hxA, hyA⟩ := hi
    have hsx := hsupp x hx
    rcases hg x with h0 | ⟨A', hA'x, hne, hiff⟩
    · exact absurd h0 hsx
    · rw [hxA] at hA'x; cases hA'x
      have : ∃ a, ¬ IsCorrect (hs a) x (pred x) := by
        by_contra hall
        push_neg at hall
        exact hyA ((hiff _).2 hall)
      obtain ⟨a, ha⟩ := this
      obtain ⟨y, hy⟩ := hne
      obtain ⟨B, hB, -⟩ := (hiff y).1 hy a
      have hinv : IsInvalid (hs a) x (pred x) := ⟨B, hB, fun hmem => ha ⟨B, hB, hmem⟩⟩
      calc P x = ({x | IsInvalid (hs a) x (pred x)} : Set X).indicator (⇑P) x := by
            rw [Set.indicator_of_mem (s := {x | IsInvalid (hs a) x (pred x)}) hinv]
        _ ≤ _ := Finset.single_le_sum (f := fun a => ({x | IsInvalid (hs a) x (pred x)} : Set X).indicator (⇑P) x)
              (fun _ _ => zero_le) (Finset.mem_univ a)
  · rw [Set.indicator_of_notMem (s := {x | IsInvalid g x (pred x)}) hi]; exact zero_le


noncomputable def demoOf {X Y : Type*} [Nonempty Y] (P : PMF X) (g : Hyp X Y) : PMF (X × Y) :=
  P.map (fun x => (x, pick (g x)))

theorem demoOf_fst {X Y : Type*} [Nonempty Y] (P : PMF X) (g : Hyp X Y) :
    (demoOf P g).map Prod.fst = P := by
  unfold demoOf
  rw [PMF.map_comp]
  exact PMF.map_id P

theorem demoOf_apply {X Y : Type*} [Nonempty Y] (P : PMF X) (g : Hyp X Y) (x : X) :
    demoOf P g (x, pick (g x)) = P x := by
  classical
  unfold demoOf
  rw [PMF.map_apply, tsum_eq_single x]
  · simp
  · intro x' hx'
    have : (x, pick (g x)) ≠ (x', pick (g x')) := fun h => hx' (by simpa using (congrArg Prod.fst h).symm)
    simp [this]

theorem oneFail_eq {X Y : Type*} [Nonempty Y] (P : PMF X) (g h' : Hyp X Y) {m : ℕ} (ε : ℝ)
    (A : Learner (X × Y) X Y m) :
    oneFailProb (demoOf P g) h' ε A =
      ∑' xs : Fin m → X, (∏ i, P (xs i)) *
        volume {ω | ENNReal.ofReal ε <
          predLoss P h' (A.run (fun i => (xs i, pick (g (xs i)))) ω)} := by
  classical
  unfold oneFailProb
  rw [demoOf_fst]
  let e : (Fin m → X) → (Fin m → X × Y) := fun xs i => (xs i, pick (g (xs i)))
  have he : Function.Injective e := by
    intro a b hab
    funext i
    exact congrArg Prod.fst (congrFun hab i)
  rw [← he.tsum_eq (f := fun σ : Fin m → X × Y => (∏ i, demoOf P g (σ i)) *
      volume {ω | ENNReal.ofReal ε < predLoss P h' (A.run σ ω)})]
  · congr 1; funext xs
    simp only [e, demoOf_apply]
  · intro σ hσ
    simp only [Function.mem_support] at hσ
    have hne : ∀ i, demoOf P g (σ i) ≠ 0 := by
      intro i h0
      apply hσ
      rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, zero_mul]
    have : ∀ i, ∃ x, σ i = (x, pick (g x)) := by
      intro i
      have := (PMF.mem_support_iff _ _).2 (hne i)
      unfold demoOf at this
      rw [PMF.mem_support_map_iff] at this
      obtain ⟨x, -, hx⟩ := this
      exact ⟨x, hx.symm⟩
    choose xs hxs using this
    exact ⟨xs, funext fun i => (hxs i).symm⟩


theorem compat_demo {X Y : Type*} [Nonempty Y] (P : PMF X) (g : Hyp X Y) (r : ℕ)
    (hs : Fin r → Hyp X Y)
    (hg : ∀ x, g x = none ∨ ∃ A : Finset Y, g x = some A ∧ A.Nonempty ∧
      ∀ y, y ∈ A ↔ ∀ a, IsCorrect (hs a) x y)
    (hsupp : SupportedIn P g) (a : Fin r) : Compatible (hs a) (demoOf P g) := by
  intro p hp
  have : p ∈ (demoOf P g).support := (PMF.mem_support_iff _ _).2 hp
  unfold demoOf at this
  rw [PMF.mem_support_map_iff] at this
  obtain ⟨x, hx, rfl⟩ := this
  have hx' : P x ≠ 0 := (PMF.mem_support_iff _ _).1 hx
  rcases hg x with h0 | ⟨A, hAx, hne, hiff⟩
  · exact absurd h0 (hsupp x hx')
  · simp only []
    rw [hAx]
    exact (hiff _).1 (by simpa using pick_mem A hne) a

theorem full_of_one {X Y : Type*} [Nonempty Y] (H : Set (Hyp X Y)) (R : ℕ) (hR : 1 ≤ R)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (m : ℕ) (hw : OneWorks H (ε / R) (δ / R) m) :
    FullWorks (interClass R H) ε δ m := by
  classical
  obtain ⟨A, hA⟩ := hw
  refine ⟨⟨fun σ ω => A.run (fun i => ((σ i).1, pick (σ i).2)) ω,
    fun σ x y => A.measurable_run _ x y⟩, ?_⟩
  intro g hgI P hsupp
  obtain ⟨r, hr1, hrR, hs, hsH, hgx⟩ := hgI
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hmulε : (R : ℝ≥0∞) * ENNReal.ofReal (ε / R) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  have hmulδ : (R : ℝ≥0∞) * ENNReal.ofReal (δ / R) = ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  have hrR' : (r : ℝ≥0∞) ≤ R := by exact_mod_cast hrR
  unfold fullFailProb
  simp only []
  -- pointwise union bound
  have hunion : ∀ xs : Fin m → X,
      volume {ω | ENNReal.ofReal ε <
        predLoss P g (A.run (fun i => (xs i, pick (g (xs i)))) ω)} ≤
      ∑ a : Fin r, volume {ω | ENNReal.ofReal (ε / R) <
        predLoss P (hs a) (A.run (fun i => (xs i, pick (g (xs i)))) ω)} := by
    intro xs
    refine le_trans (measure_mono ?_) (measure_iUnion_fintype_le _ _)
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    by_contra hnone
    push_neg at hnone
    have h1 := loss_le P g r hs hgx hsupp (A.run (fun i => (xs i, pick (g (xs i)))) ω)
    have h2 : ∑ a, predLoss P (hs a) (A.run (fun i => (xs i, pick (g (xs i)))) ω) ≤
        r • ENNReal.ofReal (ε / R) := by
      have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin r))
        (fun a => predLoss P (hs a) (A.run (fun i => (xs i, pick (g (xs i)))) ω))
        (ENNReal.ofReal (ε / R)) (fun a _ => hnone a)
      simpa using this
    have h3 : r • ENNReal.ofReal (ε / R) ≤ ENNReal.ofReal ε := by
      rw [nsmul_eq_mul, ← hmulε]; gcongr
    exact absurd (lt_of_lt_of_le hω (h1.trans (h2.trans h3))) (lt_irrefl _)
  calc _ ≤ ∑' xs : Fin m → X, (∏ i, P (xs i)) * ∑ a : Fin r, volume {ω | ENNReal.ofReal (ε / R) <
        predLoss P (hs a) (A.run (fun i => (xs i, pick (g (xs i)))) ω)} := by
        refine ENNReal.tsum_le_tsum fun xs => ?_
        gcongr
        exact hunion xs
    _ = ∑ a : Fin r, ∑' xs : Fin m → X, (∏ i, P (xs i)) * volume {ω | ENNReal.ofReal (ε / R) <
        predLoss P (hs a) (A.run (fun i => (xs i, pick (g (xs i)))) ω)} := by
        simp only [Finset.mul_sum]
        rw [Summable.tsum_finsetSum (fun j _ => ENNReal.summable)]
    _ = ∑ a : Fin r, oneFailProb (demoOf P g) (hs a) (ε / R) A := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [oneFail_eq]
    _ ≤ ∑ a : Fin r, ENNReal.ofReal (δ / R) := by
        refine Finset.sum_le_sum fun a _ => ?_
        exact hA (hs a) (hsH a) _ (compat_demo P g r hs hgx hsupp a)
    _ = r * ENNReal.ofReal (δ / R) := by simp
    _ ≤ R * ENNReal.ofReal (δ / R) := by gcongr
    _ = ENNReal.ofReal δ := hmulδ

end Dev.L37

theorem chk_lemma_37 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {X Y : Type*} [Countable X] [Nonempty X] [Countable Y]
    [Nonempty Y] (H : Set (Hyp X Y)) (hH : IsClass ℓ H) (R : ℕ) (hR : 1 ≤ R) (ε δ : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    mFull (interClass R H) ε δ ≤ mOne H (ε / R) (δ / R) := by
  unfold mOne mFull
  refine le_iInf₂ fun m hm => ?_
  exact iInf₂_le_of_le m (Dev.L37.full_of_one H R hR ε δ hε0 hδ0 m hm) le_rfl


end MultiCorrectPAC.Demo
end

theorem solution : type_of% @MultiCorrectPAC.Demo.chk_lemma_37 := @MultiCorrectPAC.Demo.chk_lemma_37
