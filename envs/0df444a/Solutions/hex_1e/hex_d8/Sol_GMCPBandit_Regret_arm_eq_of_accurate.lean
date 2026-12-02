-- Prove2me | solution 1 for GMCPBandit.Regret.arm_eq_of_accurate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:09:04.972323+00:00
-- url     : https://prove2.me/submissions/4fea584d-cf4e-49a7-a8f3-807857dd126f

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm
import Theorems.hex_76.hex_30.Thm_GMCPBandit_Regret_banditStep_eq_of_accurate

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

private lemma aa_estOn_congr {d : ℕ} (sel : WLSelector d) (lam a : ℝ) (S : Finset ℕ)
    (x x' : ℕ → Fin d → ℝ) (y y' : ℕ → ℝ) (h : ∀ s ∈ S, x s = x' s ∧ y s = y' s) :
    estOn sel lam a S x y = estOn sel lam a S x' y' := by
  unfold estOn
  split_ifs with hS
  · rfl
  · have : (fun i => (x (S.orderEmbOfFin rfl i), y (S.orderEmbOfFin rfl i))) =
        (fun i => (x' (S.orderEmbOfFin rfl i), y' (S.orderEmbOfFin rfl i))) := by
      funext i
      have hm := S.orderEmbOfFin_mem rfl i
      rw [(h _ hm).1, (h _ hm).2]
    rw [this]

private lemma aa_hist_stable {d K : ℕ} [NeZero K] (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (sel : WLSelector d)
    (tb : ArgmaxRule K) (θ : AlgParams) (x : ℕ → Fin d → ℝ) (r : ℕ → Fin K → ℝ)
    (v : ℕ → ℝ) (u : ℕ → Fin K) (t : ℕ) :
    ∀ s, s ≤ t → armHistory ν g sel tb θ x r v u t s = armHistory ν g sel tb θ x r v u s s := by
  induction t with
  | zero => intro s hs; rw [Nat.le_zero.mp hs]
  | succ t ih =>
    intro s hs
    by_cases h : s = t + 1
    · rw [h]
    · rw [armHistory.eq_2, Function.update_of_ne h]
      exact ih s (by omega)

private lemma aa_randomSet_congr1 {K : ℕ} (t0 : ℝ) (v v' : ℕ → ℝ) (u u' : ℕ → Fin K) (k : Fin K) (t : ℕ)
    (h : ∀ s, 1 ≤ s → s ≤ t → v s = v' s ∧ u s = u' s) :
    randomSet t0 v u k t = randomSet t0 v' u' k t := by
  classical
  unfold randomSet explore
  refine Finset.filter_congr fun s hs => ?_
  have := h s (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2
  rw [this.1, this.2]

private lemma aa_wholeSet_congr1 {K : ℕ} (p p' : ℕ → Fin K) (k : Fin K) (t : ℕ)
    (h : ∀ s, 1 ≤ s → s ≤ t → p s = p' s) : wholeSet p k t = wholeSet p' k t := by
  classical
  unfold wholeSet
  refine Finset.filter_congr fun s hs => ?_
  rw [h s (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2]

private lemma aa_mem_randomSet {K : ℕ} (t0 : ℝ) (v : ℕ → ℝ) (u : ℕ → Fin K) (k : Fin K) (t : ℕ) :
    ∀ s ∈ randomSet t0 v u k t, 1 ≤ s ∧ s ≤ t := by
  classical
  intro s hs; unfold randomSet at hs; exact Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1

private lemma aa_mem_wholeSet {K : ℕ} (p : ℕ → Fin K) (k : Fin K) (t : ℕ) :
    ∀ s ∈ wholeSet p k t, 1 ≤ s ∧ s ≤ t := by
  classical
  intro s hs; unfold wholeSet at hs; exact Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1

private lemma aa_banditStep_congr1 {d K : ℕ} (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (sel : WLSelector d)
    (tb : ArgmaxRule K) (θ : AlgParams) (t : ℕ) (ht : 1 ≤ t) (x x' : ℕ → Fin d → ℝ)
    (y y' : ℕ → ℝ) (v v' : ℕ → ℝ) (u u' : ℕ → Fin K) (p p' : ℕ → Fin K)
    (hx : ∀ s, 1 ≤ s → s ≤ t → x s = x' s) (hy : ∀ s, 1 ≤ s → s + 1 ≤ t → y s = y' s)
    (hv : ∀ s, 1 ≤ s → s ≤ t → v s = v' s) (hu : ∀ s, 1 ≤ s → s ≤ t → u s = u' s)
    (hp : ∀ s, 1 ≤ s → s + 1 ≤ t → p s = p' s) :
    banditStep ν g sel tb θ t x y v u p = banditStep ν g sel tb θ t x' y' v' u' p' := by
  have hR : ∀ k, randomSet θ.t0 v u k (t - 1) = randomSet θ.t0 v' u' k (t - 1) := fun k =>
    aa_randomSet_congr1 _ _ _ _ _ k _ (fun s h1 hs => ⟨hv s h1 (by omega), hu s h1 (by omega)⟩)
  have hW : ∀ k, wholeSet p k (t - 1) = wholeSet p' k (t - 1) := fun k =>
    aa_wholeSet_congr1 _ _ k _ (fun s h1 hs => hp s h1 (by omega))
  have hβr : ∀ k, estOn sel (lam1 θ.lam10 d (t - 1)) θ.a (randomSet θ.t0 v u k (t - 1)) x y =
      estOn sel (lam1 θ.lam10 d (t - 1)) θ.a (randomSet θ.t0 v' u' k (t - 1)) x' y' := by
    intro k
    rw [hR k]
    refine aa_estOn_congr _ _ _ _ _ _ _ _ (fun s hs => ?_)
    have h1 := aa_mem_randomSet _ _ _ _ _ s hs
    exact ⟨hx s h1.1 (by omega), hy s h1.1 (by omega)⟩
  have hβw : ∀ k, estOn sel (lam2 θ.lam20 d (t - 1)) θ.a (wholeSet p k (t - 1)) x y =
      estOn sel (lam2 θ.lam20 d (t - 1)) θ.a (wholeSet p' k (t - 1)) x' y' := by
    intro k
    rw [hW k]
    refine aa_estOn_congr _ _ _ _ _ _ _ _ (fun s hs => ?_)
    have h1 := aa_mem_wholeSet _ _ _ s hs
    exact ⟨hx s h1.1 (by omega), hy s h1.1 (by omega)⟩
  unfold banditStep explore
  simp only [hβr, hβw, hv t ht le_rfl, hu t ht le_rfl, hx t ht le_rfl]

/-- the decision at round `t + 1` is one step of the algorithm on the history -/
private lemma aa_arm_step {Ω : Type*} {d K : ℕ} [NeZero K] (ν : Measure ℝ) (g : ℝ → ℝ → ℝ)
    (sel : WLSelector d) (tb : ArgmaxRule K) (θ : AlgParams)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (ω : Ω) (t : ℕ) :
    arm ν g sel tb θ X R V A ω (t + 1) =
      banditStep ν g sel tb θ (t + 1) (fun s => X s ω)
        (fun s => R s ω (arm ν g sel tb θ X R V A ω s)) (fun s => V s ω) (fun s => A s ω)
        (armHistory ν g sel tb θ (fun s => X s ω) (fun s => R s ω) (fun s => V s ω)
          (fun s => A s ω) t) := by
  unfold arm
  rw [armHistory.eq_2, Function.update_self]
  refine aa_banditStep_congr1 ν g sel tb θ (t + 1) (by omega) _ _ _ _ _ _ _ _ _ _
    (fun _ _ _ => rfl) (fun s h1 hs => ?_) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  rw [aa_hist_stable ν g sel tb θ _ _ _ _ t s (by omega)]

private lemma aa_arm_explore {Ω : Type*} {d K : ℕ} [NeZero K] (ν : Measure ℝ) (g : ℝ → ℝ → ℝ)
    (sel : WLSelector d) (tb : ArgmaxRule K) (θ : AlgParams)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (ω : Ω) (s : ℕ) (hs : 1 ≤ s) (hexp : explore θ.t0 (fun s => V s ω) s) :
    arm ν g sel tb θ X R V A ω s = A s ω := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  rw [aa_arm_step]
  unfold banditStep
  simp [hexp]

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {Ω : Type*} {d K : ℕ} [NeZero K] (𝒳 : Set (Fin d → ℝ))
    (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (sel : WLSelector d)
    (tb : ArgmaxRule K) (htb : IsArgmaxRule tb) (θ : AlgParams)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (ω : Ω) (t : ℕ) (k : Fin K) (hexp : ¬ explore θ.t0 (fun s => V s ω) (t + 1))
    (hU : X (t + 1) ω ∈ optRegion 𝒳 ν g β θ.h k)
    (hacc : ∀ j, |meanFn ν g (X (t + 1) ω ⬝ᵥ betaRandom sel θ.t0 θ.lam10 θ.a X R V A j t ω) -
      meanFn ν g (X (t + 1) ω ⬝ᵥ β j)| ≤ θ.h / 4) :
    arm ν g sel tb θ X R V A ω (t + 1) = k := by
  rw [aa_arm_step]
  refine banditStep_eq_of_accurate 𝒳 ν g β sel tb htb θ (t + 1) _ _ _ _ _ k hexp hU (fun j => ?_)
  have heq : estOn sel (lam1 θ.lam10 d (t + 1 - 1)) θ.a
      (randomSet θ.t0 (fun s => V s ω) (fun s => A s ω) j (t + 1 - 1)) (fun s => X s ω)
      (fun s => R s ω (arm ν g sel tb θ X R V A ω s)) =
      betaRandom sel θ.t0 θ.lam10 θ.a X R V A j t ω := by
    unfold betaRandom
    rw [Nat.add_sub_cancel]
    refine aa_estOn_congr _ _ _ _ _ _ _ _ (fun s hs => ⟨rfl, ?_⟩)
    have hmem := hs
    classical
    unfold randomSet at hmem
    simp only [Finset.mem_filter, Finset.mem_Icc] at hmem
    rw [aa_arm_explore ν g sel tb θ X R V A ω s hmem.1.1 hmem.2.1, hmem.2.2]
  rw [heq]
  exact hacc j

