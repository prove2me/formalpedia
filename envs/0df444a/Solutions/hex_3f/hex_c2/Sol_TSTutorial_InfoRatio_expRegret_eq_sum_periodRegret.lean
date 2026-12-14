-- Prove2me | solution 1 for TSTutorial.InfoRatio.expRegret_eq_sum_periodRegret
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:33.060375+00:00
-- url     : https://prove2.me/submissions/57b4028d-a464-4f37-8dcc-3740ecac0e00

import Mathlib
import Definitions.hex_f1.hex_15.Def_TSTutorial_InfoRatio_Setting

open MeasureTheory TSTutorial.InfoRatio

section

variable {X Y Θ : Type} [Fintype X] [Fintype Y] [MeasurableSpace Θ]
  (M : Model X Y Θ) (π : Policy X Y)

private lemma lik_snoc (θ : Θ) {n : ℕ} (h : Hist X Y n) (z : X × Y) :
    lik M π (n + 1) θ (Fin.snoc (α := fun _ => X × Y) h z) =
      lik M π n θ h * (π n h z.1 * M.q θ z.1 z.2) := by
  have hp (s : ℕ) (hs : s ≤ n) :
      histPrefix (Fin.snoc (α := fun _ => X × Y) h z) s (Nat.le.step hs) =
        histPrefix h s hs := by
    funext i
    exact Fin.snoc_castSucc (α := fun _ => X × Y) z h (Fin.castLE hs i)
  rw [lik, lik, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_) ?_
  · rw [hp i i.isLt.le]
  · rw [hp n le_rfl]
    rfl

private lemma sum_snoc {n : ℕ} (f : Hist X Y (n + 1) → ℝ) :
    ∑ h, f h = ∑ h : Hist X Y n, ∑ z : X × Y, f (Fin.snoc (α := fun _ => X × Y) h z) := by
  rw [← Fintype.sum_prod_type_right' (fun z : X × Y => fun h : Hist X Y n =>
    f (Fin.snoc (α := fun _ => X × Y) h z))]
  exact ((Fin.snocEquiv (n := n) (fun _ => X × Y)).sum_comp f).symm

-- Repeatedly remove the last action and outcome, leaving the action at s unchanged.
private lemma marginal_action (hπ : IsPolicy π) (θ : Θ) (g : X → ℝ)
    (s n : ℕ) (hs : s + 1 ≤ n) :
    (∑ h : Hist X Y n, lik M π n θ h * g (h ⟨s, hs⟩).1) =
      ∑ h : Hist X Y (s + 1), lik M π (s + 1) θ h * g (h (Fin.last s)).1 := by
  induction hs with
  | refl => rfl
  | @step n hsn ih =>
    refine Eq.trans ?_ ih
    rw [sum_snoc]
    refine Finset.sum_congr rfl fun h _ => ?_
    change (∑ z : X × Y, lik M π (n + 1) θ (Fin.snoc (α := fun _ => X × Y) h z) *
      g (Fin.snoc (α := fun _ => X × Y) h z (Fin.castSucc (⟨s, hsn⟩ : Fin n))).1) = _
    simp only [lik_snoc, Fin.snoc_castSucc]
    rw [← Finset.sum_mul, ← Finset.mul_sum, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, M.q_sum_one, mul_one, hπ.2]
    rw [mul_one]

private lemma prob_norm_le_one {A : Type} [Fintype A] (p : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) (a : A) : ‖p a‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (hp a), ← hs]
  exact Finset.single_le_sum (fun b _ => hp b) (Finset.mem_univ a)

private lemma integrable_period (hπ : IsPolicy π) (s : ℕ) :
    Integrable (fun θ => ∑ h : Hist X Y (s + 1),
      lik M π (s + 1) θ h *
        (mu M.q M.r (M.xStar θ) θ - mu M.q M.r (h (Fin.last s)).1 θ)) M.P := by
  let _ := M.P_prob
  have hq (θ : Θ) (x : X) (y : Y) : ‖M.q θ x y‖ ≤ 1 :=
    prob_norm_le_one _ (M.q_nonneg θ x) (M.q_sum_one θ x) y
  have hmu (x : X) : Integrable (mu M.q M.r x) M.P := by
    unfold mu
    refine integrable_finsetSum _ fun y _ => Integrable.mul_const ?_ _
    exact Integrable.of_bound (M.q_measurable x y).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun θ => hq θ x y)
  have hstar : Integrable (fun θ => mu M.q M.r (M.xStar θ) θ) M.P := by
    classical
    have heq : (fun θ => mu M.q M.r (M.xStar θ) θ) =
        fun θ => ∑ a : X, (M.xStar ⁻¹' {a}).indicator (mu M.q M.r a) θ := by
      funext θ
      simp [Set.indicator]
    rw [heq]
    exact integrable_finsetSum _ fun a _ => (hmu a).indicator (M.xStar_measurable a)
  refine integrable_finsetSum _ fun h _ => ?_
  refine (hstar.sub (hmu (h (Fin.last s)).1)).bdd_mul (c := 1) ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold lik
    exact Finset.measurable_prod _ fun i _ =>
      measurable_const.mul (M.q_measurable (h i).1 (h i).2)
  · refine Filter.Eventually.of_forall fun θ => ?_
    rw [lik, norm_prod]
    refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [norm_mul]
    exact mul_le_one₀ (prob_norm_le_one _ (hπ.1 _ _) (hπ.2 _ _) _) (norm_nonneg _)
      (hq θ _ _)

end

theorem solution {X Y Θ : Type} [Fintype X] [Fintype Y]
    [MeasurableSpace Θ] (M : Model X Y Θ) (π : Policy X Y) (hπ : IsPolicy π) (T : ℕ) :
    expRegret M π T = ∑ s : Fin T, periodRegret M π s := by
  unfold expRegret periodRegret
  rw [← integral_finsetSum _ (fun s _ => integrable_period M π hπ s.val)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => marginal_action M π hπ θ
    (fun x => mu M.q M.r (M.xStar θ) θ - mu M.q M.r x θ) s.val T s.isLt
