-- Prove2me | solution 1 for RobustTrust.lp_minimax
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:40:24.539039+00:00
-- url     : https://prove2.me/submissions/961964d7-dcca-4661-a149-c065241c56c3

import Mathlib
import Definitions.hex_4e.hex_f3.Def_RobustTrust_LP
import Theorems.hex_57.hex_6c.Thm_FamousTheorems_sion_minimax_theorem
open MeasureTheory ProbabilityTheory Set
namespace RobustTrust
set_option linter.unusedSectionVars false
variable {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) [Fintype D.Θ] [Fintype D.A] {I : ℕ}
  (μs : Fin I → Belief Ω) (τw : Fin I → ℝ) (α : ℝ)

/-- `a_ij(σ) = ∑_{θ,a} u_{iθa} σ_{jθa}` -/
noncomputable def aij (σv : Fin I → D.Θ → D.A → ℝ) (i j : Fin I) : ℝ :=
  ∑ θ, ∑ a, uCoef D μs i θ a * σv j θ a

/-- dual coefficient `c_{jθa}(β)` -/
noncomputable def cco (βv : Fin I → Fin I → ℝ) (j : Fin I) (θ : D.Θ) (a : D.A) : ℝ :=
  ∑ i, τw i * (α * (if i = j then 1 else 0) + (1 - α) * βv i j) * uCoef D μs i θ a

lemma game_eq_cco (σv : Fin I → D.Θ → D.A → ℝ) (βv : Fin I → Fin I → ℝ) :
    lpGamePayoff D μs τw α σv βv = ∑ j, ∑ θ, ∑ a, cco D μs τw α βv j θ a * σv j θ a := by
  classical
  unfold lpGamePayoff cco
  have h1 : ∀ i, τw i * (α * ∑ θ, ∑ a, uCoef D μs i θ a * σv i θ a +
      (1 - α) * ∑ j, βv i j * ∑ θ, ∑ a, uCoef D μs i θ a * σv j θ a) =
      ∑ j, ∑ θ, ∑ a, τw i * (α * (if i = j then 1 else 0) + (1 - α) * βv i j) *
        uCoef D μs i θ a * σv j θ a := by
    intro i
    have : ∀ j, ∑ θ, ∑ a, τw i * (α * (if i = j then 1 else 0) + (1 - α) * βv i j) *
        uCoef D μs i θ a * σv j θ a = τw i * (α * (if i = j then 1 else 0)) *
          (∑ θ, ∑ a, uCoef D μs i θ a * σv j θ a) +
        τw i * (1 - α) * (βv i j * ∑ θ, ∑ a, uCoef D μs i θ a * σv j θ a) := by
      intro j
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro θ _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _
      ring
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    rw [← Finset.mul_sum]
    ring
  rw [Finset.sum_congr rfl fun i _ => h1 i]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro θ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_mul]


lemma game_eq_aij (σv : Fin I → D.Θ → D.A → ℝ) (βv : Fin I → Fin I → ℝ) :
    lpGamePayoff D μs τw α σv βv = ∑ i, τw i * (α * aij D μs σv i i +
      (1 - α) * ∑ j, βv i j * aij D μs σv i j) := rfl

/-- `φ(σ) = min_β L(σ, β)` -/
noncomputable def phiF (hI : (Finset.univ : Finset (Fin I)).Nonempty)
    (σv : Fin I → D.Θ → D.A → ℝ) : ℝ :=
  ∑ i, τw i * (α * aij D μs σv i i + (1 - α) * Finset.univ.inf' hI (aij D μs σv i))

/-- `ψ(β) = max_σ L(σ, β)` -/
noncomputable def psiF (hA : (Finset.univ : Finset D.A).Nonempty) (βv : Fin I → Fin I → ℝ) : ℝ :=
  ∑ j, ∑ θ, Finset.univ.sup' hA (cco D μs τw α βv j θ)

lemma phi_le (hτ : ∀ i, 0 ≤ τw i) (hα : α ≤ 1) (hI : (Finset.univ : Finset (Fin I)).Nonempty)
    (σv : Fin I → D.Θ → D.A → ℝ) (βv : Fin I → Fin I → ℝ) (hβ : IsReportMatrix βv) :
    phiF D μs τw α hI σv ≤ lpGamePayoff D μs τw α σv βv := by
  rw [game_eq_aij, phiF]
  apply Finset.sum_le_sum; intro i _
  apply mul_le_mul_of_nonneg_left _ (hτ i)
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  calc Finset.univ.inf' hI (aij D μs σv i)
      = ∑ j, βv i j * Finset.univ.inf' hI (aij D μs σv i) := by
        rw [← Finset.sum_mul, hβ.1 i, one_mul]
    _ ≤ ∑ j, βv i j * aij D μs σv i j := by
        apply Finset.sum_le_sum; intro j _
        exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ j)) (hβ.2 i j)

lemma phi_attained (hI : (Finset.univ : Finset (Fin I)).Nonempty)
    (σv : Fin I → D.Θ → D.A → ℝ) :
    ∃ βv, IsReportMatrix βv ∧ lpGamePayoff D μs τw α σv βv = phiF D μs τw α hI σv := by
  classical
  choose jm hjm using fun i => Finset.exists_mem_eq_inf' hI (aij D μs σv i)
  refine ⟨fun i j => if j = jm i then 1 else 0, ⟨fun i => by simp, fun i j => by
    show (0:ℝ) ≤ if j = jm i then 1 else 0
    split_ifs <;> norm_num⟩, ?_⟩
  rw [game_eq_aij, phiF]
  apply Finset.sum_congr rfl; intro i _
  rw [(hjm i).2]
  simp

lemma le_psi (hA : (Finset.univ : Finset D.A).Nonempty)
    (σv : Fin I → D.Θ → D.A → ℝ) (hσ : IsStrategyMatrix D σv) (βv : Fin I → Fin I → ℝ) :
    lpGamePayoff D μs τw α σv βv ≤ psiF D μs τw α hA βv := by
  rw [game_eq_cco, psiF]
  apply Finset.sum_le_sum; intro j _
  apply Finset.sum_le_sum; intro θ _
  calc ∑ a, cco D μs τw α βv j θ a * σv j θ a
      ≤ ∑ a, Finset.univ.sup' hA (cco D μs τw α βv j θ) * σv j θ a := by
        apply Finset.sum_le_sum; intro a _
        exact mul_le_mul_of_nonneg_right (Finset.le_sup' _ (Finset.mem_univ a)) (hσ.2 j θ a)
    _ = _ := by rw [← Finset.mul_sum, hσ.1 j θ, mul_one]

lemma psi_attained (hA : (Finset.univ : Finset D.A).Nonempty) (βv : Fin I → Fin I → ℝ) :
    ∃ σv, IsStrategyMatrix D σv ∧ lpGamePayoff D μs τw α σv βv = psiF D μs τw α hA βv := by
  classical
  choose am ham using fun j θ => Finset.exists_mem_eq_sup' hA (cco D μs τw α βv j θ)
  refine ⟨fun j θ a => if a = am j θ then 1 else 0, ⟨fun j θ => by simp, fun j θ a => by
    show (0:ℝ) ≤ if a = am j θ then 1 else 0
    split_ifs <;> norm_num⟩, ?_⟩
  rw [game_eq_cco, psiF]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro θ _
  rw [(ham j θ).2]
  simp


lemma affine_convexOn {E : Type} [AddCommGroup E] [Module ℝ E] {X : Set E} (hX : Convex ℝ X)
    (g : E → ℝ) (hg : ∀ x y : E, ∀ a b : ℝ, a + b = 1 → g (a • x + b • y) = a * g x + b * g y) :
    ConvexOn ℝ X g ∧ ConcaveOn ℝ X g :=
  ⟨⟨hX, fun x _ y _ a b _ _ hab => by rw [hg x y a b hab]; simp [smul_eq_mul]⟩,
    ⟨hX, fun x _ y _ a b _ _ hab => by rw [hg x y a b hab]; simp [smul_eq_mul]⟩⟩

lemma game_affine_beta (σv : Fin I → D.Θ → D.A → ℝ) (β β' : Fin I → Fin I → ℝ) (a b : ℝ)
    (hab : a + b = 1) : lpGamePayoff D μs τw α σv (a • β + b • β') =
      a * lpGamePayoff D μs τw α σv β + b * lpGamePayoff D μs τw α σv β' := by
  simp only [game_eq_aij, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  have e : ∑ j, (a * β i j + b * β' i j) * aij D μs σv i j =
      a * ∑ j, β i j * aij D μs σv i j + b * ∑ j, β' i j * aij D μs σv i j := by
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [e]
  linear_combination (-(τw i * α * aij D μs σv i i)) * hab

lemma game_affine_sigma (σ σ' : Fin I → D.Θ → D.A → ℝ) (β : Fin I → Fin I → ℝ) (a b : ℝ) :
    lpGamePayoff D μs τw α (a • σ + b • σ') β =
      a * lpGamePayoff D μs τw α σ β + b * lpGamePayoff D μs τw α σ' β := by
  simp only [game_eq_cco, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro θ _
  apply Finset.sum_congr rfl; intro x _
  ring

lemma stratSet_compact : IsCompact {σv : Fin I → D.Θ → D.A → ℝ | IsStrategyMatrix D σv} := by
  apply IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_univ_pi fun _ => isCompact_Icc (a := (0:ℝ)) (b := 1))
  · have : {σv : Fin I → D.Θ → D.A → ℝ | IsStrategyMatrix D σv} =
        (⋂ j, ⋂ θ, {σv : Fin I → D.Θ → D.A → ℝ | ∑ a, σv j θ a = 1}) ∩
          ⋂ j, ⋂ θ, ⋂ a, {σv : Fin I → D.Θ → D.A → ℝ | 0 ≤ σv j θ a} := by
      ext σv; simp [IsStrategyMatrix]
    rw [this]
    refine IsClosed.inter (isClosed_iInter fun j => isClosed_iInter fun θ => ?_)
      (isClosed_iInter fun j => isClosed_iInter fun θ => isClosed_iInter fun a => ?_)
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_le continuous_const (by fun_prop)
  · intro σv hσ
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
    intro j θ a
    refine ⟨hσ.2 j θ a, ?_⟩
    rw [← hσ.1 j θ]
    exact Finset.single_le_sum (fun b _ => hσ.2 j θ b) (Finset.mem_univ a)

lemma reportSet_compact : IsCompact {βv : Fin I → Fin I → ℝ | IsReportMatrix βv} := by
  apply IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_Icc (a := (0:ℝ)) (b := 1))
  · have : {βv : Fin I → Fin I → ℝ | IsReportMatrix βv} =
        (⋂ i, {βv : Fin I → Fin I → ℝ | ∑ j, βv i j = 1}) ∩
          ⋂ i, ⋂ j, {βv : Fin I → Fin I → ℝ | 0 ≤ βv i j} := by
      ext βv; simp [IsReportMatrix]
    rw [this]
    refine IsClosed.inter (isClosed_iInter fun i => ?_)
      (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_le continuous_const (by fun_prop)
  · intro βv hβ
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
    intro i j
    refine ⟨hβ.2 i j, ?_⟩
    rw [← hβ.1 i]
    exact Finset.single_le_sum (fun b _ => hβ.2 i b) (Finset.mem_univ j)

lemma stratSet_convex : Convex ℝ {σv : Fin I → D.Θ → D.A → ℝ | IsStrategyMatrix D σv} := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun j θ => ?_, fun j θ c => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.1 j θ, hy.1 j θ]; linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hx.2 j θ c, hy.2 j θ c, mul_nonneg ha (hx.2 j θ c), mul_nonneg hb (hy.2 j θ c)]

lemma reportSet_convex : Convex ℝ {βv : Fin I → Fin I → ℝ | IsReportMatrix βv} := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.1 i, hy.1 i]; linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg ha (hx.2 i j), mul_nonneg hb (hy.2 i j)]

lemma game_cont_beta (σv : Fin I → D.Θ → D.A → ℝ) :
    Continuous fun βv => lpGamePayoff D μs τw α σv βv := by
  unfold lpGamePayoff; fun_prop

lemma game_cont_sigma (βv : Fin I → Fin I → ℝ) :
    Continuous fun σv => lpGamePayoff D μs τw α σv βv := by
  unfold lpGamePayoff; fun_prop

lemma phi_cont (hI : (Finset.univ : Finset (Fin I)).Nonempty) :
    Continuous (phiF D μs τw α hI) := by
  unfold phiF
  refine continuous_finsetSum _ fun i _ => ?_
  refine continuous_const.mul (Continuous.add ?_ (continuous_const.mul ?_))
  · unfold aij; fun_prop
  · exact Continuous.finset_inf'_apply hI fun j => by unfold aij; fun_prop

lemma psi_cont (hA : (Finset.univ : Finset D.A).Nonempty) :
    Continuous (psiF D μs τw α hA) := by
  unfold psiF
  refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun θ _ => ?_
  exact Continuous.finset_sup'_apply hA fun a => by unfold cco; fun_prop


lemma minimax_value (hτ : ∀ i, 0 ≤ τw i) (hα : α ≤ 1) (hI : (Finset.univ : Finset (Fin I)).Nonempty)
    (hA : (Finset.univ : Finset D.A).Nonempty) :
    ∃ σs βs, IsStrategyMatrix D σs ∧ IsReportMatrix βs ∧
      (∀ σv, IsStrategyMatrix D σv → phiF D μs τw α hI σv ≤ phiF D μs τw α hI σs) ∧
      (∀ βv, IsReportMatrix βv → psiF D μs τw α hA βs ≤ psiF D μs τw α hA βv) ∧
      phiF D μs τw α hI σs = psiF D μs τw α hA βs := by
  classical
  have hSne : {σv : Fin I → D.Θ → D.A → ℝ | IsStrategyMatrix D σv}.Nonempty := by
    obtain ⟨σv, hσ, -⟩ := psi_attained D μs τw α hA (fun _ _ => 0)
    exact ⟨σv, hσ⟩
  have hBne : {βv : Fin I → Fin I → ℝ | IsReportMatrix βv}.Nonempty := by
    obtain ⟨βv, hβ, -⟩ := phi_attained D μs τw α hI (fun _ _ _ => 0)
    exact ⟨βv, hβ⟩
  obtain ⟨σs, hσs, hσmax⟩ := (stratSet_compact D).exists_isMaxOn hSne
    (phi_cont D μs τw α hI).continuousOn
  obtain ⟨βs, hβs, hβmin⟩ := (reportSet_compact (I := I)).exists_isMinOn hBne
    (psi_cont D μs τw α hA).continuousOn
  refine ⟨σs, βs, hσs, hβs, fun σv hσ => hσmax hσ, fun βv hβ => hβmin hβ, ?_⟩
  have := FamousTheorems.sion_minimax_theorem (β := ℝ)
    (X := {βv : Fin I → Fin I → ℝ | IsReportMatrix βv})
    (Y := {σv : Fin I → D.Θ → D.A → ℝ | IsStrategyMatrix D σv})
    (f := fun βv σv => lpGamePayoff D μs τw α σv βv) hBne reportSet_compact reportSet_convex
    (stratSet_convex D)
    (fun σv _ => (game_cont_beta D μs τw α σv).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun σv _ => ((affine_convexOn reportSet_convex _
      (fun x y a b hab => game_affine_beta D μs τw α σv x y a b hab)).1).quasiconvexOn)
    (fun βv _ => (game_cont_sigma D μs τw α βv).upperSemicontinuous.upperSemicontinuousOn _)
    (fun βv _ => ((affine_convexOn (stratSet_convex D) _
      (fun x y a b _ => game_affine_sigma D μs τw α x y βv a b)).2).quasiconcaveOn)
    (psiF D μs τw α hA) ?_ (psiF D μs τw α hA βs) ?_ (phiF D μs τw α hI) ?_
    (phiF D μs τw α hI σs) ?_
  · exact this.symm
  · intro βv _
    obtain ⟨σv, hσ, he⟩ := psi_attained D μs τw α hA βv
    refine ⟨fun b ⟨y, hy, hb⟩ => hb ▸ le_psi D μs τw α hA y hy βv, fun b hb => hb ⟨σv, hσ, he⟩⟩
  · exact ⟨fun b ⟨x, hx, hb⟩ => hb ▸ hβmin hx, fun b hb => hb ⟨βs, hβs, rfl⟩⟩
  · intro σv _
    obtain ⟨βv, hβ, he⟩ := phi_attained D μs τw α hI σv
    refine ⟨fun b ⟨x, hx, hb⟩ => hb ▸ phi_le D μs τw α hτ hα hI σv x hx,
      fun b hb => hb ⟨βv, hβ, he⟩⟩
  · exact ⟨fun b ⟨y, hy, hb⟩ => hb ▸ hσmax hy, fun b hb => hb ⟨σs, hσs, rfl⟩⟩


lemma primal_le_phi (hτ : ∀ i, 0 ≤ τw i) (hα : α ≤ 1) (hI : (Finset.univ : Finset (Fin I)).Nonempty)
    (σv : Fin I → D.Θ → D.A → ℝ) (Uv : Fin I → ℝ) (h : PrimalFeasible D μs σv Uv) :
    primalObj D μs τw α σv Uv ≤ phiF D μs τw α hI σv := by
  unfold primalObj phiF
  apply Finset.sum_le_sum; intro i _
  apply mul_le_mul_of_nonneg_left _ (hτ i)
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  exact Finset.le_inf' _ _ fun j _ => h.2 i j

lemma primal_phi (hI : (Finset.univ : Finset (Fin I)).Nonempty)
    (σv : Fin I → D.Θ → D.A → ℝ) (hσ : IsStrategyMatrix D σv) :
    PrimalFeasible D μs σv (fun i => Finset.univ.inf' hI (aij D μs σv i)) ∧
      primalObj D μs τw α σv (fun i => Finset.univ.inf' hI (aij D μs σv i)) =
        phiF D μs τw α hI σv :=
  ⟨⟨hσ, fun i j => Finset.inf'_le _ (Finset.mem_univ j)⟩, rfl⟩

lemma psi_le_dual (hA : (Finset.univ : Finset D.A).Nonempty) (βv : Fin I → Fin I → ℝ)
    (Ub : Fin I → D.Θ → ℝ) (h : DualFeasible D μs τw α βv Ub) :
    psiF D μs τw α hA βv ≤ dualObj D Ub := by
  unfold psiF dualObj
  apply Finset.sum_le_sum; intro j _
  apply Finset.sum_le_sum; intro θ _
  exact Finset.sup'_le _ _ fun a _ => h.2 j θ a

lemma dual_psi (hA : (Finset.univ : Finset D.A).Nonempty) (βv : Fin I → Fin I → ℝ)
    (hβ : IsReportMatrix βv) :
    DualFeasible D μs τw α βv (fun j θ => Finset.univ.sup' hA (cco D μs τw α βv j θ)) ∧
      dualObj D (fun j θ => Finset.univ.sup' hA (cco D μs τw α βv j θ)) =
        psiF D μs τw α hA βv :=
  ⟨⟨hβ, fun j θ a => Finset.le_sup' (cco D μs τw α βv j θ) (Finset.mem_univ a)⟩, rfl⟩

lemma game_update (σv : Fin I → D.Θ → D.A → ℝ) (βv : Fin I → Fin I → ℝ) (j : Fin I)
    (x : D.Θ → D.A → ℝ) :
    lpGamePayoff D μs τw α (Function.update σv j x) βv - lpGamePayoff D μs τw α σv βv =
      ∑ θ, ∑ a, cco D μs τw α βv j θ a * x θ a - ∑ θ, ∑ a, cco D μs τw α βv j θ a * σv j θ a := by
  classical
  rw [game_eq_cco, game_eq_cco, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have : ∑ j' ∈ Finset.univ.erase j, ∑ θ, ∑ a,
      cco D μs τw α βv j' θ a * Function.update σv j x j' θ a =
      ∑ j' ∈ Finset.univ.erase j, ∑ θ, ∑ a, cco D μs τw α βv j' θ a * σv j' θ a := by
    apply Finset.sum_congr rfl; intro j' hj'
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj')]
  rw [this, Function.update_self]
  ring

theorem lp_minimax_proof {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) [Fintype D.Θ] [Fintype D.A]
    [Nonempty D.A] {I : ℕ} (μs : Fin I → Belief Ω) (τw : Fin I → ℝ) (hτ : ∀ i, 0 < τw i)
    (hτ1 : ∑ i, τw i = 1) (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) :
    lpPrimalValue D μs τw α = lpDualValue D μs τw α ∧
      (∃ σv Uv, IsPrimalOptimal D μs τw α σv Uv) ∧
      (∃ βv Ub, IsDualOptimal D μs τw α βv Ub) ∧
      ∀ σv Uv βv Ub, IsPrimalOptimal D μs τw α σv Uv → IsDualOptimal D μs τw α βv Ub →
        primalObj D μs τw α σv Uv = lpPrimalValue D μs τw α ∧
        lpGamePayoff D μs τw α σv βv = lpPrimalValue D μs τw α ∧
        (∀ σv', IsStrategyMatrix D σv' →
          lpGamePayoff D μs τw α σv' βv ≤ lpGamePayoff D μs τw α σv βv) ∧
        (∀ βv', IsReportMatrix βv' →
          lpGamePayoff D μs τw α σv βv ≤ lpGamePayoff D μs τw α σv βv') ∧
        (∀ i, ∃ j, Uv i = ∑ θ, ∑ a, uCoef D μs i θ a * σv j θ a) ∧
        ∀ (j : Fin I) (x : D.Θ → D.A → ℝ), (∀ θ, ∑ a, x θ a = 1) → (∀ θ a, 0 ≤ x θ a) →
          ∑ θ, ∑ a, (∑ i, τw i * (α * (if i = j then 1 else 0) + (1 - α) * βv i j) *
              uCoef D μs i θ a) * x θ a ≤
            ∑ θ, ∑ a, (∑ i, τw i * (α * (if i = j then 1 else 0) + (1 - α) * βv i j) *
              uCoef D μs i θ a) * σv j θ a := by
  classical
  have hτ0 : ∀ i, 0 ≤ τw i := fun i => (hτ i).le
  have hα1 : α ≤ 1 := hα.2.le
  have hIne : Nonempty (Fin I) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hτ1
  have hI : (Finset.univ : Finset (Fin I)).Nonempty := Finset.univ_nonempty
  have hA : (Finset.univ : Finset D.A).Nonempty := Finset.univ_nonempty
  obtain ⟨σs, βs, hσs, hβs, hσmax, hβmin, heq⟩ := minimax_value D μs τw α hτ0 hα1 hI hA
  obtain ⟨v, hv⟩ : ∃ v, v = phiF D μs τw α hI σs := ⟨_, rfl⟩
  rw [← hv] at hσmax heq
  -- primal value
  have hP : ∀ σv Uv, PrimalFeasible D μs σv Uv → primalObj D μs τw α σv Uv ≤ v :=
    fun σv Uv h => (primal_le_phi D μs τw α hτ0 hα1 hI σv Uv h).trans (hσmax σv h.1)
  have hDl : ∀ βv Ub, DualFeasible D μs τw α βv Ub → v ≤ dualObj D Ub := fun βv Ub h => by
    rw [heq]; exact (hβmin βv h.1).trans (psi_le_dual D μs τw α hA βv Ub h)
  obtain ⟨hpf, hpo⟩ := primal_phi D μs τw α hI σs hσs
  obtain ⟨hdf, hdo⟩ := dual_psi D μs τw α hA βs hβs
  have hPV : lpPrimalValue D μs τw α = v := by
    apply IsGreatest.csSup_eq
    exact ⟨⟨σs, _, hpf, hpo.trans hv.symm⟩, fun b ⟨σv, Uv, h, hb⟩ => hb ▸ hP σv Uv h⟩
  have hDV : lpDualValue D μs τw α = v := by
    apply IsLeast.csInf_eq
    exact ⟨⟨βs, _, hdf, by rw [hdo, heq]⟩, fun b ⟨βv, Ub, h, hb⟩ => hb ▸ hDl βv Ub h⟩
  refine ⟨by rw [hPV, hDV], ⟨σs, _, hpf, fun σv Uv h => by rw [hpo, ← hv]; exact hP σv Uv h⟩,
    ⟨βs, _, hdf, fun βv Ub h => by rw [hdo, ← heq]; exact hDl βv Ub h⟩, ?_⟩
  intro σv Uv βv Ub hPo hDo
  have hobj : primalObj D μs τw α σv Uv = v :=
    le_antisymm (hP σv Uv hPo.1) (by rw [hv, ← hpo]; exact hPo.2 _ _ hpf)
  have hphi : phiF D μs τw α hI σv = v :=
    le_antisymm (hσmax σv hPo.1.1) (hobj ▸ primal_le_phi D μs τw α hτ0 hα1 hI σv Uv hPo.1)
  have hdobj : dualObj D Ub = v :=
    le_antisymm (by rw [heq, ← hdo]; exact hDo.2 _ _ hdf) (hDl βv Ub hDo.1)
  have hpsi : psiF D μs τw α hA βv = v :=
    le_antisymm (hdobj ▸ psi_le_dual D μs τw α hA βv Ub hDo.1) (by rw [heq]; exact hβmin βv hDo.1.1)
  have hL1 : lpGamePayoff D μs τw α σv βv ≤ v := hpsi ▸ le_psi D μs τw α hA σv hPo.1.1 βv
  have hL2 : v ≤ lpGamePayoff D μs τw α σv βv :=
    hphi ▸ phi_le D μs τw α hτ0 hα1 hI σv βv hDo.1.1
  have hsad1 : ∀ σv', IsStrategyMatrix D σv' →
      lpGamePayoff D μs τw α σv' βv ≤ lpGamePayoff D μs τw α σv βv := fun σv' h =>
    (hpsi ▸ le_psi D μs τw α hA σv' h βv).trans hL2
  refine ⟨hPV ▸ hobj, hPV ▸ le_antisymm hL1 hL2, hsad1, fun βv' h =>
    hL1.trans (hphi ▸ phi_le D μs τw α hτ0 hα1 hI σv βv' h), ?_, ?_⟩
  · intro i
    obtain ⟨jm, -, hjm⟩ := Finset.exists_mem_eq_inf' hI (aij D μs σv i)
    refine ⟨jm, ?_⟩
    have hle : Uv i ≤ Finset.univ.inf' hI (aij D μs σv i) :=
      Finset.le_inf' _ _ fun j _ => hPo.1.2 i j
    rcases hle.lt_or_eq with hlt | he
    · exfalso
      have hf : PrimalFeasible D μs σv (Function.update Uv i (Finset.univ.inf' hI (aij D μs σv i))) := by
        refine ⟨hPo.1.1, fun i' j => ?_⟩
        by_cases hi : i' = i
        · subst hi; rw [Function.update_self]; exact Finset.inf'_le _ (Finset.mem_univ j)
        · rw [Function.update_of_ne hi]; exact hPo.1.2 i' j
      have h1 := hPo.2 _ _ hf
      have h2 : primalObj D μs τw α σv (Function.update Uv i (Finset.univ.inf' hI (aij D μs σv i))) -
          primalObj D μs τw α σv Uv = τw i * (1 - α) * (Finset.univ.inf' hI (aij D μs σv i) - Uv i) := by
        unfold primalObj
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · rw [Function.update_self]; ring
        · intro i' _ hi'; rw [Function.update_of_ne hi']; ring
        · simp
      have h3 : 0 < τw i * (1 - α) * (Finset.univ.inf' hI (aij D μs σv i) - Uv i) :=
        mul_pos (mul_pos (hτ i) (by linarith [hα.2])) (by linarith)
      linarith
    · rw [he, hjm]; rfl
  · intro j x hx1 hx0
    have hσ' : IsStrategyMatrix D (Function.update σv j x) := by
      refine ⟨fun j' θ => ?_, fun j' θ a => ?_⟩
      · by_cases h : j' = j
        · subst h; rw [Function.update_self]; exact hx1 θ
        · rw [Function.update_of_ne h]; exact hPo.1.1.1 j' θ
      · by_cases h : j' = j
        · subst h; rw [Function.update_self]; exact hx0 θ a
        · rw [Function.update_of_ne h]; exact hPo.1.1.2 j' θ a
    have := game_update D μs τw α σv βv j x
    have := hsad1 _ hσ'
    show ∑ θ, ∑ a, cco D μs τw α βv j θ a * x θ a ≤ ∑ θ, ∑ a, cco D μs τw α βv j θ a * σv j θ a
    linarith

end RobustTrust

open RobustTrust in
theorem solution {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) [Fintype D.Θ] [Fintype D.A]
    [Nonempty D.A] {I : ℕ} (μs : Fin I → Belief Ω) (τw : Fin I → ℝ) (hτ : ∀ i, 0 < τw i)
    (hτ1 : ∑ i, τw i = 1) (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) :
    lpPrimalValue D μs τw α = lpDualValue D μs τw α ∧
      (∃ σv Uv, IsPrimalOptimal D μs τw α σv Uv) ∧
      (∃ βv Ub, IsDualOptimal D μs τw α βv Ub) ∧
      ∀ σv Uv βv Ub, IsPrimalOptimal D μs τw α σv Uv → IsDualOptimal D μs τw α βv Ub →
        primalObj D μs τw α σv Uv = lpPrimalValue D μs τw α ∧
        lpGamePayoff D μs τw α σv βv = lpPrimalValue D μs τw α ∧
        (∀ σv', IsStrategyMatrix D σv' →
          lpGamePayoff D μs τw α σv' βv ≤ lpGamePayoff D μs τw α σv βv) ∧
        (∀ βv', IsReportMatrix βv' →
          lpGamePayoff D μs τw α σv βv ≤ lpGamePayoff D μs τw α σv βv') ∧
        (∀ i, ∃ j, Uv i = ∑ θ, ∑ a, uCoef D μs i θ a * σv j θ a) ∧
        ∀ (j : Fin I) (x : D.Θ → D.A → ℝ), (∀ θ, ∑ a, x θ a = 1) → (∀ θ a, 0 ≤ x θ a) →
          ∑ θ, ∑ a, (∑ i, τw i * (α * (if i = j then 1 else 0) + (1 - α) * βv i j) *
              uCoef D μs i θ a) * x θ a ≤
            ∑ θ, ∑ a, (∑ i, τw i * (α * (if i = j then 1 else 0) + (1 - α) * βv i j) *
              uCoef D μs i θ a) * σv j θ a :=
  lp_minimax_proof D μs τw hτ hτ1 α hα
