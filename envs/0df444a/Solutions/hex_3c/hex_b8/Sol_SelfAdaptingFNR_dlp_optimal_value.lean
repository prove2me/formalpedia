-- Prove2me | solution 1 for SelfAdaptingFNR.dlp_optimal_value
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:33:09.733736+00:00
-- url     : https://prove2.me/submissions/0d5ca783-9ad2-4358-b442-3c7542d78e63

import Mathlib
import Definitions.hex_c7.hex_e1.Def_SelfAdaptingFNR_valueFunction
import Definitions.hex_8b.hex_02.Def_SelfAdaptingFNR_DLP

open scoped Classical
open SelfAdaptingFNR

namespace DLPAux
variable {J K T : ℕ}

lemma V_lt (M : WDP J K T) {t : ℕ} (ht : t < T) (s : (j : Fin J) → M.S t j) :
    M.V t s = (M.actionSet t s).sup' (M.actionSet_nonempty ht s) fun a =>
      M.reward t s a + ∑ s' : (j : Fin J) → M.S (t + 1) j, M.transProb t s a s' * M.V (t + 1) s' := by
  rw [WDP.V]; simp [ht]

lemma V_ge (M : WDP J K T) {t : ℕ} (ht : t < T) (s : (j : Fin J) → M.S t j) (a)
    (ha : a ∈ M.actionSet t s) :
    M.reward t s a + ∑ s' : (j : Fin J) → M.S (t + 1) j, M.transProb t s a s' * M.V (t + 1) s'
      ≤ M.V t s := by
  rw [V_lt M ht]
  exact Finset.le_sup' (fun a => M.reward t s a +
    ∑ s' : (j : Fin J) → M.S (t + 1) j, M.transProb t s a s' * M.V (t + 1) s') ha

lemma V_ge_T (M : WDP J K T) {t : ℕ} (ht : ¬ t < T) (s : (j : Fin J) → M.S t j) :
    M.V t s = 0 := by
  rw [WDP.V]; simp [ht]

lemma transProb_nonneg (M : WDP J K T) (t : ℕ) (s : (j : Fin J) → M.S t j) (a)
    (ha : a ∈ M.actionSet t s) (s') : 0 ≤ M.transProb t s a s' := by
  have : ∀ j, a j ∈ M.A t j (s j) := ((M.mem_actionSet t s a).1 ha).1
  exact Finset.prod_nonneg fun j _ => M.P_nonneg t j _ _ _ (this j)

noncomputable def term (M : WDP J K T) (x : M.DLPVar) (t : ℕ) : ℝ :=
  ∑ s : (j : Fin J) → M.S t j, ∑ a ∈ M.actionSet t s, M.reward t s a * x t s a

noncomputable def mass (M : WDP J K T) (x : M.DLPVar) (t : ℕ) (s : (j : Fin J) → M.S t j) : ℝ :=
  ∑ a ∈ M.actionSet t s, x t s a

lemma s0_unique (M : WDP J K T) (s : (j : Fin J) → M.S 0 j) : s = M.s0 :=
  funext fun j => M.S0_singleton j (s j)

lemma sum_S0 (M : WDP J K T) (f : ((j : Fin J) → M.S 0 j) → ℝ) :
    ∑ s, f s = f M.s0 :=
  Fintype.sum_eq_single M.s0 fun s hs => absurd (s0_unique M s) hs

lemma weak (M : WDP J K T) (x : M.DLPVar) (hx : M.DLPFeasible x) :
    ∀ d k, k + d = T →
      ∑ t ∈ Finset.Ico k T, term M x t ≤ ∑ s, mass M x k s * M.V k s := by
  intro d
  induction d with
  | zero =>
    intro k hk
    simp only [add_zero] at hk; subst hk
    simp [V_ge_T M (lt_irrefl k)]
  | succ d ih =>
    intro k hk
    have hkT : k < T := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot hkT]
    have h1 := ih (k + 1) (by omega)
    have key : ∑ s', mass M x (k + 1) s' * M.V (k + 1) s' =
        ∑ s, ∑ a ∈ M.actionSet k s, x k s a *
          ∑ s' : (j : Fin J) → M.S (k + 1) j, M.transProb k s a s' * M.V (k + 1) s' := by
      by_cases hk1 : k + 1 < T
      · simp only [mass]
        rw [Finset.sum_congr rfl fun s' _ => by rw [hx.2.1 k hk1 s']]
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s' _ => by ring
      · simp [V_ge_T M hk1]
    have h2 : term M x k + ∑ s', mass M x (k + 1) s' * M.V (k + 1) s' ≤
        ∑ s, mass M x k s * M.V k s := by
      rw [key, term, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [mass, ← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun a ha => ?_
      have := V_ge M hkT s a ha
      have hx0 := hx.2.2 k hkT s a ha
      nlinarith
    linarith

noncomputable def fval (M : WDP J K T) (t : ℕ) (s : (j : Fin J) → M.S t j)
    (a : (j : Fin J) → M.Act t j) : ℝ :=
  M.reward t s a + ∑ s' : (j : Fin J) → M.S (t + 1) j, M.transProb t s a s' * M.V (t + 1) s'

noncomputable def pol (M : WDP J K T) (t : ℕ) (ht : t < T) (s : (j : Fin J) → M.S t j) :
    (j : Fin J) → M.Act t j :=
  Classical.choose (Finset.exists_max_image (M.actionSet t s) (fval M t s)
    (M.actionSet_nonempty ht s))

lemma pol_spec (M : WDP J K T) (t : ℕ) (ht : t < T) (s : (j : Fin J) → M.S t j) :
    pol M t ht s ∈ M.actionSet t s ∧ ∀ a ∈ M.actionSet t s, fval M t s a ≤ fval M t s (pol M t ht s) :=
  Classical.choose_spec (Finset.exists_max_image (M.actionSet t s) (fval M t s)
    (M.actionSet_nonempty ht s))

lemma V_pol (M : WDP J K T) (t : ℕ) (ht : t < T) (s : (j : Fin J) → M.S t j) :
    M.V t s = fval M t s (pol M t ht s) := by
  rw [V_lt M ht]
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun a ha => (pol_spec M t ht s).2 a ha
  · exact Finset.le_sup' (fval M t s) (pol_spec M t ht s).1

noncomputable def w (M : WDP J K T) (t : ℕ) (s : (j : Fin J) → M.S t j)
    (a : (j : Fin J) → M.Act t j) : ℝ :=
  if ht : t < T then (if a = pol M t ht s then 1 else 0) else 0

lemma w_nonneg (M : WDP J K T) t s a : 0 ≤ w M t s a := by
  unfold w; split_ifs <;> norm_num

lemma sum_w (M : WDP J K T) (t : ℕ) (ht : t < T) (s : (j : Fin J) → M.S t j)
    (g : ((j : Fin J) → M.Act t j) → ℝ) :
    ∑ a ∈ M.actionSet t s, w M t s a * g a = g (pol M t ht s) := by
  simp only [w, ht, dite_true, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' _ _ _]
  simp [(pol_spec M t ht s).1]

noncomputable def mu (M : WDP J K T) : (t : ℕ) → ((j : Fin J) → M.S t j) → ℝ
  | 0 => fun _ => 1
  | t + 1 => fun s' => ∑ s, ∑ a ∈ M.actionSet t s, M.transProb t s a s' * (mu M t s * w M t s a)

lemma mu_nonneg (M : WDP J K T) : ∀ t s, 0 ≤ mu M t s
  | 0, _ => by simp [mu]
  | t + 1, s' => by
    simp only [mu]
    exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a ha =>
      mul_nonneg (transProb_nonneg M t s a ha s') (mul_nonneg (mu_nonneg M t s) (w_nonneg M _ _ _))

noncomputable def xopt (M : WDP J K T) : M.DLPVar := fun t s a => mu M t s * w M t s a

lemma xopt_feasible (M : WDP J K T) : M.DLPFeasible (xopt M) := by
  refine ⟨fun hT => ?_, fun t ht s => ?_, fun t ht s a ha =>
    mul_nonneg (mu_nonneg M t s) (w_nonneg M t s a)⟩
  · have := sum_w M 0 hT M.s0 (fun _ => mu M 0 M.s0)
    simp only [xopt]
    rw [Finset.sum_congr rfl fun a _ => mul_comm _ _, this]
    simp [mu]
  · have := sum_w M (t + 1) ht s (fun _ => mu M (t + 1) s)
    simp only [xopt]
    rw [Finset.sum_congr rfl fun a _ => mul_comm _ _, this]
    rfl

lemma value (M : WDP J K T) :
    ∀ d k, k + d = T →
      ∑ t ∈ Finset.Ico k T, term M (xopt M) t = ∑ s, mu M k s * M.V k s := by
  intro d
  induction d with
  | zero =>
    intro k hk
    simp only [add_zero] at hk; subst hk
    simp [V_ge_T M (lt_irrefl k)]
  | succ d ih =>
    intro k hk
    have hkT : k < T := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot hkT, ih (k + 1) (by omega)]
    have e1 : term M (xopt M) k = ∑ s, mu M k s * M.reward k s (pol M k hkT s) := by
      unfold term xopt
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← sum_w M k hkT s (fun a => mu M k s * M.reward k s a)]
      exact Finset.sum_congr rfl fun a _ => by ring
    have e2 : ∑ s', mu M (k + 1) s' * M.V (k + 1) s' =
        ∑ s, mu M k s * ∑ s', M.transProb k s (pol M k hkT s) s' * M.V (k + 1) s' := by
      simp only [mu, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      have := sum_w M k hkT s (fun a => ∑ s', mu M k s * (M.transProb k s a s' * M.V (k + 1) s'))
      rw [← this]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s' _ => by ring
    rw [e1, e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [V_pol M k hkT s, fval]; ring

end DLPAux

open DLPAux in
theorem solution {J K T : ℕ} (M : WDP J K T) :
    M.zDLP = (M.V 0 M.s0 : EReal) ∧
      ∃ x : M.DLPVar, M.DLPFeasible x ∧ M.DLPObjective x = M.V 0 M.s0 := by
  have hobj : ∀ x : M.DLPVar, M.DLPObjective x = ∑ t ∈ Finset.Ico 0 T, term M x t := by
    intro x; rw [WDP.DLPObjective, Finset.range_eq_Ico]; rfl
  have hle : ∀ x, M.DLPFeasible x → M.DLPObjective x ≤ M.V 0 M.s0 := by
    intro x hx
    rw [hobj]
    refine (weak M x hx T 0 (by simp)).trans (le_of_eq ?_)
    rw [sum_S0 M (fun s => mass M x 0 s * M.V 0 s)]
    by_cases hT : 0 < T
    · rw [mass, hx.1 hT, one_mul]
    · simp [V_ge_T M hT]
  have heq : M.DLPObjective (xopt M) = M.V 0 M.s0 := by
    rw [hobj, value M T 0 (by simp), sum_S0 M (fun s => mu M 0 s * M.V 0 s)]
    simp [mu]
  refine ⟨?_, xopt M, xopt_feasible M, heq⟩
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.2 (hle x hx)
  · rw [← heq]
    exact le_sSup ⟨xopt M, xopt_feasible M, rfl⟩
