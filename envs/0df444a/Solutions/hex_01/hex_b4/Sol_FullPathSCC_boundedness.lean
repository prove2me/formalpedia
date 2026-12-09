-- Prove2me | solution 1 for FullPathSCC.boundedness
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-09T16:27:56.356449+00:00
-- url     : https://prove2.me/submissions/2fe523db-ea48-41a1-936e-29155256c54c

import Mathlib
import Definitions.hex_72.hex_ea.Def_FullPathSCC_Model
import Definitions.hex_0d.hex_62.Def_FullPathSCC_Model_obj
import Definitions.hex_b0.hex_54.Def_FullPathSCC_Model_fullPathUtility
import Theorems.hex_a5.hex_57.Thm_FullPathSCC_ln_monotone_certainty_equivalent

open FullPathSCC Model

private lemma ce_const {S : Type*} [Fintype S] (κ β c : ℝ) (hκ : 0 < κ)
    (q : S → ℝ) (hq1 : ∑ j, q j = 1) :
    -(1 / κ) * Real.log (∑ j, q j * Real.exp (-κ * β * c)) = β * c := by
  rw [← Finset.sum_mul, hq1, one_mul, Real.log_exp]
  field_simp [hκ.ne']

private lemma inBox_next_m6 {S : Type*} [Fintype S] (M : Model S) (hM : M.Standing)
    {t : ℕ} (ht : t < M.N) {x : State S} (hx : M.InBox x) {a : ℝ × ℝ}
    (ha : AdmissibleAction x a) (j : S) : M.InBox (M.next t x a j) :=
  ⟨hM.gK_mem t ht x.1 x.2.1 x.2.2 a.1 a.2 hx.1 hx.2 ha.1 ha.2,
   hM.gT_mem t ht x.1 x.2.1 a.2 hx.1 hx.2 ha.2⟩

theorem solution {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (M : Model S) (hM : M.Standing) (V : ℕ → State S → ℝ)
    (hterm : ∀ x : State S, M.InBox x → V M.N x = M.h x.1 x.2.1 x.2.2)
    (hbell : ∀ t < M.N, ∀ x : State S, M.InBox x →
      IsGreatest {r | ∃ a, AdmissibleAction x a ∧ r = M.obj t (V (t + 1)) x a} (V t x)) :
    (∃ B : ℝ, (∀ t < M.N, ∀ C ∈ Set.Icc 0 M.Kbar, |M.U t C| ≤ B) ∧
      ∀ x : State S, M.InBox x → |M.h x.1 x.2.1 x.2.2| ≤ B) ∧
    ∀ B : ℝ, (∀ t < M.N, ∀ C ∈ Set.Icc 0 M.Kbar, |M.U t C| ≤ B) →
      (∀ x : State S, M.InBox x → |M.h x.1 x.2.1 x.2.2| ≤ B) →
      ∀ t ≤ M.N, ∀ x : State S, M.InBox x →
        |V t x| ≤ B * ∑ s ∈ Finset.range (M.N - t + 1), M.β ^ s := by
  constructor
  · have hU_ex : ∀ t : Fin M.N, ∃ b : ℝ, ∀ C ∈ Set.Icc 0 M.Kbar, |M.U t C| ≤ b := by
      intro t
      obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn (hM.U_cont t t.isLt)
      exact ⟨b, fun C hC => by simpa [Real.norm_eq_abs] using hb C hC⟩
    have hh_ex : ∀ ϑ : S, ∃ b : ℝ, ∀ z ∈ Set.Icc 0 M.Kbar ×ˢ Set.Icc 0 M.Tbar,
        |M.h z.1 z.2 ϑ| ≤ b := by
      intro ϑ
      obtain ⟨b, hb⟩ :=
        (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hM.h_cont ϑ)
      exact ⟨b, fun z hz => by simpa [Real.norm_eq_abs] using hb z hz⟩
    choose bU hbU using hU_ex
    choose bh hbh using hh_ex
    let B : ℝ := (∑ t : Fin M.N, max 0 (bU t)) + (∑ ϑ : S, max 0 (bh ϑ))
    refine ⟨B, ?_, ?_⟩
    · intro t ht C hC
      have h1 : |M.U t C| ≤ bU ⟨t, ht⟩ := hbU ⟨t, ht⟩ C hC
      have h2 : max 0 (bU ⟨t, ht⟩) ≤ ∑ t' : Fin M.N, max 0 (bU t') :=
        Finset.single_le_sum (fun _ _ => le_max_left 0 _) (Finset.mem_univ _)
      have h3 : 0 ≤ ∑ ϑ : S, max 0 (bh ϑ) :=
        Finset.sum_nonneg (fun _ _ => le_max_left 0 _)
      linarith [le_max_right 0 (bU ⟨t, ht⟩)]
    · intro x hx
      have h1 : |M.h x.1 x.2.1 x.2.2| ≤ bh x.2.2 := hbh x.2.2 (x.1, x.2.1) ⟨hx.1, hx.2⟩
      have h2 : max 0 (bh x.2.2) ≤ ∑ ϑ : S, max 0 (bh ϑ) :=
        Finset.single_le_sum (fun _ _ => le_max_left 0 _) (Finset.mem_univ _)
      have h3 : 0 ≤ ∑ t' : Fin M.N, max 0 (bU t') :=
        Finset.sum_nonneg (fun _ _ => le_max_left 0 _)
      linarith [le_max_right 0 (bh x.2.2)]
  · intro B hU hh
    have hmain : ∀ (d : ℕ) (t : ℕ), M.N - t = d → t ≤ M.N →
        ∀ x : State S, M.InBox x →
          |V t x| ≤ B * ∑ s ∈ Finset.range (d + 1), M.β ^ s := by
      intro d
      induction d with
      | zero =>
        intro t hd ht x hx
        have htN : t = M.N := by omega
        subst htN
        rw [hterm x hx]
        simpa using hh x hx
      | succ d ih =>
        intro t hd ht x hx
        have hlt : t < M.N := by omega
        have hd' : M.N - (t + 1) = d := by omega
        obtain ⟨a, ha, hVeq⟩ := (hbell t hlt x hx).1
        rw [hVeq]
        unfold obj
        have hkt_pos : 0 < M.kt t := mul_pos hM.k_pos (pow_pos hM.β_pos t)
        have hC_mem : a.1 ∈ Set.Icc 0 M.Kbar := ⟨ha.1.1, le_trans ha.1.2 hx.1.2⟩
        have hU_abs : |M.U t a.1| ≤ B := hU t hlt a.1 hC_mem
        set A : ℝ := B * ∑ s ∈ Finset.range (d + 1), M.β ^ s
        have hW_bound : ∀ j : S, |V (t + 1) (M.next t x a j)| ≤ A := fun j =>
          ih (t + 1) hd' hlt (M.next t x a j) (inBox_next_m6 M hM hlt hx ha j)
        have hce_le :
            -(1 / M.kt t) * Real.log (∑ j : S, M.p x.2.2 j x.2.1 *
              Real.exp (-(M.kt t) * M.β * V (t + 1) (M.next t x a j))) ≤ M.β * A := by
          have hmon := FullPathSCC.ln_monotone_certainty_equivalent (M.kt t) M.β hkt_pos
            hM.β_pos.le (fun j => M.p x.2.2 j x.2.1)
            (fun j => hM.p_nonneg x.2.2 j x.2.1 hx.2) (hM.p_sum x.2.2 x.2.1 hx.2)
            (fun j => V (t + 1) (M.next t x a j)) (fun _ => A)
            (fun j => (abs_le.mp (hW_bound j)).2)
          rwa [ce_const (M.kt t) M.β A hkt_pos _ (hM.p_sum x.2.2 x.2.1 hx.2)] at hmon
        have hce_ge :
            -(M.β * A) ≤
              -(1 / M.kt t) * Real.log (∑ j : S, M.p x.2.2 j x.2.1 *
                Real.exp (-(M.kt t) * M.β * V (t + 1) (M.next t x a j))) := by
          have hmon := FullPathSCC.ln_monotone_certainty_equivalent (M.kt t) M.β hkt_pos
            hM.β_pos.le (fun j => M.p x.2.2 j x.2.1)
            (fun j => hM.p_nonneg x.2.2 j x.2.1 hx.2) (hM.p_sum x.2.2 x.2.1 hx.2)
            (fun _ => -A) (fun j => V (t + 1) (M.next t x a j))
            (fun j => (abs_le.mp (hW_bound j)).1)
          rw [ce_const (M.kt t) M.β (-A) hkt_pos _ (hM.p_sum x.2.2 x.2.1 hx.2)] at hmon
          linarith
        have hsum_step :
            B + M.β * A = B * ∑ s ∈ Finset.range (d + 1 + 1), M.β ^ s := by
          rw [Finset.sum_range_succ', pow_zero]
          have hpow : ∑ s ∈ Finset.range (d + 1), M.β ^ (s + 1) =
              M.β * ∑ s ∈ Finset.range (d + 1), M.β ^ s := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro s _
            rw [pow_succ']
          rw [hpow]
          dsimp only [A]
          ring
        have hU_le := abs_le.mp hU_abs
        rw [abs_le]
        constructor <;> linarith
    intro t ht x hx
    exact hmain (M.N - t) t rfl ht x hx
