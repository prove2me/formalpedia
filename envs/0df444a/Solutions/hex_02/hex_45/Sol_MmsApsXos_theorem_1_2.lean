-- Prove2me | solution 1 for MmsApsXos.theorem_1_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:08:32.003104+00:00
-- url     : https://prove2.me/submissions/1550eb88-5ae4-4cf1-b222-1cc66e0c2025

import Theorems.hex_77.hex_48.Thm_MmsApsXos_lemma_2_1
import Theorems.hex_08.hex_2d.Thm_MmsApsXos_case_two_large_residual
import Theorems.hex_db.hex_a8.Thm_MmsApsXos_case_three_few_big_neighbors
import Theorems.hex_fc.hex_da.Thm_MmsApsXos_case_four_dense_core
open Finset MmsApsXos AnyPriceShare.Bidding
private lemma aps_scarce {n m : ℕ} (h : m<n) (v : Finset (Fin m) → ℝ) (h0 : v ∅=0) :
    anyPriceDual (1/(n:ℝ)) v univ ≤ 0 := by
  classical
  have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  unfold anyPriceDual
  simp only [powerset_univ,mem_univ,true_implies]
  apply csSup_le
  · refine ⟨v ∅,fun S => if S=∅ then 1 else 0,by simp,?_,?_,?_⟩
    · intro S; by_cases h : S=∅ <;> simp [h]
    · intro S hs; by_cases h : S=∅ <;> simp_all
    · intro j; simp
  · rintro z ⟨lam,ht,hp,hb,hl⟩
    by_contra! hz
    have hf := hb ∅ (h0.trans_lt hz)
    have cover (S : Finset (Fin m)) : lam S ≤ ∑ e : Fin m, if e∈S then lam S else 0 := by
      rcases S.eq_empty_or_nonempty with rfl|⟨e,he⟩
      · simp [hf]
      · calc lam S = (if e∈S then lam S else 0) := by simp [he]
             _ ≤ _ := single_le_sum (f:=fun j => if j∈S then lam S else 0)
                       (fun j _ => by split <;> first | exact hp _ | rfl) (mem_univ e)
    have hh := sum_le_sum (s:=univ) (fun S _ => cover S)
    rw [ht,sum_comm] at hh
    have hle := sum_le_sum (s:=univ) (fun j _ => hl j)
    simp only [sum_filter,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hle
    have hf' : (m:ℝ)/n < 1 := (div_lt_one hn).mpr (by exact_mod_cast h)
    rw [mul_one_div] at hle
    linarith

theorem solution :
    ∃ α : ℝ, 11 / 40 < α ∧ ∃ nα : ℕ, ∀ n : ℕ, nα ≤ n →
      ∀ (m : ℕ) (v : Fin n → Finset (Fin m) → ℝ), (∀ i, DSICHardRev.IsXOS (v i)) →
        ∃ P : Fin m → Fin n, ∀ i,
          α * AnyPriceShare.Bidding.anyPriceDual (1 / (n : ℝ)) (v i) Finset.univ ≤
            v i (AnyPriceShare.Bidding.allocBundle P i) := by
  classical
  let a : ℝ := 2751/10000
  obtain ⟨ε,he0,he,N,h4⟩ := case_four_dense_core
  obtain ⟨K,h2⟩ := case_two_large_residual ε he0
  refine ⟨a,by norm_num [a],max 1 (max N K),?_⟩
  intro n hn m v hv
  have hn0 : 0<n := by omega
  haveI : NeZero n := ⟨hn0.ne'⟩
  let z := fun i => anyPriceDual (1/(n:ℝ)) (v i) univ
  let E := fun (i : Fin n) (e : Fin m) => a*z i ≤ v i {e}
  have mono (i : Fin n) : Monotone (v i) := by
    obtain ⟨W,hW,hp,hv⟩ := hv i
    intro S T h
    rw [hv,hv]
    exact sup'_le _ _ fun w hw => (sum_le_sum_of_subset_of_nonneg h fun j _ _ => hp w hw j).trans (le_sup' _ hw)
  have empty (i : Fin n) : v i ∅ = 0 := by obtain ⟨W,hW,_,ht⟩ := hv i; simp [ht]
  by_cases hm : n ≤ m
  · obtain h|h|h|h := MmsApsXos.lemma_2_1 E ε he0 he (by simpa using hm)
    · obtain ⟨M,hM,hcovered⟩ := h
      choose edge hed hleft using hcovered
      let P (e : Fin m) : Fin n := if h : ∃ i, (edge i).2=e then h.choose else 0
      refine ⟨P,fun i => ?_⟩
      have he := hM.1 _ (hed i)
      rw [hleft] at he
      apply he.trans (mono i ?_)
      apply singleton_subset_iff.mpr
      have witness : ∃ j,(edge j).2=(edge i).2 := ⟨i,rfl⟩
      have heq := hM.2.2 _ (hed witness.choose) _ (hed i) witness.choose_spec
      simpa only [allocBundle,mem_filter,mem_univ,true_and,P,dif_pos witness] using
        (hleft witness.choose).symm.trans ((congrArg Prod.fst heq).trans (hleft i))
    · obtain ⟨M,hM,hs⟩ := h
      apply h2 n (by omega) m hm v hv M hM
      simpa using hs
    · obtain ⟨U₁,U₂,W₁,W₂,hU,hW,hc,hM,hd⟩ := h
      exact case_three_few_big_neighbors n m hn0 v hv U₁ U₂ W₁ W₂ hU hW hc hM (by simpa [E,z,a] using hd)
    · obtain ⟨U₁,U₂,U₃,W₁,W₂,W₃,hc⟩ := h
      exact h4 n (by omega) m hm v hv U₁ U₂ U₃ W₁ W₂ W₃ hc
  · refine ⟨fun _ => 0,fun i => ?_⟩
    calc _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num [a]) (aps_scarce (by omega) (v i) (empty i))
         _ = v i ∅ := (empty i).symm
         _ ≤ _ := mono i (empty_subset _)
