-- Prove2me | solution 1 for GenSort.claim_3_1
-- status  : ACCEPTED   (prove)
-- author  : @sakusakushiitake
-- created : 2026-12-10T12:09:08.882068+00:00
-- url     : https://prove2.me/submissions/ad3bc9a0-7e84-4181-ac4c-cea38b106a31

import Mathlib
import Definitions.hex_98.hex_0e.Def_GenSort_k0
import Definitions.hex_a8.hex_9f.Def_PunctSketch_coinProb
import Definitions.hex_9d.hex_f2.Def_GenSort_AgreesOn
import Definitions.hex_5e.hex_56.Def_GenSort_distOrd
import Definitions.hex_07.hex_8e.Def_GenSort_CoarseGood

/- Khanna, Putterman and Song, §3.1, Claim 3.1.
   Count samples compatible with one candidate, then take the union bound. -/
open GenSort Finset

private lemma tail_estimate {n k : ℕ} (hn : 2 ≤ n)
    (hk : (2:ℝ)^32 * n * Real.logb 2 n ^ 3 ≤ k)
    {q : ℝ} (hq : 0 ≤ q) (hb : q ≤ 1 - 1 / (2^28 * Real.logb 2 n ^ 2)) :
    (n : ℝ)^n * q^k ≤ 1 / (2:ℝ)^(10*n) := by
  let l := Real.logb 2 n
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2' : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hl : 1 ≤ l := by
    unfold l Real.logb
    exact (le_div_iff₀ h2).mpr (by simpa using Real.log_le_log (by norm_num) hn2)
  have hl0 : 0 < l := by linarith
  have hln : Real.log n ≤ l := by
    calc
      _ = l * Real.log 2 := (div_mul_cancel₀ _ h2.ne').symm
      _ ≤ _ := mul_le_of_le_one_right hl0.le h2'
  let a := 1 / (2^28 * l^2)
  have budget : 16 * n * l ≤ (k:ℝ) * a := by
    unfold a
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) hk
    unfold l
    ring
  have small : q ≤ Real.exp (-a) :=
    hb.trans (by rw [sub_eq_neg_add]; exact Real.add_one_le_exp _)
  have scale : (n:ℝ) * Real.log n + k * (-a) ≤ -((↑(10*n:ℕ):ℝ) * Real.log 2) := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hln hn0.le,
      mul_le_mul_of_nonneg_left hl hn0.le, mul_le_mul_of_nonneg_left h2' hn0.le]
  calc
    _ ≤ (n:ℝ)^n * Real.exp (-a)^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq small _) (by positivity)
    _ = Real.exp (n * Real.log n + k * (-a)) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hn0]
    _ ≤ Real.exp (-((↑(10*n:ℕ):ℝ) * Real.log 2)) := Real.exp_le_exp.mpr scale
    _ = _ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]

private lemma union_estimate {Ω I : Type*} [Fintype Ω] [Fintype I]
    (good : Ω → Prop) (events : I → Finset Ω)
    (cover : ∀ x, ¬ good x → ∃ i, x ∈ events i)
    (ε N : ℝ) (hε : 0 ≤ ε) (hN : 0 < N) (hi : (Fintype.card I : ℝ) ≤ N)
    (hΩ : 0 < (Fintype.card Ω : ℝ))
    (h : ∀ i, N * (events i).card ≤ ε * Fintype.card Ω) :
    1 - ε ≤ PunctSketch.coinProb good := by
  classical
  let bad := univ.filter (fun x => ¬good x)
  have sub : bad ⊆ univ.biUnion events := by
    intro x hx
    obtain ⟨i, he⟩ := cover x (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨i,mem_univ _,he⟩
  have cnt : (bad.card : ℝ) ≤ ε * Fintype.card Ω := by
    apply le_of_mul_le_mul_left _ hN
    calc
      _ ≤ N * ↑(∑ i, (events i).card) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)) hN.le
      _ = ∑ i, N * (events i).card := by rw [Nat.cast_sum, mul_sum]
      _ ≤ ∑ _i : I, ε * Fintype.card Ω := sum_le_sum (fun i _ => h i)
      _ = (Fintype.card I : ℝ) * (ε * Fintype.card Ω) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hi (by positivity)
  have partition : ((univ.filter good).card : ℝ) + bad.card = Fintype.card Ω := by
    rw [← Nat.cast_add]
    exact congrArg Nat.cast ((card_filter_add_card_filter_not (s := univ) good).trans card_univ)
  unfold PunctSketch.coinProb
  apply (le_div_iff₀ hΩ).mpr
  linarith
theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (F : Finset (Sym2 (Fin n)))
    (hFG : (↑F : Set (Sym2 (Fin n))) ⊆ G.edgeSet)
    (hf : (2 : ℝ) ^ 24 * n * Real.logb 2 n ^ 2 < F.card) (π : Equiv.Perm (Fin n)) :
    1 - 1 / (2 : ℝ) ^ (10 * n) ≤ PunctSketch.coinProb (Ω := Fin (k0 n) → F) fun x =>
      ∀ σ : Equiv.Perm (Fin n), (∀ i, AgreesOn π σ (x i : Sym2 (Fin n))) → CoarseGood F π σ := by
  classical
  have edges : F.card ≤ n.choose 2 := by
    have sub : F ⊆ G.edgeFinset := fun _ he => SimpleGraph.mem_edgeFinset.mpr (hFG he)
    simpa using (card_le_card sub).trans (SimpleGraph.card_edgeFinset_le_card_choose_two (G := G))
  have pos : 0 < (F.card : ℝ) := lt_of_le_of_lt (by positivity) hf
  have hn : 2 ≤ n := by
    by_contra! h
    rw [Nat.choose_eq_zero_of_lt h] at edges
    exact (Nat.ne_of_gt (show 0 < F.card by exact_mod_cast pos)) (by omega)
  let k := k0 n
  let ev := fun σ : Equiv.Perm (Fin n) =>
    univ.filter fun x : Fin k → F => (∀ i, AgreesOn π σ (x i).val) ∧ ¬ CoarseGood F π σ
  have size : Fintype.card (Fin k → F) = F.card ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hn' : 0 < (n : ℝ) := by positivity
  refine union_estimate _ ev ?_ _ ((n:ℝ)^n) (by positivity) (by positivity) ?_ ?_ ?_
  · intro x hx
    push Not at hx
    obtain ⟨σ,hx,hbad⟩ := hx
    exact ⟨σ,mem_filter.mpr ⟨mem_univ _,hx,hbad⟩⟩
  · rw [Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast Nat.factorial_le_pow n
  · rw [size, Nat.cast_pow]
    positivity
  intro σ
  by_cases hg : CoarseGood F π σ
  · have empty : ev σ = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun _ hx => (mem_filter.mp hx).2.2 hg)
    rw [empty, card_empty, Nat.cast_zero, mul_zero]
    positivity
  let wrong := F.filter fun e => ∃ u v : Fin n,
    e = s(u,v) ∧ π.symm u < π.symm v ∧ σ.symm v < σ.symm u
  let ok := F \ wrong
  have less : wrong ⊆ F := filter_subset _ _
  have okSize : ok.card + wrong.card = F.card := by
    rw [show ok = F \ wrong from rfl, card_sdiff_of_subset less]
    exact Nat.sub_add_cancel (card_le_card less)
  have ratio : (ok.card : ℝ) / F.card ≤ 1 - 1 / (2^28 * Real.logb 2 n ^ 2) := by
    have miss : (F.card : ℝ) / (2^28 * Real.logb 2 n ^ 2) < wrong.card := lt_of_not_ge hg
    have total : (ok.card : ℝ) + wrong.card = F.card := by exact_mod_cast okSize
    rw [div_le_iff₀ pos, sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
    linarith
  have goodEdge (x : ev σ) (i : Fin k) : (x.val i).val ∈ ok := by
    refine mem_sdiff.mpr ⟨(x.val i).property, ?_⟩
    intro hw
    obtain ⟨u,v,eq,hu,hv⟩ := (mem_filter.mp hw).2
    exact lt_asymm ((mem_filter.mp x.property).2.1 i u v eq hu) hv
  let embed : ↥(ev σ) → (Fin k → ok) := fun x i => ⟨(x.val i).val, goodEdge x i⟩
  have inj : Function.Injective embed := by
    intro x y h
    exact Subtype.ext (funext fun i => Subtype.ext (congrArg (fun a : ↥ok => a.val) (congrFun h i)))
  have card : (ev σ).card ≤ ok.card ^ k := by
    simpa only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] using
      Fintype.card_le_of_injective embed inj
  have tail := tail_estimate (k := k) hn (Nat.le_ceil _) (by positivity) ratio
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at tail
  rw [size, Nat.cast_pow]
  exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast card) (by positivity)) tail
