-- Prove2me | solution 1 for ThreeSumFuture.balanced_product_stencil_layer_rank
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:17:12.710423+00:00
-- url     : https://prove2.me/submissions/8ce39d7e-1b47-4092-a426-1ed816042789

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

open scoped BigOperators

set_option maxHeartbeats 1000000

theorem solution {I E K : Type} [Fintype I] [DecidableEq I] [DecidableEq E] [Field K]
    (point : E → I → K) (queries below : Finset (I → ℕ))
    (stencil : (I → ℕ) → Finset E) (coeff : (I → ℕ) → E → K) (layer : ℕ)
    (hquery : ∀ q ∈ queries, ∀ i, q i ≤ 2)
    (hlayer : ∀ r ∈ below, (∑ i, r i) = layer)
    (hbelow : ∀ r ∈ below, ∃ q ∈ queries, ∀ i, r i ≤ q i)
    (hexact : ∀ q ∈ queries, ∀ a b : I → ℕ, (∀ i, a i ≤ 2) → (∀ i, b i ≤ 2) →
      (∑ i, a i) = (∑ i, q i) / 2 → (∑ i, b i) = ((∑ i, q i) + 1) / 2 →
      (∑ e ∈ stencil q, coeff q e * ∏ i, point e i ^ (a i + b i)) =
        if (fun i => a i + b i) = q then 1 else 0) :
    below.card ≤ (queries.biUnion stencil).card := by
  classical
  have distribute (cap : I → ℕ) (xs : Finset I) (t : ℕ) (ht : t ≤ ∑ i ∈ xs, cap i) :
      ∃ f : I → ℕ, (∀ i, f i ≤ cap i) ∧ (∑ i ∈ xs, f i) = t := by
    induction xs using Finset.induction_on generalizing t with
    | empty =>
        have ht0 : t = 0 := Nat.eq_zero_of_le_zero (by simpa using ht)
        exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp [ht0]⟩
    | @insert i xs hi ih =>
        rw [Finset.sum_insert hi] at ht
        let take := min t (cap i)
        have hrest : t - take ≤ ∑ j ∈ xs, cap j := by
          dsimp [take]
          omega
        obtain ⟨f,hf,hsum⟩ := ih (t-take) hrest
        refine ⟨Function.update f i take,?_,?_⟩
        · intro j
          by_cases hj : j = i
          · subst j
            simpa only [Function.update_self] using (min_le_right t (cap i))
          · simpa only [Function.update_of_ne hj] using hf j
        · rw [Finset.sum_insert hi, Function.update_self]
          have heq : (∑ j ∈ xs, Function.update f i take j) = ∑ j ∈ xs, f j := by
            apply Finset.sum_congr rfl
            intro j hj
            have hji : j ≠ i := by
              intro heq
              subst j
              exact hi hj
            rw [Function.update_of_ne hji]
          rw [heq,hsum]
          exact Nat.add_sub_of_le (min_le_left _ _)
  have splitBalanced (x : I → ℕ) (hx : ∀ i, x i ≤ 4) :
      ∃ a b : I → ℕ, (∀ i, a i ≤ 2) ∧ (∀ i, b i ≤ 2) ∧
        (∑ i, a i) = (∑ i, x i) / 2 ∧ (∑ i, b i) = ((∑ i, x i) + 1) / 2 ∧
        ∀ i, a i + b i = x i := by
    let low := fun i => x i - 2
    let high := fun i => min 2 (x i)
    let cap := fun i => high i - low i
    let total := ∑ i, x i
    let aim := total / 2
    have hcell (i : I) : low i + high i = x i ∧ low i ≤ high i ∧ high i ≤ 2 := by
      have hi := hx i
      dsimp [low,high]
      omega
    have hsum : (∑ i, low i) + (∑ i, high i) = total := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => (hcell i).1)
    have hlowHigh : (∑ i, low i) ≤ ∑ i, high i :=
      Finset.sum_le_sum (fun i _ => (hcell i).2.1)
    have hcapacity : (∑ i, cap i) = (∑ i, high i) - ∑ i, low i :=
      Finset.sum_tsub_distrib _ (fun i _ => (hcell i).2.1)
    have haim : (∑ i, low i) ≤ aim := by
      dsimp only [aim]
      omega
    have hrest : aim - (∑ i, low i) ≤ ∑ i, cap i := by
      dsimp only [aim]
      omega
    obtain ⟨fill, hf, hfill⟩ := distribute cap Finset.univ (aim - ∑ i, low i) hrest
    let a := fun i => low i + fill i
    let b := fun i => x i - a i
    have haHigh (i) : a i ≤ high i := by
      have hCell := (hcell i).2.1
      have hFill := hf i
      change fill i ≤ high i - low i at hFill
      dsimp [a]
      omega
    have hpair (i) : a i + b i = x i := by
      have h1 := (hcell i).1
      have h2 := haHigh i
      dsimp [b]
      omega
    have hbnd (i) : b i ≤ 2 := by
      have h := haHigh i
      have ha := hx i
      unfold b a low
      omega
    have hAc : (∑ i, a i) = aim := by
      rw [show (∑ i, a i) = (∑ i, low i) + (∑ i, fill i) by simp only [a,Finset.sum_add_distrib],
        hfill]
      exact Nat.add_sub_of_le haim
    have hsumAB : (∑ i, a i) + (∑ i, b i) = total := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => hpair i)
    refine ⟨a,b,fun i => (haHigh i).trans (hcell i).2.2,hbnd,hAc,?_,hpair⟩
    rw [hAc] at hsumAB
    change (∑ i, b i) = (total + 1) / 2
    dsimp only [aim] at hsumAB
    omega
  let nodes := queries.biUnion stencil
  let degree (a : I → ℕ) : ℕ := ∑ i, a i
  let value (e : E) (a : I → ℕ) : K := ∏ i, point e i ^ a i
  let q (r : below) := Classical.choose (hbelow r.val r.property)
  have hq (r : below) : q r ∈ queries ∧ ∀ i, r.val i ≤ q r i :=
    Classical.choose_spec (hbelow r.val r.property)
  let diff (r : below) (i : I) : ℕ := q r i - r.val i
  let W (r : below) (e : nodes) : K :=
    if e.val ∈ stencil (q r) then coeff (q r) e.val * value e.val (diff r) else 0
  have basis (r s : below) :
      (∑ e : nodes, W r e * value e.val s.val) = if s = r then 1 else 0 := by
    let shifted (i : I) := s.val i + diff r i
    have hsum : degree (diff r) + degree r.val = degree (q r) := by
      unfold degree
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      exact Nat.sub_add_cancel ((hq r).2 i)
    have hshift : degree shifted = degree s.val + degree (diff r) := by
      simp only [degree, shifted, Finset.sum_add_distrib]
    have hdegree' : degree shifted = degree (q r) := by
      have hS := hlayer s.val s.property
      have hR := hlayer r.val r.property
      change degree s.val = layer at hS
      change degree r.val = layer at hR
      omega
    have hcap (i : I) : shifted i ≤ 4 := by
      have hqR := hquery (q r) (hq r).1 i
      have hqS := hquery (q s) (hq s).1 i
      have hs := (hq s).2 i
      change s.val i + (q r i - r.val i) ≤ 4
      omega
    have hpow (e : E) : value e (diff r) * value e s.val = value e shifted := by
      unfold value
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      simp only [shifted, pow_add]
      rw [mul_comm]
    have hdetect : shifted = q r ↔ s = r := by
      constructor
      · intro hs
        apply Subtype.ext
        funext i
        have hi := congrFun hs i
        change s.val i + (q r i - r.val i) = q r i at hi
        have hqri := (hq r).2 i
        omega
      · intro hs
        subst s
        funext i
        change r.val i + (q r i - r.val i) = q r i
        exact Nat.add_sub_of_le ((hq r).2 i)
    have hinc : stencil (q r) ⊆ nodes :=
      fun e he => Finset.mem_biUnion.mpr ⟨q r, (hq r).1, he⟩
    calc
      (∑ e : nodes, W r e * value e.val s.val) =
        ∑ e : nodes, if e.val ∈ stencil (q r) then coeff (q r) e.val * value e.val shifted else 0 := by
          apply Finset.sum_congr rfl
          intro e _
          dsimp [W]
          split_ifs with he
          · rw [mul_assoc, hpow]
          · rw [zero_mul]
      _ = ∑ e ∈ nodes, if e ∈ stencil (q r) then coeff (q r) e * value e shifted else 0 := by
          exact Finset.sum_coe_sort nodes (fun e => if e ∈ stencil (q r) then coeff (q r) e * value e shifted else (0 : K))
      _ = ∑ e ∈ stencil (q r), coeff (q r) e * value e shifted := by
          rw [← Finset.sum_filter]
          congr 1
          ext e
          exact ⟨fun h => (Finset.mem_filter.mp h).2,
            fun h => Finset.mem_filter.mpr ⟨hinc h, h⟩⟩
      _ = if s = r then 1 else 0 := by
          obtain ⟨a,b,ha,hb,haSum,hbSum,hsplit⟩ := splitBalanced shifted hcap
          have hAB : (fun i => a i + b i) = shifted := funext hsplit
          change (∑ i, a i) = degree shifted / 2 at haSum
          change (∑ i, b i) = (degree shifted + 1) / 2 at hbSum
          rw [hdegree'] at haSum hbSum
          have h := hexact (q r) (hq r).1 a b ha hb haSum hbSum
          change (∑ e ∈ stencil (q r), coeff (q r) e * value e (fun i => a i + b i)) =
            (if (fun i => a i + b i) = q r then 1 else 0) at h
          rw [hAB] at h
          simpa only [hdetect] using h
  have hindependent : LinearIndependent K W := by
    apply linearIndependent_iff'.mpr
    intro xs g heq s hs

    have hcol (e : nodes) : (∑ i ∈ xs, g i * W i e) = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun heq e
    have hsum : (∑ i ∈ xs, g i * ∑ e : nodes, W i e * value e.val s.val) = 0 := by
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hcol, zero_mul, Finset.sum_const_zero]
    have hone (i : below) :
        g i * (∑ e : nodes, W i e * value e.val s.val) = if i = s then g s else 0 := by
      rw [basis i s]
      by_cases his : i = s
      · subst i
        simp
      · simp [his, Ne.symm his]
    calc
      g s = ∑ i ∈ xs, if i = s then g s else 0 := by simp [hs]
      _ = ∑ i ∈ xs, g i * ∑ e : nodes, W i e * value e.val s.val := by
        exact Finset.sum_congr rfl (fun i hi => (hone i).symm)
      _ = 0 := hsum
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, nodes] using
    hindependent.fintype_card_le_finrank



