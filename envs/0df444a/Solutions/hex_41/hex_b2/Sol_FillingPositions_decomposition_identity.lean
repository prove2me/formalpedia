-- Prove2me | solution 1 for FillingPositions.decomposition_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:29:57.831481+00:00
-- url     : https://prove2.me/submissions/4585511f-a591-4348-910b-c0cda6f1a6e1

import Definitions.hex_80.hex_23.Def_FillingPositions_Analysis
open FillingPositions Finset
private def prefixSum {N : ℕ} (v : Fin N → ℝ) (n : ℕ) :=
  ∑ j ∈ univ.filter (fun j : Fin N => j.val ≤ n), v j

private lemma firstSum {N : ℕ} (h : 0 < N) (v : Fin N → ℝ) :
    prefixSum v 0 = v ⟨0,h⟩ := by
  have e : univ.filter (fun j : Fin N => j.val ≤ 0) = {⟨0,h⟩} := by ext i; simp [Fin.ext_iff]
  rw [prefixSum,e,sum_singleton]

private lemma nextSum {N : ℕ} (v : Fin N → ℝ) (i : ℕ) (hi : i+1 < N) :
    prefixSum v (i+1) = prefixSum v i + v ⟨i+1,hi⟩ := by
  have e : univ.filter (fun j : Fin N => j.val ≤ i+1) =
      insert ⟨i+1,hi⟩ (univ.filter (fun j : Fin N => j.val ≤ i)) := by
    ext j; simp [Fin.ext_iff]; omega
  simp [prefixSum,e,add_comm]

private lemma telescope (u : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ range k, ((k : ℝ)-i) *
      ((u i - u (i+1)) - (u (i-1) - u i)) = u 0 - u k := by
  let d := fun i : ℕ => u (i-1) - u i
  have hd (i) : u i - u (i+1) = d (i+1) := by simp [d]
  change ∑ i ∈ range k, ((k : ℝ)-i) * ((u i - u (i+1)) - d i) = _
  simp_rw [hd]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have e (i : ℕ) : ((k:ℝ)+1-i)*(d (i+1)-d i) =
        ((k:ℝ)-i)*(d (i+1)-d i) + (d (i+1)-d i) := by ring
    simp_rw [e]
    rw [sum_add_distrib, ih, sum_range_sub]
    simp [d]

private lemma row {N : ℕ} (f v : Fin N → ℝ) (hf : IsFullSupportPMF f)
    (n : ℕ) (hn : n+1 < N) :
    let i : Fin N := ⟨n,by omega⟩
    let u := fun m => prefixSum (fun j => f j * v j) m / cdf f m
    ∑ j, icMultiplier f i j * (v i - v j) =
      (u n - u (n+1)) - (u (n-1) - u n) := by
  let i : Fin N := ⟨n,by omega⟩
  let t : Fin N := ⟨n+1,hn⟩
  let w := fun m => 1 / cdf f m
  let b := w (n-1) - 2*w n + w (n+1)
  let s := prefixSum (fun j => f j * v j)
  let L := univ.filter (fun j : Fin N => j.val < n)
  have splitRow (j : Fin N) : icMultiplier f i j * (v i - v j) =
      (if j = t then f t / cdf f (n+1) * (v i - v t) else 0) +
      (if j.val < n then f j * (v i - v j) * b else 0) := by
    by_cases ht : j = t
    · subst j; simp [icMultiplier,i,t]
    · have hne : j.val ≠ n+1 := fun e => ht (Fin.ext e)
      by_cases hj : j.val < n
      · have hone : 1 ≤ n := by omega
        have htwo : n+2 ≤ N := by omega
        simp [icMultiplier,i,ht,hne,Fin.lt_def,hj,hone,htwo,b,w]; ring
      · simp [icMultiplier,i,ht,hne,Fin.lt_def,hj]
  change ∑ j, icMultiplier f i j * (v i - v j) = (s n / cdf f n - s (n+1) / cdf f (n+1)) -
    (s (n-1) / cdf f (n-1) - s n / cdf f n)
  simp_rw [splitRow]
  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), ← sum_filter, ← sum_mul]
  have e : ∑ j ∈ L, f j * (v i - v j) = (∑ j ∈ L, f j) * v i - ∑ j ∈ L, f j * v j := by
    simp [mul_sub, sum_sub_distrib, sum_mul]
  rw [show univ.filter (fun j : Fin N => j.val < n) = L from rfl,e]
  have hp (m : ℕ) (hm : m < N) : cdf f m ≠ 0 :=
    ne_of_gt (sum_pos' (fun j _ => (hf.1 j).le) ⟨⟨m,hm⟩, by simp, hf.1 _⟩)
  have st : s (n+1) = s n + f t * v t := nextSum _ _ hn
  have ft : cdf f (n+1) = cdf f n + f t := nextSum _ _ hn
  have hp0 := hp n (by omega)
  have hp1 := hp (n+1) hn
  cases n with
  | zero =>
    have se : s 0 = f i * v i := firstSum (by omega) _
    have fe : cdf f 0 = f i := firstSum (by omega) _
    have el : L = ∅ := by simp [L]
    simp only [el,sum_empty,zero_mul,sub_zero,zero_tsub,sub_self,add_zero,st,ft,se,fe] at *
    field_simp
    <;> ring
  | succ p =>
    have el : L = univ.filter (fun j : Fin N => j.val ≤ p) := by ext; simp [L]
    have sl : ∑ j ∈ L, f j * v j = s p := by rw [el]; rfl
    have fl : ∑ j ∈ L, f j = cdf f p := by rw [el]; rfl
    have sp : s (p+1) = s p + f i * v i := nextSum _ _ (by omega)
    have fp : cdf f (p+1) = cdf f p + f i := nextSum _ _ (by omega)
    have hpp := hp p (by omega)
    rw [sl,fl]
    dsimp only [b,w]
    simp only [Nat.add_one_sub_one, Nat.succ_sub_one, st,ft,sp,fp] at *
    field_simp
    <;> ring

private lemma col {N : ℕ} (hN : 2 ≤ N) (f v : Fin N → ℝ) (hf : IsFullSupportPMF f)
    (k : Fin N) :
    v ⟨0,by omega⟩ - ∑ j ∈ Iic k, v j * f j / cdf f k =
    ∑ i : Fin N, ∑ j, icMultiplier f i j *
      (if i ≤ k then ((k : ℝ)-i) * (v i-v j) else 0) := by
  classical
  let u := fun m => prefixSum (fun j => f j * v j) m / cdf f m
  let term := fun n : ℕ => ((k:ℝ)-n)*((u n-u (n+1))-(u (n-1)-u n))
  have he : Iic k = univ.filter (fun i : Fin N => i.val ≤ k.val) := by
          apply Finset.ext
          intro i
          simp only [mem_Iic, mem_filter, mem_univ, true_and]
          rfl
  have hv0 : u 0 = v ⟨0,by omega⟩ := by
    unfold u; change prefixSum _ 0 / prefixSum f 0 = _
    rw [firstSum (by omega), firstSum (by omega)]
    field_simp [(hf.1 _).ne']
  have hvk : ∑ j ∈ Iic k, v j * f j / cdf f k = u k.val := by
    rw [← sum_div,he]
    simp [u,prefixSum,mul_comm]
  rw [← hv0,hvk, ← telescope u k.val]
  change ∑ n ∈ range k.val, term n = _
  have erow (i : Fin N) : ∑ j, icMultiplier f i j *
      (if i ≤ k then ((k : ℝ)-i) * (v i-v j) else 0) = if i.val < k.val then term i.val else 0 := by
    by_cases hi : i < k
    · rw [if_pos (show i.val < k.val from hi)]
      simp only [if_pos hi.le]
      simp_rw [← mul_left_comm ((k:ℝ)-i), ← mul_sum]
      exact congrArg (((k:ℝ)-i) * ·) (row f v hf i.val (by have := k.isLt; exact Nat.lt_of_le_of_lt hi this))
    · by_cases eq : i = k
      · subst i; simp
      · simp [hi, not_le.mpr (lt_of_le_of_ne (le_of_not_gt hi) (Ne.symm eq))]
  simp_rw [erow]
  rw [Fin.sum_univ_eq_sum_range (fun n => if n < k.val then term n else 0), ← sum_filter]
  congr 1
  ext n; simp; omega

theorem solution {N : ℕ} (hN : 2 ≤ N) (f : Fin N → ℝ) (hf : IsFullSupportPMF f)
    (a : Mechanism N) :
    ∑ k, a ⟨0, by omega⟩ k - ∑ k : Fin N, ∑ j ∈ Finset.Iic k, a j k * f j / cdf f k =
      ∑ i : Fin N, ∑ j : Fin N, icMultiplier f i j * scaledIC a i j := by
  classical
  rw [← sum_sub_distrib]
  calc
    _ = ∑ k : Fin N, ∑ i : Fin N, ∑ j, icMultiplier f i j *
      (if i ≤ k then ((k : ℝ)-i) * (a i k-a j k) else 0) :=
      sum_congr rfl fun k _ => col hN f (fun j => a j k) hf k
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← mul_sum]
      congr 1
      have e : Ici i = univ.filter (fun k : Fin N => i ≤ k) := Finset.ext fun _ => by simp
      rw [scaledIC,e,sum_filter]
