-- Prove2me | solution 1 for AHU.Arith.lemma_8_7
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T07:00:29.707064+00:00
-- url     : https://prove2.me/submissions/9369ec5b-3284-4c88-ac67-93ae9b75a70e

import Mathlib
import Definitions.hex_fe.hex_88.Def_AHU_Arith_remSeq
import Definitions.hex_b2.hex_4c.Def_AHU_Arith_Rmat
import Definitions.hex_25.hex_ca.Def_AHU_Arith_ell

open Polynomial
set_option autoImplicit false

namespace AHU.Arith
variable {K : Type*} [Field K]

private theorem castDegreeAdd (x y : ℕ) :
    ((x + y : ℕ) : WithBot ℕ) = (x : WithBot ℕ) + (y : WithBot ℕ) := rfl

private theorem division_unique (A B Q R : K[X]) (hB : B ≠ 0)
    (h : A = B * Q + R) (hr : R.degree < B.degree) :
    A / B = Q ∧ A % B = R := by
  have hm : A % B = R := by
    rw [h, Polynomial.add_mod, Polynomial.mul_mod, EuclideanDomain.mod_self, zero_mul, EuclideanDomain.zero_mod, zero_add]
    exact (Polynomial.mod_eq_self_iff hB).2 hr
  have he := EuclideanDomain.div_add_mod A B
  rw [hm] at he
  exact ⟨mul_left_cancel₀ hB (add_right_cancel (he.trans h)), hm⟩

/-- A quotient step lifts through high/low decomposition if its propagated
error lies below the degree of the lifted divisor. -/
private theorem liftStep (P D U V : K[X]) (k b : ℕ) (hd : D.degree = b)
    (hv : V.degree < (b + k : ℕ))
    (he : (U - V * (P / D)).degree < (b + k : ℕ)) :
    (P * X ^ k + U) / (D * X ^ k + V) = P / D ∧
    (P * X ^ k + U) % (D * X ^ k + V) =
      (P % D) * X ^ k + (U - V * (P / D)) := by
  have hd0 : D ≠ 0 := by
    intro hz
    simp [hz] at hd
  have hdp : (D * X ^ k).degree = ((b + k : ℕ) : WithBot ℕ) := by
    rw [degree_mul, degree_X_pow, hd, castDegreeAdd]
  have hB : (D * X ^ k + V).degree = ((b + k : ℕ) : WithBot ℕ) :=
    (degree_add_eq_left_of_degree_lt (hv.trans_eq hdp.symm)).trans hdp
  apply division_unique
  · intro hz
    rw [hz, degree_zero] at hB
    exact WithBot.bot_ne_coe hB
  · have h := EuclideanDomain.div_add_mod P D
    conv_lhs => rw [← h]
    ring
  · rw [hB]
    apply lt_of_le_of_lt (degree_add_le _ _)
    apply max_lt
    · rw [degree_mul, degree_X_pow, castDegreeAdd]
      exact WithBot.add_lt_add_right WithBot.coe_ne_bot ((degree_mod_lt P hd0).trans_eq hd)
    · exact he
/-- Comparison across the cutoff does not require the high part to be nonzero. -/
private theorem degreeLiftCutoff (P U : K[X]) (k t : ℕ)
    (hU : U.degree ≤ ((t + k : ℕ) : WithBot ℕ)) :
    (P * X ^ k + U).degree ≤ ((t + k : ℕ) : WithBot ℕ) ↔
    P.degree ≤ (t : WithBot ℕ) := by
  have hd : (P * X ^ k).degree = P.degree + (k : WithBot ℕ) := by
    rw [degree_mul, degree_X_pow]
  have hshift : (P * X ^ k).degree ≤ ((t + k : ℕ) : WithBot ℕ) ↔
      P.degree ≤ (t : WithBot ℕ) := by
    rw [hd, castDegreeAdd]
    exact WithBot.add_le_add_iff_right WithBot.coe_ne_bot
  constructor
  · intro h
    apply hshift.mp
    have hh := degree_sub_le_of_le h hU
    simpa only [add_sub_cancel_right, max_self] using hh
  · intro h
    exact (degree_add_le _ _).trans (max_le (hshift.mpr h) hU)

/-- The propagated error stays below n minus the current high degree. -/
private theorem propagateError (P D U V : K[X]) (n d b : ℕ)
    (hd : P.degree = d) (hb : D.degree = b) (hbd : b ≤ d) (hdn : d ≤ n)
    (hu : U.degree < ((n - d : ℕ) : WithBot ℕ))
    (hv : V.degree < ((n - d : ℕ) : WithBot ℕ)) :
    (U - V * (P / D)).degree < ((n - b : ℕ) : WithBot ℕ) := by
  have hb0 : D ≠ 0 := by
    intro hz
    simp [hz] at hb
  have hle : D.degree ≤ P.degree := by simpa [hb, hd] using hbd
  have hq := degree_add_div hb0 hle
  rw [hb, hd] at hq
  have hq' : (P / D).degree = ((d - b : ℕ) : WithBot ℕ) := by
    apply WithBot.add_left_cancel (by simp : (b : WithBot ℕ) ≠ ⊥)
    rw [hq, ← castDegreeAdd]
    congr 1
    omega
  have huv : (V * (P / D)).degree < ((n - b : ℕ) : WithBot ℕ) := by
    rw [degree_mul, hq']
    have hv' := WithBot.add_lt_add_right
      (show ((d - b : ℕ) : WithBot ℕ) ≠ ⊥ by simp) hv
    have hsum : n - d + (d - b) = n - b := by omega
    rwa [← castDegreeAdd, hsum] at hv'
  apply (degree_sub_le _ _).trans_lt
  exact max_lt (hu.trans_le (WithBot.coe_le_coe.mpr (show n - d ≤ n - b by omega))) huv

variable {K : Type*} [Field K]

private theorem nextDegreeLt (f g : K[X]) (j : ℕ)
    (hn : remSeq f g (j + 1) ≠ 0) :
    (remSeq f g (j + 2)).degree < (remSeq f g (j + 1)).degree := by
  rw [remSeq, if_neg hn]
  exact degree_mod_lt _ hn

private theorem terminating (f g : K[X]) :
    ∃ j, remSeq f g (j + 1) = 0 := by
  by_contra! h
  have H (j : ℕ) : j + (remSeq f g (j + 1)).natDegree ≤
      (remSeq f g 1).natDegree := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hlt := nextDegreeLt f g j (h j)
      rw [degree_eq_natDegree (h (j + 1)), degree_eq_natDegree (h j)] at hlt
      have hh : (remSeq f g (j+1+1)).natDegree < (remSeq f g (j+1)).natDegree :=
        WithBot.coe_lt_coe.mp hlt
      omega
  have := H ((remSeq f g 1).natDegree + 1)
  omega

private theorem highDegree (P U : K[X]) (k n : ℕ) (hkn : k ≤ n)
    (hU : U.degree < (k : WithBot ℕ))
    (h : (P * X ^ k + U).degree = (n : WithBot ℕ)) :
    P.degree = ((n - k : ℕ) : WithBot ℕ) := by
  have hU' : U.degree < (n : WithBot ℕ) :=
    hU.trans_le (WithBot.coe_le_coe.mpr hkn)
  have hlt : U.degree < (P * X ^ k).degree := by
    by_contra! hn
    have hx := (degree_add_le (P * X ^ k) U).trans (max_le hn le_rfl)
    rw [h] at hx
    exact (not_lt_of_ge hx) hU'
  rw [degree_add_eq_left_of_degree_lt hlt, degree_mul, degree_X_pow] at h
  apply WithBot.add_right_cancel (by simp : (k : WithBot ℕ) ≠ ⊥)
  rw [h, ← castDegreeAdd]
  congr 1
  omega

private theorem proof87 {K : Type*} [Field K] (f f₁ f₂ g g₁ g₂ : K[X]) (k n : ℕ)
    (hf : f = f₁ * X ^ k + f₂) (hf₂ : f₂.degree < k)
    (hg : g = g₁ * X ^ k + g₂) (hg₂ : g₂.degree < k)
    (hn : f.degree = n) (hgf : g.degree < f.degree) (hk : k + 2 ≤ n) :
    Rmat f g 0 (ell f g ((n + k + 1) / 2)) = Rmat f₁ g₁ 0 (ell f₁ g₁ ((n - k + 1) / 2)) := by
  let t := (n - k + 1) / 2
  have ht : (n + k + 1) / 2 = t + k := by dsimp [t]; omega
  let A := remSeq f g
  let H := remSeq f₁ g₁
  let S : Set ℕ := {j | (H (j + 1)).degree ≤ (t : WithBot ℕ)}
  let S' : Set ℕ := {j | (A (j + 1)).degree ≤ ((t + k : ℕ) : WithBot ℕ)}
  let J := sInf S
  have hSne : S.Nonempty := by
    obtain ⟨j, hj⟩ := terminating f₁ g₁
    exact ⟨j, by change (remSeq f₁ g₁ (j + 1)).degree ≤ _; simp [hj]⟩
  have hJ : (H (J + 1)).degree ≤ (t : WithBot ℕ) := Nat.sInf_mem hSne
  have hBefore (j : ℕ) (hj : j < J) : (t : WithBot ℕ) < (H (j + 1)).degree := by
    by_contra! h
    exact (not_le_of_gt hj) (Nat.sInf_le (show j ∈ S from h))
  have hdegF := highDegree f₁ f₂ k n (by omega) hf₂ (by rwa [← hf])
  have hdegG : g₁.degree < ((n - k : ℕ) : WithBot ℕ) := by
    have he : n - k - 1 + k = n - 1 := by omega
    have hb : g₂.degree ≤ ((n - k - 1 + k : ℕ) : WithBot ℕ) :=
      hg₂.le.trans (WithBot.coe_le_coe.mpr (show k ≤ n-k-1+k by omega))
    have hlg : (g₁ * X ^ k + g₂).degree ≤ ((n - k - 1 + k : ℕ) : WithBot ℕ) := by
      rw [← hg, he]
      rw [hn] at hgf
      by_cases h0 : g = 0
      · simp [h0]
      · rw [degree_eq_natDegree h0] at hgf ⊢
        have hgg : g.natDegree < n := WithBot.coe_lt_coe.mp hgf
        exact WithBot.coe_le_coe.mpr (show g.natDegree ≤ n - 1 by omega)
    exact ((degreeLiftCutoff g₁ g₂ k (n - k - 1) hb).mp hlg).trans_lt
      (WithBot.coe_lt_coe.mpr (show n-k-1 < n-k by omega))
  have inv (j : ℕ) (hj : j ≤ J) :
      ∃ (d : ℕ) (U V : K[X]),
        d ≤ n ∧ (H j).degree = d ∧ (H (j+1)).degree < (d : WithBot ℕ) ∧
        U.degree < ((n - d : ℕ) : WithBot ℕ) ∧
        V.degree < ((n - d : ℕ) : WithBot ℕ) ∧
        V.degree ≤ ((t + k : ℕ) : WithBot ℕ) ∧
        A j = H j * X ^ k + U ∧ A (j+1) = H (j+1) * X ^ k + V ∧
        Rmat f g 0 j = Rmat f₁ g₁ 0 j := by
    induction j with
    | zero =>
      refine ⟨n-k, f₂, g₂, by omega, hdegF, hdegG, ?_, ?_, ?_, hf, hg, rfl⟩
      · simpa [show n - (n - k) = k by omega] using hf₂
      · simpa [show n - (n - k) = k by omega] using hg₂
      · exact hg₂.le.trans (WithBot.coe_le_coe.mpr (show k ≤ t + k by omega))
    | succ j ih =>
      obtain ⟨d, U, V, hdn, hd, hlt, hu, hv, hvt, hAU, hAV, hR⟩ := ih (by omega)
      have hh := hBefore j (by omega)
      have hH0 : H (j+1) ≠ 0 := by
        intro hz
        simp [hz] at hh
      let b := (H (j+1)).natDegree
      have hb : (H (j+1)).degree = b := degree_eq_natDegree hH0
      have hbd : b < d := by rw [hb] at hlt; exact WithBot.coe_lt_coe.mp hlt
      have htb : t < b := by rw [hb] at hh; exact WithBot.coe_lt_coe.mp hh
      have hnt : n - b ≤ t + k := by dsimp [t] at *; omega
      have hnv : n - b ≤ b + k := by omega
      have herr := propagateError (H j) (H (j+1)) U V n d b hd hb hbd.le hdn hu hv
      have hv' := hv.trans_le (WithBot.coe_le_coe.mpr (show n-d ≤ n-b by omega))
      have hs := liftStep (H j) (H (j+1)) U V k b hb
        (hv'.trans_le (WithBot.coe_le_coe.mpr hnv))
        (herr.trans_le (WithBot.coe_le_coe.mpr hnv))
      rw [← hAU, ← hAV] at hs
      have hA0 : A (j+1) ≠ 0 := by
        intro hz
        have hz' := (degreeLiftCutoff (H (j+1)) V k t hvt).mp
          (show (H (j+1) * X ^ k + V).degree ≤ ((t + k : ℕ) : WithBot ℕ) by
            rw [← hAV, hz]; simp)
        exact (not_le_of_gt hh) hz'
      have hAnext : A (j+2) = A j % A (j+1) := by
        change remSeq f g (j+2) = _
        rw [remSeq, if_neg hA0]
      have hHnext : H (j+2) = H j % H (j+1) := by
        change remSeq f₁ g₁ (j+2) = _
        rw [remSeq, if_neg hH0]
      refine ⟨b, V, U - V * (H j / H (j+1)), by omega, hb, ?_, hv', herr,
        herr.le.trans (WithBot.coe_le_coe.mpr hnt), hAV, ?_, ?_⟩
      · rw [hHnext]
        exact (degree_mod_lt _ hH0).trans_eq hb
      · rw [hAnext, hHnext]
        exact hs.2
      · simp only [Rmat]
        rw [show remSeq f g j / remSeq f g (j+1) =
          remSeq f₁ g₁ j / remSeq f₁ g₁ (j+1) from hs.1, hR]
  have cut (j : ℕ) (hj : j ≤ J) :
      (A (j+1)).degree ≤ ((t + k : ℕ) : WithBot ℕ) ↔
        (H (j+1)).degree ≤ (t : WithBot ℕ) := by
    obtain ⟨d, U, V, _, _, _, _, _, hv, _, he, _⟩ := inv j hj
    rw [he]
    exact degreeLiftCutoff (H (j+1)) V k t hv
  have hJ' : J ∈ S' := (cut J le_rfl).mpr hJ
  have hLle : sInf S' ≤ J := Nat.sInf_le hJ'
  have hLmem : sInf S' ∈ S' := Nat.sInf_mem ⟨J,hJ'⟩
  have hLeq : sInf S' = J := le_antisymm hLle
    (Nat.sInf_le (show sInf S' ∈ S from (cut _ hLle).mp hLmem))
  have hE : ell f g ((n+k+1)/2) = J := by
    rw [ht]
    exact hLeq
  rw [hE]
  obtain ⟨d, U, V, _, _, _, _, _, _, _, _, hR⟩ := inv J le_rfl
  exact hR
end AHU.Arith

open AHU.Arith

theorem solution {K : Type*} [Field K] (f f₁ f₂ g g₁ g₂ : K[X]) (k n : ℕ)
    (hf : f = f₁ * X ^ k + f₂) (hf₂ : f₂.degree < k)
    (hg : g = g₁ * X ^ k + g₂) (hg₂ : g₂.degree < k)
    (hn : f.degree = n) (hgf : g.degree < f.degree) (hk : k + 2 ≤ n) :
    Rmat f g 0 (ell f g ((n + k + 1) / 2)) = Rmat f₁ g₁ 0 (ell f₁ g₁ ((n - k + 1) / 2)) := AHU.Arith.proof87 f f₁ f₂ g g₁ g₂ k n hf hf₂ hg hg₂ hn hgf hk
