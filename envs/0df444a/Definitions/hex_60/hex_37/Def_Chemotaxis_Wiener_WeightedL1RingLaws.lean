-- Prove2me | Definitions.hex_60.hex_37.Def_Chemotaxis_Wiener_WeightedL1RingLaws
-- name    : Chemotaxis_Wiener_WeightedL1RingLaws
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:21:32.17533+00:00
-- url     : https://prove2.me/theorems/6037d814-5ac0-52b6-8a7d-6c78b0bd0405
-- title:
--   Commutativity, Identity, and Associativity of Convolution
-- statement:
--   Convolution is commutative for $a,b\in A^0$ and associative for $a,b,c\in A^0$. The Kronecker sequence $\delta_0$ at zero is a left and right identity for every complex sequence $a$ on $\mathbb Z$, without a summability restriction. The identities are
--   $$
--   a*b=b*a,\qquad \delta_0*a=a=a*\delta_0,\qquad (a*b)*c=a*(b*c).
--   $$
--   The auxiliary objects are the bijection $(k,m)\mapsto(m,k-m)$ on $\mathbb Z^2$ and, for each $n\in\mathbb Z$, the family $(m,p)\mapsto a_m b_p c_{n-m-p}$. This family is absolutely summable on $\mathbb Z^2$ when $a,b,c\in A^0$.
--
--   These identities specify the commutative, unital, and associative multiplication used in the weighted Wiener spaces.
-- source:
--   Chemotaxis/Wiener/WeightedL1RingLaws.lean, lines 28-144, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_66.hex_66.Def_Chemotaxis_Wiener_WeightedL1Power
import Mathlib

set_option maxSynthPendingDepth 3

section
open scoped BigOperators
namespace Chemotaxis.Wiener
/-- **Commutativity of convolution.** `(a ⋆ b) = (b ⋆ a)` for `MemW 0` functions. -/
theorem wConv_comm {a b : ℤ → ℂ} (ha : MemW 0 a) (hb : MemW 0 b) :
    wConv a b = wConv b a := by
  have _ := hb
  have _ := ha
  funext n
  unfold wConv
  -- Reindex m ↦ n - m via `Equiv.subLeft n`, then `mul_comm`.
  rw [← Equiv.tsum_eq (Equiv.subLeft n) (fun m => b m * a (n - m))]
  refine tsum_congr ?_
  intro m
  simp only [Equiv.subLeft_apply]
  rw [sub_sub_cancel, mul_comm]
/-- **Left unit.** `wOne ⋆ a = a`. -/
theorem wConv_wOne_left {a : ℤ → ℂ} : wConv wOne a = a := by
  funext n
  unfold wConv
  rw [tsum_eq_single 0]
  · simp [wOne]
  · intro m hm
    simp [wOne, hm]
/-- **Right unit.** `a ⋆ wOne = a`. -/
theorem wConv_wOne_right {a : ℤ → ℂ} : wConv a wOne = a := by
  funext n
  unfold wConv
  rw [tsum_eq_single n]
  · simp [wOne]
  · intro m hm
    have : n - m ≠ 0 := by
      intro h; apply hm; omega
    simp [wOne, this]
end Chemotaxis.Wiener
end

section
open scoped BigOperators
namespace Chemotaxis.Wiener
variable {a b c : ℤ → ℂ} {n : ℤ}
/-- The reindexing equiv `(k, m) ↦ (m, k - m)` on `ℤ × ℤ`. -/
 noncomputable def shearA : ℤ × ℤ ≃ ℤ × ℤ :=
  (Equiv.prodComm ℤ ℤ).trans ((Equiv.refl ℤ).prodShear (fun m => Equiv.subRight m))
 theorem shearA_apply (k m : ℤ) : shearA (k, m) = (m, k - m) := by
  simp [shearA, Equiv.prodShear, Equiv.subRight, Equiv.prodComm]
/-- The ℂ-valued triple family `(m, p) ↦ a m · b p · c (n - m - p)`. -/
 noncomputable def triF (a b c : ℤ → ℂ) (n : ℤ) (p : ℤ × ℤ) : ℂ :=
  a p.1 * b p.2 * c (n - p.1 - p.2)
/-- The triple family is (absolutely) summable on `ℤ × ℤ`. -/
 theorem summable_triF (ha : MemW 0 a) (hb : MemW 0 b) (hc : MemW 0 c) :
    Summable (triF a b c n) := by
  have hna : Summable (fun m => ‖a m‖) := by
    refine ha.congr ?_; intro m; simp [wWeight]
  have hnb : Summable (fun p => ‖b p‖) := by
    refine hb.congr ?_; intro p; simp [wWeight]
  have hnc : Summable (fun y => ‖c y‖) := by
    refine hc.congr ?_; intro y; simp [wWeight]
  set C : ℝ := ∑' y, ‖c y‖ with hC
  have hCbound : ∀ x : ℤ, ‖c x‖ ≤ C := by
    intro x; exact hnc.le_tsum x (fun j _ => norm_nonneg _)
  -- majorant `N(m,p) = ‖a m‖ * ‖b p‖ * C` is summable
  have hmaj : Summable (fun p : ℤ × ℤ => ‖a p.1‖ * ‖b p.2‖) :=
    Summable.mul_of_nonneg hna hnb (fun m => norm_nonneg _) (fun p => norm_nonneg _)
  have hN : Summable (fun p : ℤ × ℤ => ‖a p.1‖ * ‖b p.2‖ * C) := hmaj.mul_right C
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun p => norm_nonneg _) ?_ hN
  intro p
  rw [triF, norm_mul, norm_mul]
  have hcle : ‖c (n - p.1 - p.2)‖ ≤ C := hCbound _
  have h0 : (0 : ℝ) ≤ ‖a p.1‖ * ‖b p.2‖ := by positivity
  calc ‖a p.1‖ * ‖b p.2‖ * ‖c (n - p.1 - p.2)‖
      ≤ ‖a p.1‖ * ‖b p.2‖ * C := mul_le_mul_of_nonneg_left hcle h0
/-- **Associativity of convolution.** `(a ⋆ b) ⋆ c = a ⋆ (b ⋆ c)` for `MemW 0`. -/
theorem wConv_assoc {a b c : ℤ → ℂ} (ha : MemW 0 a) (hb : MemW 0 b)
    (hc : MemW 0 c) : wConv (wConv a b) c = wConv a (wConv b c) := by
  funext n
  have hF : Summable (triF a b c n) := summable_triF ha hb hc
  -- The LHS family `G(k,m) = (a m · b (k - m)) · c (n - k)`, summable via the reindex.
  have hG : Summable (fun p : ℤ × ℤ =>
      (a p.2 * b (p.1 - p.2)) * c (n - p.1)) := by
    have hpb := (shearA.summable_iff (f := triF a b c n)).2 hF
    refine hpb.congr ?_
    rintro ⟨k, m⟩
    rw [Function.comp_apply, shearA_apply, triF]
    have : n - m - (k - m) = n - k := by ring
    rw [this, mul_assoc]
  -- RHS = ∑'_{(m,j)} triF
  have hRHS : wConv a (wConv b c) n = ∑' p : ℤ × ℤ, triF a b c n p := by
    rw [hF.tsum_prod]
    unfold wConv
    refine tsum_congr ?_
    intro m
    rw [← (summable_conv_term hb hc (n - m)).tsum_mul_left (a m)]
    refine tsum_congr ?_
    intro j
    rw [triF, mul_assoc]
  -- LHS = ∑'_k ∑'_m G = ∑'_{(k,m)} G = ∑'_{(m,j)} triF (via the shear reindex)
  have hLHS : wConv (wConv a b) c n = ∑' p : ℤ × ℤ, triF a b c n p := by
    have hstep1 : wConv (wConv a b) c n
        = ∑' k : ℤ, ∑' m : ℤ, (a m * b (k - m)) * c (n - k) := by
      unfold wConv
      refine tsum_congr ?_
      intro k
      rw [← (summable_conv_term ha hb k).tsum_mul_right (c (n - k))]
    rw [hstep1, ← hG.tsum_prod, ← Equiv.tsum_eq shearA (triF a b c n)]
    refine tsum_congr ?_
    rintro ⟨k, m⟩
    rw [shearA_apply, triF]
    have he : n - m - (k - m) = n - k := by ring
    rw [he, mul_assoc]
  rw [hLHS, hRHS]
end Chemotaxis.Wiener
end


