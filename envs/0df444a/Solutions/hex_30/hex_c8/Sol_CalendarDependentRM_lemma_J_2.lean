-- Prove2me | solution 1 for CalendarDependentRM.lemma_J_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:58:09.172191+00:00
-- url     : https://prove2.me/submissions/d5e66e06-0b04-4a9d-8c2c-b7c58342cc4a

import Mathlib
import Definitions.hex_51.hex_34.Def_CalendarDependentRM_DemandChain_Qker
open scoped Classical

namespace CalendarDependentRM.LemmaJ2Aux

open CalendarDependentRM

variable {T : ℕ} (D0 : Fin T) (tr : ℕ → Fin T → Fin T → ℝ)

/-- Demand before index `k` on a path of length `n`. -/
def pv {n : ℕ} (d : Fin n → Fin T) (k : ℕ) : Fin T :=
  if k = 0 then D0 else if h : k - 1 < n then d ⟨k - 1, h⟩ else D0

/-- Path probability for a path of length `n`. -/
noncomputable def pp {n : ℕ} (d : Fin n → Fin T) : ℝ :=
  ∏ k : Fin n, tr k (pv D0 d k) (d k)

/-- Law of the demand before index `k`. -/
noncomputable def gm : ℕ → Fin T → ℝ
  | 0, q => if D0 = q then 1 else 0
  | k + 1, q => ∑ p, gm k p * tr k p q

lemma pv_snoc {n : ℕ} (d : Fin n → Fin T) (x : Fin T) (k : ℕ) (hk : k ≤ n) :
    pv D0 (Fin.snoc d x : Fin (n + 1) → Fin T) k = pv D0 d k := by
  unfold pv
  by_cases h0 : k = 0
  · simp [h0]
  · have h1 : k - 1 < n := by omega
    have h2 : k - 1 < n + 1 := by omega
    simp only [h0, if_false, dif_pos h1, dif_pos h2]
    simp [Fin.snoc, h1]

lemma pp_snoc {n : ℕ} (d : Fin n → Fin T) (x : Fin T) :
    pp D0 tr (Fin.snoc d x : Fin (n + 1) → Fin T) = pp D0 tr d * tr n (pv D0 d n) x := by
  unfold pp
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.val_castSucc, pv_snoc D0 d x i (by omega), Fin.snoc_castSucc]
  · rw [Fin.val_last, pv_snoc D0 d x n le_rfl, Fin.snoc_last]

lemma sum_snoc {n : ℕ} (F : (Fin (n + 1) → Fin T) → ℝ) :
    ∑ d, F d = ∑ d : Fin n → Fin T, ∑ x, F (Fin.snoc d x) := by
  rw [← (Fin.snocEquiv (fun _ => Fin T)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

lemma pv_last {n : ℕ} (d : Fin (n + 1) → Fin T) : pv D0 d (n + 1) = d (Fin.last n) := by
  simp [pv, Fin.last]

lemma law_prev (n : ℕ) (g : Fin T → ℝ) :
    ∑ d : Fin n → Fin T, pp D0 tr d * g (pv D0 d n) = ∑ q, gm D0 tr n q * g q := by
  induction n generalizing g with
  | zero => simp [pp, pv, gm]
  | succ n ih =>
    rw [sum_snoc]
    have := ih (fun q => ∑ x, tr n q x * g x)
    simp only [pp_snoc, pv_last, Fin.snoc_last]
    calc ∑ d : Fin n → Fin T, ∑ x, pp D0 tr d * tr n (pv D0 d n) x * g x
        = ∑ d : Fin n → Fin T, pp D0 tr d * ∑ x, tr n (pv D0 d n) x * g x := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ q, gm D0 tr n q * ∑ x, tr n q x * g x := this
      _ = ∑ x, gm D0 tr (n + 1) x * g x := by
          simp only [gm, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma law_joint (N : ℕ) (hsum : ∀ k < N, ∀ q, ∑ p, tr k q p = 1) (n : ℕ) (hn : n ≤ N)
    (k : ℕ) (hk : k < n) (f : Fin T → Fin T → ℝ) :
    ∑ d : Fin n → Fin T, pp D0 tr d * f (pv D0 d k) (d ⟨k, hk⟩) =
      ∑ q, ∑ p, gm D0 tr k q * tr k q p * f q p := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum_snoc]
    simp only [pp_snoc]
    by_cases hkn : k = n
    · subst hkn
      have := law_prev D0 tr k (fun q => ∑ x, tr k q x * f q x)
      simp only [pv_snoc D0 _ _ k le_rfl]
      calc ∑ d : Fin k → Fin T, ∑ x, pp D0 tr d * tr k (pv D0 d k) x *
              f (pv D0 d k) ((Fin.snoc d x : Fin (k + 1) → Fin T) ⟨k, hk⟩)
          = ∑ d : Fin k → Fin T, pp D0 tr d * ∑ x, tr k (pv D0 d k) x * f (pv D0 d k) x := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            have : (⟨k, hk⟩ : Fin (k + 1)) = Fin.last k := rfl
            rw [this, Fin.snoc_last]; ring
        _ = _ := this
        _ = _ := by
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · have hk' : k < n := by omega
      rw [← ih (by omega) hk']
      refine Finset.sum_congr rfl fun d _ => ?_
      have hc : (⟨k, hk⟩ : Fin (n + 1)) = Fin.castSucc ⟨k, hk'⟩ := rfl
      have hp : ∀ x, pv D0 (Fin.snoc d x : Fin (n + 1) → Fin T) k = pv D0 d k :=
        fun x => pv_snoc D0 d x k (by omega)
      simp only [hp, hc, Fin.snoc_castSucc]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsum n (by omega)]
      ring

open DemandChain in
/-- Kernels of `C`, extended by `0` past the last stage. -/
noncomputable def trOf {K T : ℕ} (C : DemandChain K T) (k : ℕ) (q p : Fin T) : ℝ :=
  if h : k < K then C.trans ⟨k, h⟩ q p else 0

lemma pathProb_eq {K T : ℕ} (C : DemandChain K T) (d : Fin K → Fin T) :
    C.pathProb d = pp C.D0 (trOf C) d := by
  unfold DemandChain.pathProb pp
  refine Finset.prod_congr rfl fun k _ => ?_
  have hp : C.prev d k = pv C.D0 d k := by
    unfold DemandChain.prev pv
    by_cases h0 : (k : ℕ) = 0
    · simp [h0]
    · simp [h0, show (k : ℕ) - 1 < K by omega]
  simp [trOf, hp]

/-- Shared marginal lemma: the joint law of `(D^{k-1}, D^k)` is `gm k q * trans k q p`. -/
lemma sum_pathProb_prev {K T : ℕ} (C : DemandChain K T) (k : Fin K) (f : Fin T → Fin T → ℝ) :
    ∑ d, C.pathProb d * f (C.prev d k) (d k) =
      ∑ q, ∑ p, gm C.D0 (trOf C) k q * C.trans k q p * f q p := by
  have hsum : ∀ k < K, ∀ q, ∑ p, trOf C k q p = 1 := fun k hk q => by
    simp [trOf, hk, C.trans_sum]
  have h := law_joint C.D0 (trOf C) K hsum K le_rfl k k.isLt f
  have hp : ∀ d : Fin K → Fin T, C.prev d k = pv C.D0 d k := fun d => by
    unfold DemandChain.prev pv
    by_cases h0 : (k : ℕ) = 0
    · simp [h0]
    · simp [h0, show (k : ℕ) - 1 < K by omega]
  simp only [pathProb_eq, hp]
  rw [h]
  simp [trOf, k.isLt]

lemma marginal_eq {K T : ℕ} (C : DemandChain K T) (k : Fin K) (q : Fin T) :
    C.marginal k q = gm C.D0 (trOf C) ((k : ℕ) + 1) q := by
  have h := sum_pathProb_prev C k (fun _ p => if p = q then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  have h2 : C.marginal k q = ∑ d, if d k = q then C.pathProb d else 0 := by
    unfold DemandChain.marginal DemandChain.prob
    exact Finset.sum_congr rfl fun d _ => by congr 1
  rw [h2, h]
  simp [gm, trOf, k.isLt]

lemma gm_sum {K T : ℕ} (C : DemandChain K T) :
    ∀ j ≤ K, ∑ q, gm C.D0 (trOf C) j q = 1 := by
  intro j
  induction j with
  | zero => intro _; simp [gm]
  | succ j ih =>
    intro hj
    simp only [gm]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have : ∀ p, ∑ q, trOf C j p q = 1 := fun p => by
      simp [trOf, show j < K by omega, C.trans_sum]
    simp [this, ih (by omega)]

lemma ms_sum {K T : ℕ} (C : DemandChain K T) (k : ℕ) (p : Fin T) :
    ∀ n, k + n < K → ∑ q, DemandChain.multiStep C.trans k n p q = 1 := by
  intro n
  induction n with
  | zero => intro _; simp [DemandChain.multiStep]
  | succ n ih =>
    intro hn
    simp only [DemandChain.multiStep, dif_pos (show k + n + 1 < K by omega)]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, C.trans_sum, mul_one]
    exact ih (by omega)

lemma main {K T : ℕ} (C : DemandChain K T) {ε : ℝ} (hε1 : ε ≠ 1) (k : ℕ) (p : Fin T) :
    ∀ n, k + n < K → ∀ q,
      DemandChain.multiStep C.trans k n p q - gm C.D0 (trOf C) (k + n + 1) q =
        (1 - ε) ^ n * (DemandChain.multiStep (C.Qker ε) k n p q - gm C.D0 (trOf C) (k + n + 1) q) := by
  have hc : (1 - ε) ≠ 0 := sub_ne_zero.mpr (Ne.symm hε1)
  intro n
  induction n with
  | zero => intro _ q; simp [DemandChain.multiStep]
  | succ n ih =>
    intro hn q
    have hm : k + n + 1 < K := by omega
    set G := gm C.D0 (trOf C)
    set a := fun s => DemandChain.multiStep C.trans k n p s
    set b := fun s => DemandChain.multiStep (C.Qker ε) k n p s
    set tr := C.trans ⟨k + n + 1, hm⟩
    have hG' : G (k + (n + 1) + 1) q = ∑ s, G (k + n + 1) s * tr s q := by
      show gm _ _ (k + n + 1 + 1) q = _
      simp [gm, trOf, hm, tr, G]
    have hQ : ∀ s, C.Qker ε ⟨k + n + 1, hm⟩ s q =
        (1 / (1 - ε)) * (tr s q - ε * G (k + (n + 1) + 1) q) := fun s => by
      simp only [DemandChain.Qker, marginal_eq]; rfl
    have hsa : ∑ s, a s = 1 := ms_sum C k p n (by omega)
    have hsg : ∑ s, G (k + n + 1) s = 1 := gm_sum C _ (by omega)
    have ih' := fun s => ih (by omega) s
    have hab : ∑ s, (b s - G (k + n + 1) s) = 0 := by
      have : (1 - ε) ^ n * ∑ s, (b s - G (k + n + 1) s) = 0 := by
        rw [Finset.mul_sum, ← Finset.sum_congr rfl fun s _ => ih' s, Finset.sum_sub_distrib]
        change ∑ s, a s - _ = 0
        rw [hsa, hsg]; ring
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hc)
    have hD : DemandChain.multiStep C.trans k (n + 1) p q = ∑ s, a s * tr s q := by
      simp [DemandChain.multiStep, hm, a, tr]
    have hY : DemandChain.multiStep (C.Qker ε) k (n + 1) p q =
        ∑ s, b s * C.Qker ε ⟨k + n + 1, hm⟩ s q := by
      simp [DemandChain.multiStep, hm, b]
    rw [hD, hY]
    simp only [hQ]
    set g' := G (k + (n + 1) + 1) q
    have e1 : ∑ s, b s * (1 / (1 - ε) * (tr s q - ε * g')) - g' =
        1 / (1 - ε) * ∑ s, (b s - G (k + n + 1) s) * tr s q := by
      have hb : ∑ s, b s = 1 := by
        have := hab; rw [Finset.sum_sub_distrib, hsg] at this; linarith
      have : ∑ s, b s * (1 / (1 - ε) * (tr s q - ε * g')) =
          1 / (1 - ε) * (∑ s, b s * tr s q) - 1 / (1 - ε) * ε * g' * ∑ s, b s := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [this, hb]
      have h3 : ∑ s, (b s - G (k + n + 1) s) * tr s q = ∑ s, b s * tr s q - g' := by
        rw [hG', ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [h3]
      field_simp
      ring
    have e2 : ∑ s, a s * tr s q - g' = (1 - ε) ^ n * ∑ s, (b s - G (k + n + 1) s) * tr s q := by
      rw [hG', ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have := ih' s
      change a s - G (k + n + 1) s = (1 - ε) ^ n * (b s - G (k + n + 1) s) at this
      linear_combination tr s q * this
    rw [e1, e2, pow_succ]
    field_simp


/-- Multi-step kernel for `ℕ`-indexed kernels. -/
noncomputable def ms (tr : ℕ → Fin T → Fin T → ℝ) (k : ℕ) : ℕ → Fin T → Fin T → ℝ
  | 0, p, q => if p = q then 1 else 0
  | m + 1, p, q => ∑ s, ms tr k m p s * tr (k + m + 1) s q

lemma pv_succ {n : ℕ} (d : Fin n → Fin T) (hn : 0 < n) : pv D0 d n = d ⟨n - 1, by omega⟩ := by
  unfold pv
  simp [show n ≠ 0 by omega, show n - 1 < n by omega]

lemma markov (N : ℕ) (hsum : ∀ k < N, ∀ q, ∑ p, tr k q p = 1) (k : ℕ) (f : Fin T → Fin T → ℝ) :
    ∀ (n : ℕ), n ≤ N → ∀ (j : ℕ) (hkj : k ≤ j) (hj : j < n) (g : Fin T → ℝ),
    ∑ d : Fin n → Fin T, pp D0 tr d * f (pv D0 d k) (d ⟨k, by omega⟩) * g (d ⟨j, hj⟩) =
      ∑ d : Fin n → Fin T, pp D0 tr d * f (pv D0 d k) (d ⟨k, by omega⟩) *
        ∑ y, ms tr k (j - k) (d ⟨k, by omega⟩) y * g y := by
  intro n
  induction n with
  | zero => intro _ j _ hj; omega
  | succ n ih =>
    intro hn j hkj hj g
    rw [sum_snoc, sum_snoc]
    simp only [pp_snoc]
    have hk' : k < n + 1 := by omega
    have hpk : ∀ (d : Fin n → Fin T) x, pv D0 (Fin.snoc d x : Fin (n + 1) → Fin T) k = pv D0 d k :=
      fun d x => pv_snoc D0 d x k (by omega)
    by_cases hjn : j = n
    · subst hjn
      by_cases hkj' : k = j
      · subst hkj'
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun x _ => ?_
        simp [ms]
      · have hkn : k < j := by omega
        have hc : (⟨k, by omega⟩ : Fin (j + 1)) = Fin.castSucc ⟨k, hkn⟩ := rfl
        have hl : (⟨j, hj⟩ : Fin (j + 1)) = Fin.last j := rfl
        simp only [hpk, hc, hl, Fin.snoc_castSucc, Fin.snoc_last]
        have h0 : 0 < j := by omega
        have IH := ih (by omega) (j - 1) (by omega) (by omega) (fun z => ∑ x, tr j z x * g x)
        calc ∑ d : Fin j → Fin T, ∑ x, pp D0 tr d * tr j (pv D0 d j) x *
                f (pv D0 d k) (d ⟨k, hkn⟩) * g x
            = ∑ d : Fin j → Fin T, pp D0 tr d * f (pv D0 d k) (d ⟨k, hkn⟩) *
                (fun z => ∑ x, tr j z x * g x) (d ⟨j - 1, by omega⟩) := by
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [pv_succ D0 d h0, Finset.mul_sum]
              exact Finset.sum_congr rfl fun x _ => by ring
          _ = _ := IH
          _ = ∑ d : Fin j → Fin T, ∑ x, pp D0 tr d * tr j (pv D0 d j) x *
                f (pv D0 d k) (d ⟨k, hkn⟩) * ∑ y, ms tr k (j - k) (d ⟨k, hkn⟩) y * g y := by
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hsum j (by omega), mul_one]
              have he : j - k = (j - 1 - k) + 1 := by omega
              rw [he]
              simp only [ms, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ => ?_
              rw [show k + (j - 1 - k) + 1 = j by omega]
              ring
    · have hjn' : j < n := by omega
      have hc : (⟨k, by omega⟩ : Fin (n + 1)) = Fin.castSucc ⟨k, by omega⟩ := rfl
      have hcj : (⟨j, hj⟩ : Fin (n + 1)) = Fin.castSucc ⟨j, hjn'⟩ := rfl
      simp only [hpk, hc, hcj, Fin.snoc_castSucc]
      have IH := ih (by omega) j hkj hjn' g
      calc ∑ d : Fin n → Fin T, ∑ x, pp D0 tr d * tr n (pv D0 d n) x *
              f (pv D0 d k) (d ⟨k, by omega⟩) * g (d ⟨j, hjn'⟩)
          = ∑ d : Fin n → Fin T, pp D0 tr d * f (pv D0 d k) (d ⟨k, by omega⟩) * g (d ⟨j, hjn'⟩) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hsum n (by omega)]
            ring
        _ = _ := IH
        _ = _ := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hsum n (by omega)]
            ring

lemma ms_eq {K T : ℕ} (C : DemandChain K T) (k : ℕ) (p q : Fin T) :
    ∀ n, ms (trOf C) k n p q = DemandChain.multiStep C.trans k n p q := by
  intro n
  induction n generalizing q with
  | zero => simp [ms, DemandChain.multiStep]
  | succ n ih =>
    simp only [ms, DemandChain.multiStep]
    split_ifs with h
    · exact Finset.sum_congr rfl fun s _ => by rw [ih]; simp [trOf, h]
    · exact Finset.sum_eq_zero fun s _ => by simp [trOf, h]

lemma gm_nonneg {K T : ℕ} (C : DemandChain K T) : ∀ j q, 0 ≤ gm C.D0 (trOf C) j q := by
  intro j
  induction j with
  | zero => intro q; simp only [gm]; split_ifs <;> norm_num
  | succ j ih =>
    intro q; simp only [gm]
    refine Finset.sum_nonneg fun p _ => mul_nonneg (ih p) ?_
    unfold trOf; split_ifs
    · exact C.trans_nonneg _ _ _
    · exact le_rfl

lemma j1 {K T : ℕ} (C : DemandChain K T) {ε : ℝ} (hε : 0 < ε)
    (hmin : C.Minorized ε) (k ℓ : Fin K) (hkℓ : k < ℓ) (p q : Fin T) :
    DemandChain.multiStep C.trans k ((ℓ : ℕ) - k) p q - C.marginal ℓ q =
      (1 - ε) ^ ((ℓ : ℕ) - k) *
        (DemandChain.multiStep (C.Qker ε) k ((ℓ : ℕ) - k) p q - C.marginal ℓ q) := by
  have hkl : (k : ℕ) < ℓ := hkℓ
  rw [marginal_eq]
  by_cases hε1 : ε = 1
  · subst hε1
    have hl0 : (ℓ : ℕ) ≠ 0 := by omega
    have hT : Fintype.card (Fin T) ≤ 1 := by
      have h1 := C.trans_sum ℓ q
      have h2 : ∑ _r : Fin T, (1 : ℝ) ≤ ∑ r, C.trans ℓ q r :=
        Finset.sum_le_sum fun r _ => hmin ℓ hl0 q r
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, h1] at h2
      exact_mod_cast h2
    have hs : ∀ (f : Fin T → ℝ), ∑ r, f r = f q := fun f => by
      rw [Fintype.sum_eq_single q]
      intro r _; exact absurd (Fintype.card_le_one_iff.mp hT r q) ‹_›
    have h1 := ms_sum C k p ((ℓ : ℕ) - k) (by omega)
    have h2 := gm_sum C ((ℓ : ℕ) + 1) (by omega)
    rw [hs] at h1 h2
    rw [h1, h2, sub_self, zero_pow (by omega), zero_mul]
  · have := main C hε1 k p ((ℓ : ℕ) - k) (by omega) q
    rwa [show (k : ℕ) + ((ℓ : ℕ) - k) + 1 = (ℓ : ℕ) + 1 by omega] at this

lemma marg_sum {K T : ℕ} (C : DemandChain K T) (k : Fin K) : ∑ q, C.marginal k q = 1 := by
  simp only [marginal_eq]; exact gm_sum C _ (by omega)

lemma marg_mem {K T : ℕ} (C : DemandChain K T) (k : Fin K) (q : Fin T) :
    0 ≤ C.marginal k q ∧ C.marginal k q ≤ 1 := by
  have h0 : ∀ r, 0 ≤ C.marginal k r := fun r => by rw [marginal_eq]; exact gm_nonneg C _ _
  refine ⟨h0 q, ?_⟩
  rw [← marg_sum C k]
  exact Finset.single_le_sum (fun r _ => h0 r) (Finset.mem_univ q)

lemma qstoch {K T : ℕ} (C : DemandChain K T) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hmin : C.Minorized ε) (k : ℕ) (p : Fin T) :
    ∀ n, k + n < K → (∀ q, 0 ≤ DemandChain.multiStep (C.Qker ε) k n p q) ∧
      ∑ q, DemandChain.multiStep (C.Qker ε) k n p q = 1 := by
  intro n
  induction n with
  | zero => intro _; refine ⟨fun q => ?_, ?_⟩ <;> simp [DemandChain.multiStep]; split_ifs <;> norm_num
  | succ n ih =>
    intro hn
    obtain ⟨ih0, ih1⟩ := ih (by omega)
    have hm : k + n + 1 < K := by omega
    have hQ0 : ∀ s q, 0 ≤ C.Qker ε ⟨k + n + 1, hm⟩ s q := fun s q => by
      unfold DemandChain.Qker
      refine mul_nonneg (by have : 0 < 1 - ε := by linarith
                            positivity) ?_
      have h1 := hmin ⟨k + n + 1, hm⟩ (by simp) s q
      have h2 := (marg_mem C ⟨k + n + 1, hm⟩ q).2
      nlinarith
    have hQ1 : ∀ s, ∑ q, C.Qker ε ⟨k + n + 1, hm⟩ s q = 1 := fun s => by
      unfold DemandChain.Qker
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, C.trans_sum, marg_sum]
      have : (1 - ε) ≠ 0 := by linarith
      field_simp
    simp only [DemandChain.multiStep, dif_pos hm]
    refine ⟨fun q => Finset.sum_nonneg fun s _ => mul_nonneg (ih0 s) (hQ0 s q), ?_⟩
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hQ1, mul_one]
    exact ih1

lemma gap {K T : ℕ} (C : DemandChain K T) {ε : ℝ} (hε : 0 < ε)
    (hmin : C.Minorized ε) (k ℓ : Fin K) (hkℓ : k < ℓ) (x q : Fin T) :
    |DemandChain.multiStep C.trans k ((ℓ : ℕ) - k) x q - C.marginal ℓ q| ≤
      (1 - ε) ^ ((ℓ : ℕ) - k) := by
  have hkl : (k : ℕ) < ℓ := hkℓ
  rw [j1 C hε hmin k ℓ hkℓ x q]
  have hl0 : (ℓ : ℕ) ≠ 0 := by omega
  have hε1 : ε ≤ 1 := by
    have := hmin ℓ hl0 q q
    have h2 : C.trans ℓ q q ≤ 1 := by
      rw [← C.trans_sum ℓ q]
      exact Finset.single_le_sum (fun r _ => C.trans_nonneg ℓ q r) (Finset.mem_univ q)
    linarith
  rcases hε1.lt_or_eq with hlt | heq
  · rw [abs_mul, abs_of_nonneg (pow_nonneg (by linarith) _)]
    refine mul_le_of_le_one_right (pow_nonneg (by linarith) _) ?_
    obtain ⟨h0, h1⟩ := qstoch C hε hlt hmin k x ((ℓ : ℕ) - k) (by omega)
    have hle : DemandChain.multiStep (C.Qker ε) k ((ℓ : ℕ) - k) x q ≤ 1 := by
      rw [← h1]; exact Finset.single_le_sum (fun r _ => h0 r) (Finset.mem_univ q)
    have := marg_mem C ℓ q
    rw [abs_le]; constructor <;> linarith [h0 q]
  · subst heq
    rw [sub_self, zero_pow (by omega), zero_mul, abs_zero]

lemma prev_eq {K T : ℕ} (C : DemandChain K T) (d : Fin K → Fin T) (k : Fin K) :
    C.prev d k = pv C.D0 d k := by
  unfold DemandChain.prev pv
  by_cases h0 : (k : ℕ) = 0
  · simp [h0]
  · simp [h0, show (k : ℕ) - 1 < K by omega]

lemma markovC {K T : ℕ} (C : DemandChain K T) (k ℓ : Fin K) (hkℓ : k ≤ ℓ)
    (F : Fin T → Fin T → ℝ) (g : Fin T → ℝ) :
    ∑ d, C.pathProb d * F (C.prev d k) (d k) * g (d ℓ) =
      ∑ r, ∑ x, gm C.D0 (trOf C) k r * C.trans k r x *
        (F r x * ∑ y, DemandChain.multiStep C.trans k ((ℓ : ℕ) - k) x y * g y) := by
  have hsum : ∀ k < K, ∀ q, ∑ p, trOf C k q p = 1 := fun k hk q => by
    simp [trOf, hk, C.trans_sum]
  have h := markov C.D0 (trOf C) K hsum k F K le_rfl ℓ hkℓ ℓ.isLt g
  simp only [Fin.eta] at h
  have e1 : ∑ d, C.pathProb d * F (C.prev d k) (d k) * g (d ℓ) =
      ∑ d, pp C.D0 (trOf C) d * F (pv C.D0 d k) (d k) * g (d ℓ) := by
    simp only [pathProb_eq, prev_eq]
  rw [e1, h, ← sum_pathProb_prev C k (fun a b =>
    F a b * ∑ y, DemandChain.multiStep C.trans k ((ℓ : ℕ) - k) b y * g y)]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [pathProb_eq, prev_eq, ms_eq, mul_assoc]

end CalendarDependentRM.LemmaJ2Aux

theorem solution {K T : ℕ} (C : CalendarDependentRM.DemandChain K T) {ε : ℝ} (hε : 0 < ε)
    (hmin : C.Minorized ε) (k ℓ : Fin K) (hkℓ : k < ℓ) (s q : Fin T) :
    ∑ p, |C.condProb (C.reach k s p) (fun d => d ℓ = q) - C.prob (C.reach k s p)| ≤
      (1 / ε) * (1 - ε) ^ ((ℓ : ℕ) - k) := by
  open CalendarDependentRM CalendarDependentRM.LemmaJ2Aux in
  have hkl : (k : ℕ) < ℓ := hkℓ
  set n := (ℓ : ℕ) - k
  set m := C.marginal ℓ q with hmdef
  set M := fun x => DemandChain.multiStep C.trans k n x q
  set w := fun p x => gm C.D0 (trOf C) k p * C.trans k p x
  have hw0 : ∀ p x, 0 ≤ w p x := fun p x => mul_nonneg (gm_nonneg C _ _) (C.trans_nonneg _ _ _)
  have hA : ∀ p, C.prob (fun d => C.reach k s p d ∧ d ℓ = q) =
      ∑ x, w p x * ((if s ≤ x then 1 else 0) * M x) := by
    intro p
    have h := markovC C k ℓ hkℓ.le (fun a b => if s ≤ b ∧ a = p then 1 else 0)
      (fun y => if y = q then 1 else 0)
    have e : C.prob (fun d => C.reach k s p d ∧ d ℓ = q) =
        ∑ d, C.pathProb d * (if s ≤ d k ∧ C.prev d k = p then 1 else 0) *
          (if d ℓ = q then 1 else 0) := by
      unfold DemandChain.prob
      refine Finset.sum_congr rfl fun d _ => ?_
      unfold DemandChain.reach; split_ifs <;> simp_all
    rw [e, h]
    rw [Fintype.sum_eq_single p (fun r hr => Finset.sum_eq_zero fun x _ => by simp [hr])]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [M, w, n]
  have hB : ∀ p, C.prob (C.reach k s p) = ∑ x, w p x * (if s ≤ x then 1 else 0) := by
    intro p
    have h := sum_pathProb_prev C k (fun a b => if s ≤ b ∧ a = p then 1 else 0)
    have e : C.prob (C.reach k s p) =
        ∑ d, C.pathProb d * (if s ≤ d k ∧ C.prev d k = p then 1 else 0) := by
      unfold DemandChain.prob
      refine Finset.sum_congr rfl fun d _ => ?_
      unfold DemandChain.reach; split_ifs <;> simp_all
    rw [e, h]
    rw [Fintype.sum_eq_single p (fun r hr => Finset.sum_eq_zero fun x _ => by simp [hr])]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [w]
  have hm : ε ≤ m := by
    have hl0 : (ℓ : ℕ) ≠ 0 := by omega
    rw [hmdef, marginal_eq]
    simp only [gm, trOf, ℓ.isLt, dif_pos]
    calc ε = ∑ r, gm C.D0 (trOf C) ℓ r * ε := by
            rw [← Finset.sum_mul, gm_sum C _ (by omega), one_mul]
      _ ≤ _ := Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (hmin ℓ hl0 r q) (gm_nonneg C _ _)
  have hmpos : 0 < m := lt_of_lt_of_le hε hm
  have hc0 : 0 ≤ (1 - ε) ^ n := le_trans (abs_nonneg _) (gap C hε hmin k ℓ hkℓ C.D0 q)
  have hterm : ∀ p, |C.condProb (C.reach k s p) (fun d => d ℓ = q) - C.prob (C.reach k s p)| ≤
      (1 - ε) ^ n * (∑ x, w p x) / m := by
    intro p
    have hcp : C.condProb (C.reach k s p) (fun d => d ℓ = q) =
        C.prob (fun d => C.reach k s p d ∧ d ℓ = q) / m := rfl
    rw [hcp, hA, hB]
    have e : (∑ x, w p x * ((if s ≤ x then 1 else 0) * M x)) / m -
        ∑ x, w p x * (if s ≤ x then 1 else 0) =
        (∑ x, w p x * (if s ≤ x then 1 else 0) * (M x - m)) / m := by
      field_simp
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e, abs_div, abs_of_pos hmpos]
    refine div_le_div_of_nonneg_right ?_ hmpos.le
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hw0 p x)]
    have h1 : |(if s ≤ x then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
    have h2 := gap C hε hmin k ℓ hkℓ x q
    calc w p x * |(if s ≤ x then (1 : ℝ) else 0)| * |M x - m|
        ≤ w p x * 1 * (1 - ε) ^ n := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (hw0 p x)) h2 (abs_nonneg _)
            (by simpa using hw0 p x)
      _ = _ := by ring
  have hsw : ∑ p, ∑ x, w p x = 1 := by
    simp only [w, ← Finset.mul_sum, C.trans_sum, mul_one]
    exact gm_sum C _ (by omega)
  calc ∑ p, |C.condProb (C.reach k s p) (fun d => d ℓ = q) - C.prob (C.reach k s p)|
      ≤ ∑ p, (1 - ε) ^ n * (∑ x, w p x) / m := Finset.sum_le_sum fun p _ => hterm p
    _ = (1 - ε) ^ n / m := by
        rw [← Finset.sum_div, ← Finset.mul_sum, hsw, mul_one]
    _ ≤ (1 - ε) ^ n / ε := div_le_div_of_nonneg_left hc0 hε hm
    _ = _ := by ring
