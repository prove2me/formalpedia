-- Prove2me | Definitions.hex_bd.hex_39.Def_HSK784_U5
-- name    : HSK784_U5
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T08:35:57.626353+00:00
-- url     : https://prove2.me/theorems/bd39aeda-460d-5f8a-b629-749fd42a5104
-- title:
--   d-Hitting Set element kernel: proof library unit U5
-- statement:
--   Library unit `HSK784_U5` of the machine-checked proof of Theorem 1.1 of Sheng–Xiao, *A Near-Linear Element-Kernel for d-Hitting Set*: the pure kernelization function (core-rule kernel, greedy packing, two-level hashing, the CNF $\Phi_F$ and the variable-pair reduction), its correctness and size analysis (Lemmas 2.2, 2.4, 3.2, 4.2–4.5), its polynomial-time computability, and its implementation on the log-cost RAM with fair coins (structured-command compiler, bootstrap/preprocessing, multitape Turing machine simulator, output decoder). The unit consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   Sheng–Xiao, A Near-Linear Element-Kernel for d-Hitting Set (STOC 2027 #784, mission resources), Theorem 1.1 and Sections 2-4

import Definitions.hex_76.hex_64.Def_HSK784_U2
import Definitions.hex_23.hex_6a.Def_HSK784_U3

section
open HSElemKernel
namespace HSK
namespace EC
open EB ES
section
variable (y : Lay) (X : List ℕ) (Z T : Finset ℕ) (hf : ℕ → ℕ) (gf : ℕ → ℕ → ℕ) (σ : ℕ → ℕ)
open Classical in
noncomputable def Wv (c r : ℕ) : Bool := decide (r = σ c)
open Classical in
noncomputable def Av (c j : ℕ) : Bool := decide (∃ u ∈ T, hf u = c ∧ gf (σ c) u = j)
open Classical in
noncomputable def Zv (c j β : ℕ) : Bool :=
  decide (∃ u ∈ T, hf u = c ∧ gf (σ c) u = j ∧ u.testBit β = true)
noncomputable def Pv (c r j β' : ℕ) : Bool :=
  !Wv σ c r || (if β' = 0 then Av T hf gf σ c j else if β' % 2 = 1 then
    !Zv T hf gf σ c j ((β' - 1) / 2) else Zv T hf gf σ c j ((β' - 2) / 2))
open Classical in
noncomputable def Yv (c r : ℕ) : Bool := decide (σ c ≤ r)
open Classical in
noncomputable def a0 (v : ℕ) : Bool :=
  if v < y.nX then decide (X.getD v 0 ∈ Z)
  else if v < y.base2 then Wv σ ((v - y.nX) / y.t) ((v - y.nX) % y.t)
  else if v < y.base3 then Av T hf gf σ ((v - y.base2) / y.Q) ((v - y.base2) % y.Q)
  else if v < y.base4 then Zv T hf gf σ ((v - y.base3) / y.ℓ / y.Q) ((v - y.base3) / y.ℓ % y.Q)
    ((v - y.base3) % y.ℓ)
  else if v < y.base5 then Pv T hf gf σ ((v - y.base4) / (2 * y.ℓ + 1) / y.Q / y.t)
    ((v - y.base4) / (2 * y.ℓ + 1) / y.Q % y.t) ((v - y.base4) / (2 * y.ℓ + 1) % y.Q)
    ((v - y.base4) % (2 * y.ℓ + 1))
  else Yv σ ((v - y.base5) / y.t) ((v - y.base5) % y.t)
noncomputable def xval (i : ℕ) : Bool := a0 y X Z T hf gf σ (y.xs.getD i 0)
noncomputable def Vv (i : ℕ) : ℕ :=
  2 ^ y.p - 1 - y.k + ∑ i' ∈ Finset.range i, (xval y X Z T hf gf σ i').toNat
noncomputable def asg (v : ℕ) : Bool :=
  if v < y.base6 then a0 y X Z T hf gf σ v
  else if v < y.base7 then
    (Vv y X Z T hf gf σ ((v - y.base6) / y.p)).testBit ((v - y.base6) % y.p)
  else carry (Vv y X Z T hf gf σ ((v - y.base7) / (y.p + 1)))
    (xval y X Z T hf gf σ ((v - y.base7) / (y.p + 1))) ((v - y.base7) % (y.p + 1))
lemma a0_X {i : ℕ} (hi : i < y.nX) : a0 y X Z T hf gf σ i = decide (X.getD i 0 ∈ Z) := by
  unfold a0; rw [if_pos hi]
lemma a0_W {c r : ℕ} (hc : c < y.B) (hr : r < y.t) :
    a0 y X Z T hf gf σ (y.vW c r) = Wv σ c r := by
  have h1 := lt_mul_of c r y.t y.B hc hr
  have e : y.vW c r - y.nX = c * y.t + r := by unfold Lay.vW; omega
  unfold a0
  rw [if_neg (by unfold Lay.vW; omega), if_pos (by unfold Lay.vW Lay.base2; omega), e,
    (dm c r y.t hr).1, (dm c r y.t hr).2]
lemma a0_A {c j : ℕ} (hc : c < y.B) (hj : j < y.Q) :
    a0 y X Z T hf gf σ (y.vA c j) = Av T hf gf σ c j := by
  have h1 := lt_mul_of c j y.Q y.B hc hj
  have e : y.vA c j - y.base2 = c * y.Q + j := by unfold Lay.vA; omega
  unfold a0
  rw [if_neg (by simp only [Lay.vA, Lay.base2]; omega), if_neg (by unfold Lay.vA; omega),
    if_pos (by simp only [Lay.vA, Lay.base3]; omega), e, (dm c j y.Q hj).1, (dm c j y.Q hj).2]
lemma a0_Z {c j β : ℕ} (hc : c < y.B) (hj : j < y.Q) (hβ : β < y.ℓ) :
    a0 y X Z T hf gf σ (y.vZ c j β) = Zv T hf gf σ c j β := by
  have h1 := lt_mul_of c j y.Q y.B hc hj
  have h2 := lt_mul_of (c * y.Q + j) β y.ℓ (y.B * y.Q) h1 hβ
  have e : y.vZ c j β - y.base3 = (c * y.Q + j) * y.ℓ + β := by unfold Lay.vZ; omega
  unfold a0
  rw [if_neg (by simp only [Lay.vZ, Lay.base3, Lay.base2]; omega),
    if_neg (by simp only [Lay.vZ, Lay.base3]; omega), if_neg (by unfold Lay.vZ; omega),
    if_pos (by simp only [Lay.vZ, Lay.base4]; omega), e, (dm _ β y.ℓ hβ).1, (dm _ β y.ℓ hβ).2,
    (dm c j y.Q hj).1, (dm c j y.Q hj).2]
lemma a0_P {c r j β' : ℕ} (hc : c < y.B) (hr : r < y.t) (hj : j < y.Q)
    (hβ : β' < 2 * y.ℓ + 1) :
    a0 y X Z T hf gf σ (y.vP c r j β') = Pv T hf gf σ c r j β' := by
  have h1 := lt_mul_of c r y.t y.B hc hr
  have h2 := lt_mul_of (c * y.t + r) j y.Q (y.B * y.t) h1 hj
  have h3 := lt_mul_of ((c * y.t + r) * y.Q + j) β' (2 * y.ℓ + 1) (y.B * y.t * y.Q) h2 hβ
  have e : y.vP c r j β' - y.base4 = ((c * y.t + r) * y.Q + j) * (2 * y.ℓ + 1) + β' := by
    unfold Lay.vP; omega
  unfold a0
  rw [if_neg (by simp only [Lay.vP, Lay.base4, Lay.base3, Lay.base2]; omega),
    if_neg (by simp only [Lay.vP, Lay.base4, Lay.base3]; omega),
    if_neg (by simp only [Lay.vP, Lay.base4]; omega), if_neg (by unfold Lay.vP; omega),
    if_pos (by simp only [Lay.vP, Lay.base5]; omega), e, (dm _ β' _ hβ).1, (dm _ β' _ hβ).2,
    (dm _ j y.Q hj).1, (dm _ j y.Q hj).2, (dm c r y.t hr).1, (dm c r y.t hr).2]
lemma a0_Y {c r : ℕ} (hc : c < y.B) (hr : r < y.t) :
    a0 y X Z T hf gf σ (y.vY c r) = Yv σ c r := by
  have h1 := lt_mul_of c r y.t y.B hc hr
  have e : y.vY c r - y.base5 = c * y.t + r := by unfold Lay.vY; omega
  unfold a0
  rw [if_neg (by simp only [Lay.vY, Lay.base5, Lay.base4, Lay.base3, Lay.base2]; omega),
    if_neg (by simp only [Lay.vY, Lay.base5, Lay.base4, Lay.base3]; omega),
    if_neg (by simp only [Lay.vY, Lay.base5, Lay.base4]; omega),
    if_neg (by simp only [Lay.vY, Lay.base5]; omega), if_neg (by unfold Lay.vY; omega), e,
    (dm c r y.t hr).1, (dm c r y.t hr).2]
lemma asg_low {v : ℕ} (hv : v < y.base6) : asg y X Z T hf gf σ v = a0 y X Z T hf gf σ v := by
  unfold asg; rw [if_pos hv]
lemma le_base6_W {c r : ℕ} (hc : c < y.B) (hr : r < y.t) : y.vW c r < y.base6 := by
  have h1 := lt_mul_of c r y.t y.B hc hr
  simp only [Lay.vW, Lay.base6, Lay.base5, Lay.base4, Lay.base3, Lay.base2]; omega
lemma le_base6_A {c j : ℕ} (hc : c < y.B) (hj : j < y.Q) : y.vA c j < y.base3 := by
  have h1 := lt_mul_of c j y.Q y.B hc hj
  simp only [Lay.vA, Lay.base3]; omega
lemma base3_le_base6 : y.base3 ≤ y.base6 := by
  simp only [Lay.base6, Lay.base5, Lay.base4]; omega
lemma le_base6_Z {c j β : ℕ} (hc : c < y.B) (hj : j < y.Q) (hβ : β < y.ℓ) :
    y.vZ c j β < y.base6 := by
  have h1 := lt_mul_of c j y.Q y.B hc hj
  have h2 := lt_mul_of (c * y.Q + j) β y.ℓ (y.B * y.Q) h1 hβ
  simp only [Lay.vZ, Lay.base6, Lay.base5, Lay.base4]; omega
lemma le_base6_P {c r j β' : ℕ} (hc : c < y.B) (hr : r < y.t) (hj : j < y.Q)
    (hβ : β' < 2 * y.ℓ + 1) : y.vP c r j β' < y.base6 := by
  have h1 := lt_mul_of c r y.t y.B hc hr
  have h2 := lt_mul_of (c * y.t + r) j y.Q (y.B * y.t) h1 hj
  have h3 := lt_mul_of ((c * y.t + r) * y.Q + j) β' (2 * y.ℓ + 1) (y.B * y.t * y.Q) h2 hβ
  simp only [Lay.vP, Lay.base6, Lay.base5]; omega
lemma le_base6_Y {c r : ℕ} (hc : c < y.B) (hr : r < y.t) : y.vY c r < y.base6 := by
  have h1 := lt_mul_of c r y.t y.B hc hr
  simp only [Lay.vY, Lay.base6]; omega
lemma nX_le_base6 : y.nX ≤ y.base6 := by
  simp only [Lay.base6, Lay.base5, Lay.base4, Lay.base3, Lay.base2]; omega
lemma asg_CB {i β : ℕ} (hi : i ≤ y.M0) (hβ : β < y.p) :
    asg y X Z T hf gf σ (y.vCB i β) = (Vv y X Z T hf gf σ i).testBit β := by
  have h1 := lt_mul_of i β y.p (y.M0 + 1) (by omega) hβ
  have e : y.vCB i β - y.base6 = i * y.p + β := by unfold Lay.vCB; omega
  unfold asg
  rw [if_neg (by unfold Lay.vCB; omega), if_pos (by simp only [Lay.vCB, Lay.base7]; omega), e,
    (dm i β y.p hβ).1, (dm i β y.p hβ).2]
lemma asg_CC {i β : ℕ} (hβ : β ≤ y.p) :
    asg y X Z T hf gf σ (y.vCC i β) =
      carry (Vv y X Z T hf gf σ i) (xval y X Z T hf gf σ i) β := by
  have e : y.vCC i β - y.base7 = i * (y.p + 1) + β := by unfold Lay.vCC; omega
  have hb : y.base6 ≤ y.base7 := by unfold Lay.base7; omega
  unfold asg
  rw [if_neg (by unfold Lay.vCC; omega), if_neg (by unfold Lay.vCC; omega), e,
    (dm i β (y.p + 1) (by omega)).1, (dm i β (y.p + 1) (by omega)).2]
lemma xs_lt : ∀ v ∈ y.xs, v < y.base3 := by
  intro v hv
  unfold Lay.xs at hv
  rcases List.mem_append.mp hv with h | h
  · have := List.mem_range.mp h
    have : y.nX ≤ y.base3 := by simp only [Lay.base3, Lay.base2]; omega
    omega
  · obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    exact le_base6_A y (List.mem_range.mp hc) (List.mem_range.mp hj)
lemma xval_eq {i : ℕ} (hi : i < y.M0) :
    xval y X Z T hf gf σ i = asg y X Z T hf gf σ (y.xs.getD i 0) := by
  have hl : i < y.xs.length := by rw [xs_length]; exact hi
  have hm : y.xs.getD i 0 ∈ y.xs := by rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem _
  rw [asg_low _ _ _ _ _ _ _ (lt_of_lt_of_le (xs_lt y _ hm) (base3_le_base6 y))]
  rfl
lemma chain_ok (hσ : ∀ c, σ c < y.t) :
    ∀ cl ∈ y.chainCls, ∃ l ∈ cl, asg y X Z T hf gf σ l.1 = l.2 := by
  intro cl hcl
  obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp hcl
  have hc := List.mem_range.mp hc
  have ht := hσ c
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_cons.mp h with rfl | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      rw [asg_low _ _ _ _ _ _ _ (le_base6_Y y hc (by omega)), a0_Y _ _ _ _ _ _ _ hc (by omega),
        asg_low _ _ _ _ _ _ _ (le_base6_W y hc (by omega)), a0_W _ _ _ _ _ _ _ hc (by omega)]
      simp only [Yv, Wv, decide_eq_false_iff_not, decide_eq_true_eq]; omega
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
      have hr := List.mem_range.mp hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      rw [asg_low _ _ _ _ _ _ _ (le_base6_Y y hc (by omega)), a0_Y _ _ _ _ _ _ _ hc (by omega),
        asg_low _ _ _ _ _ _ _ (le_base6_Y y hc (by omega)), a0_Y _ _ _ _ _ _ _ hc (by omega),
        asg_low _ _ _ _ _ _ _ (le_base6_W y hc (by omega)), a0_W _ _ _ _ _ _ _ hc (by omega)]
      simp only [Yv, Wv, decide_eq_false_iff_not, decide_eq_true_eq]; omega
  · rw [List.mem_singleton] at h; subst h
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_left]
    rw [asg_low _ _ _ _ _ _ _ (le_base6_Y y hc (by omega)), a0_Y _ _ _ _ _ _ _ hc (by omega)]
    simp only [Yv, decide_eq_true_eq]; omega
lemma check_ok : ∀ cl ∈ y.checkCls, ∃ l ∈ cl, asg y X Z T hf gf σ l.1 = l.2 := by
  intro cl hcl
  obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp hcl
  obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp h
  obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp h
  have hc := List.mem_range.mp hc
  have hr := List.mem_range.mp hr
  have hj := List.mem_range.mp hj
  rcases List.mem_cons.mp h with rfl | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    rw [asg_low _ _ _ _ _ _ _ (le_base6_P y hc hr hj (by omega)),
      a0_P _ _ _ _ _ _ _ hc hr hj (by omega),
      asg_low _ _ _ _ _ _ _ (le_base6_W y hc hr), a0_W _ _ _ _ _ _ _ hc hr,
      asg_low _ _ _ _ _ _ _ (lt_of_lt_of_le (le_base6_A y hc hj) (base3_le_base6 y)),
      a0_A _ _ _ _ _ _ _ hc hj]
    unfold Pv
    cases Wv σ c r <;> cases Av T hf gf σ c j <;> simp
  · obtain ⟨β, hβ, h⟩ := List.mem_flatMap.mp h
    have hβ := List.mem_range.mp hβ
    rcases List.mem_cons.mp h with rfl | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      rw [asg_low _ _ _ _ _ _ _ (le_base6_P y hc hr hj (by omega)),
        a0_P _ _ _ _ _ _ _ hc hr hj (by omega),
        asg_low _ _ _ _ _ _ _ (le_base6_W y hc hr), a0_W _ _ _ _ _ _ _ hc hr,
        asg_low _ _ _ _ _ _ _ (le_base6_Z y hc hj hβ), a0_Z _ _ _ _ _ _ _ hc hj hβ]
      unfold Pv
      rw [if_neg (by omega), if_pos (by omega), show (2 * β + 1 - 1) / 2 = β by omega]
      cases Wv σ c r <;> cases Zv T hf gf σ c j β <;> simp
    · rw [List.mem_singleton] at h; subst h
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      rw [asg_low _ _ _ _ _ _ _ (le_base6_P y hc hr hj (by omega)),
        a0_P _ _ _ _ _ _ _ hc hr hj (by omega),
        asg_low _ _ _ _ _ _ _ (le_base6_W y hc hr), a0_W _ _ _ _ _ _ _ hc hr,
        asg_low _ _ _ _ _ _ _ (le_base6_Z y hc hj hβ), a0_Z _ _ _ _ _ _ _ hc hj hβ]
      unfold Pv
      rw [if_neg (by omega), if_neg (by omega), show (2 * β + 2 - 2) / 2 = β by omega]
      cases Wv σ c r <;> cases Zv T hf gf σ c j β <;> simp
lemma cnt_ok (hsum : ∑ i ∈ Finset.range y.M0, (xval y X Z T hf gf σ i).toNat ≤ y.k) :
    ∀ cl ∈ y.cntCls, ∃ l ∈ cl, asg y X Z T hf gf σ l.1 = l.2 := by
  have hkp : y.k < 2 ^ y.p := Nat.lt_size_self _
  have hVs : ∀ i, Vv y X Z T hf gf σ (i + 1) =
      Vv y X Z T hf gf σ i + (xval y X Z T hf gf σ i).toNat := by
    intro i; unfold Vv; rw [Finset.sum_range_succ]; ring
  have hVmono : ∀ i ≤ y.M0, Vv y X Z T hf gf σ i ≤ Vv y X Z T hf gf σ y.M0 := by
    intro i hi
    unfold Vv
    have := Finset.sum_le_sum_of_subset (f := fun i' => (xval y X Z T hf gf σ i').toNat)
      (Finset.range_subset_range.mpr hi)
    omega
  have hVM : Vv y X Z T hf gf σ y.M0 < 2 ^ y.p := by
    unfold Vv; omega
  intro cl hcl
  rcases List.mem_append.mp hcl with h | h
  · obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp h
    have hβ := List.mem_range.mp hβ
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_left]
    rw [asg_CB _ _ _ _ _ _ _ (Nat.zero_le _) hβ]
    simp [Vv]
  · obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
    have hi := List.mem_range.mp hi
    have hx := xval_eq y X Z T hf gf σ hi
    have htop : (Vv y X Z T hf gf σ i) + (xval y X Z T hf gf σ i).toNat < 2 ^ y.p := by
      rw [← hVs]; exact lt_of_le_of_lt (hVmono _ (by omega)) hVM
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
            exists_eq_left]
          rw [asg_CC _ _ _ _ _ _ _ (Nat.zero_le _), carry_zero, ← hx]
          cases xval y X Z T hf gf σ i <;> simp
        · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
            exists_eq_left]
          rw [asg_CC _ _ _ _ _ _ _ (Nat.zero_le _), carry_zero, ← hx]
          cases xval y X Z T hf gf σ i <;> simp
      · obtain ⟨β, hβ, h⟩ := List.mem_flatMap.mp h
        have hβ := List.mem_range.mp hβ
        have e1 := asg_CB y X Z T hf gf σ (i := i + 1) (by omega) hβ
        have e2 := asg_CB y X Z T hf gf σ (i := i) (by omega) hβ
        have e3 := asg_CC y X Z T hf gf σ (i := i) (β := β) (by omega)
        have e4 := asg_CC y X Z T hf gf σ (i := i) (β := β + 1) (by omega)
        rw [hVs, testBit_add_bit] at e1
        rw [carry_succ] at e4
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
            exists_eq_left, e1, e2, e3, e4]
          cases (Vv y X Z T hf gf σ i).testBit β <;>
            cases carry (Vv y X Z T hf gf σ i) (xval y X Z T hf gf σ i) β <;> simp
    · rw [List.mem_singleton] at h; subst h
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_left]
      rw [asg_CC _ _ _ _ _ _ _ le_rfl, carry_top _ _ _ htop]
end
theorem comp_gen (X : List ℕ) (hX : X.Nodup) (ℓ k : ℕ) (S1 : List (List ℕ))
    (coins : List Bool) (Z : Finset ℕ) (hZk : Z.card ≤ k) (hZ : ∀ A ∈ S1, ∃ x ∈ A, x ∈ Z)
    (hsep : Sep coins k (Z.filter fun x => x ∉ X)) :
    satL (phi ⟨X.length, ℓ, k⟩ coins X S1) := by
  set y : Lay := ⟨X.length, ℓ, k⟩ with hy
  set T := Z.filter fun x => x ∉ X with hT
  obtain ⟨σ, hσ, hinj⟩ := hsep
  let hf : ℕ → ℕ := hsh coins k
  let gf : ℕ → ℕ → ℕ := fun r v => gsh coins k r v
  have hsum : ∑ i ∈ Finset.range y.M0, (xval y X Z T hf gf σ i).toNat ≤ y.k := by
    unfold xval
    rw [xs_sum y (fun v => (a0 y X Z T hf gf σ v).toNat)]
    have hXpart : ∑ i ∈ Finset.range y.nX, (a0 y X Z T hf gf σ i).toNat ≤
        (Z.filter fun x => x ∈ X).card := by
      have e : ∀ i ∈ Finset.range y.nX, (a0 y X Z T hf gf σ i).toNat =
          if X.getD i 0 ∈ Z then 1 else 0 := by
        intro i hi
        rw [a0_X _ _ _ _ _ _ _ (Finset.mem_range.mp hi)]
        by_cases h : X.getD i 0 ∈ Z
        · rw [decide_eq_true h, if_pos h]; rfl
        · rw [decide_eq_false h, if_neg h]; rfl
      rw [Finset.sum_congr rfl e, ← Finset.card_filter]
      refine Finset.card_le_card_of_injOn (fun i => X.getD i 0) ?_ ?_
      · intro i hi
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi
        simp only [Finset.coe_filter, Set.mem_ofPred_eq]
        have hl : i < X.length := hi.1
        refine ⟨hi.2, ?_⟩
        rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem _
      · intro i hi j hj hij
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
        have hi' : i < X.length := hi.1
        have hj' : j < X.length := hj.1
        simp only at hij
        rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at hij
        exact (hX.getElem_inj_iff).mp hij
    have hApart : ∑ c ∈ Finset.range y.B, ∑ j ∈ Finset.range y.Q,
        (a0 y X Z T hf gf σ (y.vA c j)).toNat ≤ T.card := by
      have e : ∑ c ∈ Finset.range y.B, ∑ j ∈ Finset.range y.Q,
          (a0 y X Z T hf gf σ (y.vA c j)).toNat =
          ((Finset.range y.B ×ˢ Finset.range y.Q).filter
            fun cj => Av T hf gf σ cj.1 cj.2 = true).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun j hj => ?_
        rw [a0_A _ _ _ _ _ _ _ (Finset.mem_range.mp hc) (Finset.mem_range.mp hj)]
        cases Av T hf gf σ c j <;> simp
      rw [e]
      refine (Finset.card_le_card ?_).trans
        (Finset.card_image_le (s := T) (f := fun u => (hf u, gf (σ (hf u)) u)))
      intro cj hcj
      simp only [Finset.mem_filter, Av, decide_eq_true_eq] at hcj
      obtain ⟨-, u, huT, hu1, hu2⟩ := hcj
      refine Finset.mem_image.mpr ⟨u, huT, ?_⟩
      simp only [hu1, hu2]
    have hsplit := Finset.card_filter_add_card_filter_not (s := Z) (fun x => x ∈ X)
    have hk : y.k = k := rfl
    have hTc : T.card = (Z.filter fun x => ¬ x ∈ X).card := rfl
    omega
  refine ⟨asg y X Z T hf gf σ, fun cl hcl => ?_⟩
  rcases List.mem_append.mp hcl with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact chain_ok y X Z T hf gf σ hσ cl h
      · exact cnt_ok y X Z T hf gf σ hsum cl h
    · exact check_ok y X Z T hf gf σ cl h
  · obtain ⟨A, hA, h⟩ := List.mem_flatMap.mp h
    obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp h
    obtain ⟨x, hxA, hxZ⟩ := hZ A hA
    by_cases hxX : x ∈ X
    · have hidx := List.idxOf_lt_length_of_mem hxX
      refine ⟨(X.idxOf x, true), List.mem_append_left _
        (List.mem_map.mpr ⟨x, by simp [hxA, hxX], rfl⟩), ?_⟩
      show asg y X Z T hf gf σ (X.idxOf x) = true
      rw [asg_low _ _ _ _ _ _ _ (lt_of_lt_of_le hidx (nX_le_base6 y)),
        a0_X _ _ _ _ _ _ _ hidx, List.getD_eq_getElem _ _ hidx, List.getElem_idxOf hidx]
      simpa using hxZ
    · have hxT : x ∈ T := by rw [hT, Finset.mem_filter]; exact ⟨hxZ, hxX⟩
      obtain ⟨l, hl, hlo⟩ := prod_hits _ ch hch (opts y coins x)
        (List.mem_map.mpr ⟨x, by simp [hxA, hxX], rfl⟩)
      refine ⟨l, List.mem_append_right _ hl, ?_⟩
      obtain ⟨r, hr, hl⟩ := List.mem_flatMap.mp hlo
      have hr := List.mem_range.mp hr
      have hc : hf x < y.B := hsh_lt coins k x
      have hj : gf r x < y.Q := gsh_lt coins k r x
      rcases List.mem_cons.mp hl with rfl | hl
      · show asg y X Z T hf gf σ (y.vP (hf x) r (gf r x) 0) = true
        rw [asg_low _ _ _ _ _ _ _ (le_base6_P y hc hr hj (by omega)),
          a0_P _ _ _ _ _ _ _ hc hr hj (by omega)]
        unfold Pv
        by_cases hrs : r = σ (hf x)
        · rw [if_pos rfl]
          have : Av T hf gf σ (hf x) (gf r x) = true := by
            simp only [Av, decide_eq_true_eq]
            exact ⟨x, hxT, rfl, by rw [hrs]⟩
          rw [this, Bool.or_true]
        · simp [Wv, hrs]
      · obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hl
        have hβ := List.mem_range.mp hβ
        have hb' : 2 * β + 1 + (x.testBit β).toNat < 2 * y.ℓ + 1 := by
          have := Bool.toNat_le (x.testBit β); omega
        show asg y X Z T hf gf σ (y.vP (hf x) r (gf r x) (2 * β + 1 + (x.testBit β).toNat)) = true
        rw [asg_low _ _ _ _ _ _ _ (le_base6_P y hc hr hj hb'), a0_P _ _ _ _ _ _ _ hc hr hj hb']
        unfold Pv
        by_cases hrs : r = σ (hf x)
        · have hW : Wv σ (hf x) r = true := by simp [Wv, hrs]
          rw [hW]
          cases hb : x.testBit β
          · simp only [Bool.toNat_false, add_zero]
            rw [if_neg (by omega), if_pos (by omega), show (2 * β + 1 - 1) / 2 = β by omega]
            have : Zv T hf gf σ (hf x) (gf r x) β = false := by
              simp only [Zv, decide_eq_false_iff_not, not_exists, not_and]
              intro u huT hu1 hu2 hub
              have hux : u = x := hinj huT hxT (by
                simp only [Prod.mk.injEq]
                have h3 : hsh coins k u = hsh coins k x := hu1
                rw [hrs] at hu2
                exact ⟨h3, by rw [h3]; exact hu2⟩)
              rw [hux, hb] at hub
              exact absurd hub (by simp)
            rw [this]; rfl
          · simp only [Bool.toNat_true]
            rw [if_neg (by omega), if_neg (by omega), show (2 * β + 1 + 1 - 2) / 2 = β by omega]
            have : Zv T hf gf σ (hf x) (gf r x) β = true := by
              simp only [Zv, decide_eq_true_eq]
              exact ⟨x, hxT, rfl, by rw [hrs], hb⟩
            rw [this]; rfl
        · simp [Wv, hrs]
end EC
end HSK

end

section
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
namespace HSK.PTA
def sublStep (acc : List (List ℕ)) (a : ℕ) : List (List ℕ) := acc.flatMap fun x => [x, a :: x]
theorem sublists_eq_foldl (l : List ℕ) : l.sublists = l.reverse.foldl sublStep [[]] := by
  rw [List.foldl_reverse]
  rfl
theorem sublStep_poly : ComputableTidilyInPolyTime (fun p : List (List ℕ) × ℕ => sublStep p.1 p.2)
    (encPair eS encNat) eS := by
  unfold sublStep
  fun_prop
theorem sum_map_two {α : Type} (l : List α) : (l.map fun _ => 2).sum = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp; ring_nf
theorem sublT_poly (d : ℕ) : ComputableTidilyInPolyTime (fun A : List ℕ => (A.take d).sublists)
    eL eS := by
  have hlist : ComputableTidilyInPolyTime (fun A : List ℕ => (A.take d).reverse) eL eL := by
    have : ComputableTidilyInPolyTime (fun A : List ℕ => A.take d) eL eL :=
      listTakeWithInput id' (const d)
    exact (listReverse encNat).comp' this
  have h := foldl_spec (encIn := eL) (encB := eS) (encA := encNat) (encL := eL)
    (list := fun A : List ℕ => (A.take d).reverse) (init := fun _ => [[]]) (step := sublStep)
    hlist (const _) sublStep_poly
    (fun A consumed state => state.length = 2 ^ consumed.length ∧
      ∀ s ∈ state, s.length ≤ consumed.length ∧ ∀ y ∈ s, y ∈ consumed)
    (fun A => by simp)
    (fun A consumed state value _ ⟨h1, h2⟩ => by
      refine ⟨?_, ?_⟩
      · simp [sublStep, List.length_flatMap, h1, pow_succ]
      · intro s hs
        simp only [sublStep, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hs
        obtain ⟨x, hx, rfl | rfl⟩ := hs
        · obtain ⟨h3, h4⟩ := h2 _ hx
          exact ⟨by simp; omega, fun y hy => by simp [h4 y hy]⟩
        · obtain ⟨h3, h4⟩ := h2 _ hx
          refine ⟨by simp; omega, fun y hy => ?_⟩
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · simp
          · simp [h4 y hy])
    (size := fun A => 2 ^ d * (2 * (d * (2 * (eL A).length + 1)) + 1))
    (PolyBounded.of_forall_le (2 ^ d * (4 * d + 3)) 1 (fun A => by
      simp only [pow_one]
      nlinarith [Nat.one_le_two_pow (n := d)]))
    (fun A consumed state hpre ⟨h1, h2⟩ => by
      have hlen : consumed.length ≤ d := by
        have := hpre.length_le
        simp at this
        omega
      have hmem : ∀ y ∈ consumed, y ∈ A := fun y hy => by
        have := hpre.subset hy
        simp only [List.mem_reverse] at this
        exact List.mem_of_mem_take this
      have hs : ∀ s ∈ state, (eL s).length ≤ d * (2 * (eL A).length + 1) := by
        intro s hs
        obtain ⟨h3, h4⟩ := h2 s hs
        have := length_encList_le encNat s (b := (eL A).length) (fun y hy => by
          have := lenL_mem encNat (hmem y (h4 y hy)); dsimp only [eL] at *; omega)
        calc (eL s).length ≤ s.length * (2 * (eL A).length + 1) := this
          _ ≤ d * (2 * (eL A).length + 1) := Nat.mul_le_mul_right _ (by omega)
      have := length_encList_le eL state hs
      rw [h1] at this
      calc (eS state).length ≤ 2 ^ consumed.length * (2 * (d * (2 * (eL A).length + 1)) + 1) :=
            this
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hlen))
  have heq : (fun A : List ℕ => (A.take d).sublists) =
      fun A => (A.take d).reverse.foldl sublStep [[]] := funext fun A => sublists_eq_foldl _
  rw [heq]
  exact h.1
@[fun_prop]
theorem sublT_poly' (d : ℕ) {γ : Type} {encIn : γ ↪ List Bool} {a : γ → List ℕ}
    (ha : ComputableTidilyInPolyTime a encIn eL) :
    ComputableTidilyInPolyTime (fun x => ((a x).take d).sublists) encIn eS :=
  (sublT_poly d).comp' ha
def cands' (d : ℕ) (S : List (List ℕ)) : List (List ℕ) :=
  S.flatMap fun A =>
    if A.length ≤ d then ((A.take d).sublists).filter (fun C => decide (C.length < d)) else []
theorem cands_eq (d : ℕ) (S : List (List ℕ)) : cands d S = cands' d S := by
  unfold cands cands'
  congr 1
  funext A
  split_ifs with h
  · rw [List.take_of_length_le h]
  · rfl
theorem cands'_poly (d : ℕ) : ComputableTidilyInPolyTime (fun x : ℕ × List (List ℕ) => cands' d x.2)
    (encPair encNat eS) eS := by
  unfold cands'
  have hc : ComputableTidilyInPolyTime (fun p : (ℕ × List (List ℕ)) × List ℕ =>
      decide (p.2.length ≤ d)) (encPair (encPair encNat eS) eL) encBool :=
    unary_le' ((length_list encNat).comp' (snd _ _)) (const d)
  have hf : ComputableTidilyInPolyTime (fun p : (ℕ × List (List ℕ)) × List ℕ =>
      if p.2.length ≤ d then ((p.2.take d).sublists).filter (fun C => decide (C.length < d))
      else []) (encPair (encPair encNat eS) eL) eS := by
    refine ite_decide hc ?_ (const _)
    refine filterWithInput (sublT_poly' d (snd _ _)) ?_
    exact unary_lt' ((length_list encNat).comp' (snd _ _)) (const d)
  exact flatMapWithInput (snd _ _) hf
def kstep' (d k : ℕ) (S : List (List ℕ)) : List (List ℕ) :=
  ((cands' d S).find? (fun C => decide (k + 1 ≤ packCount C S))).elim S
    (fun C => S.filter (fun B => !(sub C B)) ++ [C])
theorem kstep_eq (d k : ℕ) (S : List (List ℕ)) : kstep d k S = kstep' d k S := by
  unfold kstep kstep'
  rw [cands_eq]
  cases (cands' d S).find? (fun C => decide (k + 1 ≤ packCount C S)) <;> rfl
theorem kstep'_poly (d : ℕ) : ComputableTidilyInPolyTime (fun x : ℕ × List (List ℕ) =>
    kstep' d x.1 x.2) (encPair encNat eS) eS := by
  unfold kstep'
  have htest : ComputableTidilyInPolyTime (fun p : (ℕ × List (List ℕ)) × List ℕ =>
      decide (p.1.1 + 1 ≤ packCount p.2 p.1.2)) (encPair (encPair encNat eS) eL) encBool :=
    binary_le' (computableTidilyInPolyTime_succ.comp' ((fst _ _).comp' (fst _ _)))
      (packCount_poly' (snd _ _) ((snd _ _).comp' (fst _ _)))
  have hfind := findWithInput (test := fun x C => decide (x.1 + 1 ≤ packCount C x.2))
    (cands'_poly d) htest
  have hbody : ComputableTidilyInPolyTime (fun p : (ℕ × List (List ℕ)) × List ℕ =>
      p.1.2.filter (fun B => !(sub p.2 B)) ++ [p.2]) (encPair (encPair encNat eS) eL) eS := by
    fun_prop
  exact optionElimWithInput hfind (snd _ _) hbody
theorem kstep'_len (d k : ℕ) (S : List (List ℕ)) : (eS (kstep' d k S)).length ≤ (eS S).length := by
  unfold kstep'
  cases hf : (cands' d S).find? (fun C => decide (k + 1 ≤ packCount C S)) with
  | none => exact le_rfl
  | some C =>
    have hC := List.mem_of_find?_eq_some hf
    simp only [cands', List.mem_flatMap] at hC
    obtain ⟨A, hA, hCA⟩ := hC
    split_ifs at hCA with hAd
    · simp only [List.mem_filter, List.mem_sublists] at hCA
      have hsub : C.Sublist A := hCA.1.trans (List.take_sublist _ _)
      have hsubCA : sub C A = true := by
        unfold sub
        rw [List.all_eq_true]
        intro x hx
        simpa using hsub.subset hx
      have h1 := lenL_filter_add eL (fun B => !(sub C B)) hA (by simp [hsubCA])
      have h2 := length_encList_sublist encNat hsub
      simp only [Option.elim]
      rw [lenL_append, lenL_cons]
      simp only [encList_nil, List.length_nil]
      dsimp only [eL, eS] at *
      omega
    · simp at hCA
theorem pot_eq (S : List (List ℕ)) : pot S = (S.flatMap fun A => 0 :: A).length := by
  induction S with
  | nil => rfl
  | cons A S ih => simp [pot, List.flatMap_cons] at *; omega
theorem kernel_poly (d : ℕ) : ComputableTidilyInPolyTime (fun x : ℕ × List (List ℕ) =>
    kernel d x.1 x.2) (encPair encNat eS) eS := by
  have hcount : ComputableTidilyInPolyTime (fun x : ℕ × List (List ℕ) => pot x.2)
      (encPair encNat eS) encUnary := by
    have h : ComputableTidilyInPolyTime (fun x : ℕ × List (List ℕ) =>
        (x.2.flatMap fun A => 0 :: A)) (encPair encNat eS) eL := by
      refine flatMapWithInput (snd _ _) ?_
      fun_prop
    have h2 := (length_list encNat).comp' h
    simp only [← pot_eq] at h2
    exact h2
  have hstep : ComputableTidilyInPolyTime (fun p : (ℕ × List (List ℕ)) × List (List ℕ) =>
      kstep' d p.1.1 p.2) (encPair (encPair encNat eS) eS) eS :=
    (kstep'_poly d).comp' (((fst _ _).comp' (fst _ _)).prod (snd _ _))
  have h := iterateWithInput_of_bounded_growth (encIn := encPair encNat eS) (encState := eS)
    (count := fun x : ℕ × List (List ℕ) => pot x.2) (init := fun x => x.2)
    (step := fun x S => kstep' d x.1 S) hcount (snd _ _) hstep
    (growth := fun _ => 0) ⟨PolyBounded.of_forall_le 0 0 (fun _ => by simp),
      fun x S => by simpa using kstep'_len d x.1 S⟩
  have heq : (fun x : ℕ × List (List ℕ) => kernel d x.1 x.2) =
      fun x => (fun S => kstep' d x.1 S)^[pot x.2] x.2 := by
    funext x
    unfold kernel
    congr 1
    funext S
    exact kstep_eq d x.1 S
  rw [heq]
  exact h
end HSK.PTA

end

section
open HSElemKernel Turing.MultiTapeTM
namespace HSK.PTB
open ComputableTidilyInPolyTime
variable {γ : Type} {enc : γ ↪ List Bool}
abbrev encLit : (ℕ × Bool) ↪ List Bool := encPair encNat encBool
abbrev encCl : List (ℕ × Bool) ↪ List Bool := encList encLit
abbrev encCNF : List (List (ℕ × Bool)) ↪ List Bool := encList encCl
theorem litU {v : γ → ℕ} {b : γ → Bool} (hv : PT v enc encUnary) (hb : PT b enc encBool) :
    PT (fun x => (v x, b x)) enc encLit := (toBin hv).prod hb
theorem nilC : PT (fun _ : γ => ([] : List (ℕ × Bool))) enc encCl := const []
theorem nilF : PT (fun _ : γ => ([] : List (List (ℕ × Bool)))) enc encCNF := const []
theorem consC {l : γ → ℕ × Bool} {t : γ → List (ℕ × Bool)} (hl : PT l enc encLit)
    (ht : PT t enc encCl) : PT (fun x => l x :: t x) enc encCl := cons' hl ht
theorem consF {l : γ → List (ℕ × Bool)} {t : γ → List (List (ℕ × Bool))} (hl : PT l enc encCl)
    (ht : PT t enc encCNF) : PT (fun x => l x :: t x) enc encCNF := cons' hl ht
theorem appF {l t : γ → List (List (ℕ × Bool))} (hl : PT l enc encCNF)
    (ht : PT t enc encCNF) : PT (fun x => l x ++ t x) enc encCNF := listAppend' hl ht
theorem hfst : PT (fun p : γ × ℕ => p.1) (encPair enc encUnary) enc := fst _ _
theorem hsnd : PT (fun p : γ × ℕ => p.2) (encPair enc encUnary) encUnary := snd _ _
theorem cT : PT (fun _ : γ => true) enc encBool := const true
theorem cF : PT (fun _ : γ => false) enc encBool := const false
namespace LayPT
variable {Y : γ → Lay} (h : LayPT Y enc)
include h
theorem chainCls : PT (fun x => (Y x).chainCls) enc encCNF := by
  unfold Lay.chainCls
  refine flatMapWithInput (range.comp h.B) ?_
  have h1 := h.comp (hfst (enc := enc))
  refine consF (consC (litU (h1.vY hsnd (constU 0)) cF)
    (consC (litU (h1.vW hsnd (constU 0)) cT) nilC)) (appF ?_ ?_)
  · refine mapWithInput (range.comp (subU h1.t (constU 1))) ?_
    have h2 := h1.comp (hfst (enc := encPair enc encUnary))
    have hc : PT (fun p : (γ × ℕ) × ℕ => p.1.2) (encPair (encPair enc encUnary) encUnary)
      encUnary := hsnd.comp hfst
    have hr : PT (fun p : (γ × ℕ) × ℕ => p.2) (encPair (encPair enc encUnary) encUnary)
      encUnary := hsnd
    exact consC (litU (h2.vY hc (addU hr (constU 1))) cF)
      (consC (litU (h2.vY hc hr) cT) (consC (litU (h2.vW hc (addU hr (constU 1))) cT) nilC))
  · exact consF (consC (litU (h1.vY hsnd (subU h1.t (constU 1))) cT) nilC) nilF
theorem xs : PT (fun x => (Y x).xs) enc (encList encUnary) := by
  unfold Lay.xs
  refine listAppend' (range.comp h.nX) (flatMapWithInput (range.comp h.B) ?_)
  have h1 := h.comp (hfst (enc := enc))
  refine mapWithInput (range.comp h1.Q) ?_
  have h2 := h1.comp (hfst (enc := encPair enc encUnary))
  exact h2.vA (hsnd.comp hfst) hsnd
theorem cntCls : PT (fun x => (Y x).cntCls) enc encCNF := by
  unfold Lay.cntCls
  dsimp only
  refine appF ?_ ?_
  · refine mapWithInput (range.comp h.p) ?_
    have h1 := h.comp (hfst (enc := enc))
    exact consC (litU (h1.vCB (constU 0) hsnd)
      (binary_testBit (subB (subB (twoPowB h1.p) (constB 1)) (toBin h1.k)) hsnd)) nilC
  · refine flatMapWithInput (range.comp h.M0) ?_
    have h1 := h.comp (hfst (enc := enc))
    have hx : PT (fun p : γ × ℕ => (Y p.1).xs.getD p.2 0) (encPair enc encUnary) encUnary :=
      (listGetD (encA := encUnary) (encL := encList encUnary) 0).comp (h1.xs.prod hsnd)
    refine appF (appF ?_ ?_) ?_
    · exact consF (consC (litU (h1.vCC hsnd (constU 0)) cF) (consC (litU hx cT) nilC))
        (consF (consC (litU (h1.vCC hsnd (constU 0)) cT) (consC (litU hx cF) nilC)) nilF)
    · refine flatMapWithInput (range.comp h1.p) ?_
      have h2 := h1.comp (hfst (enc := encPair enc encUnary))
      have hi : PT (fun p : (γ × ℕ) × ℕ => p.1.2) (encPair (encPair enc encUnary) encUnary)
        encUnary := hsnd.comp hfst
      have hb : PT (fun p : (γ × ℕ) × ℕ => p.2) (encPair (encPair enc encUnary) encUnary)
        encUnary := hsnd
      have ha := h2.vCB hi hb
      have hc := h2.vCC hi hb
      have ho := h2.vCB (addU hi (constU 1)) hb
      have hc' := h2.vCC hi (addU hb (constU 1))
      exact consF (consC (litU ho cF) (consC (litU ha cT) (consC (litU hc cT) nilC)))
        (consF (consC (litU ho cF) (consC (litU ha cF) (consC (litU hc cF) nilC)))
        (consF (consC (litU ho cT) (consC (litU ha cF) (consC (litU hc cT) nilC)))
        (consF (consC (litU ho cT) (consC (litU ha cT) (consC (litU hc cF) nilC)))
        (consF (consC (litU hc' cF) (consC (litU ha cT) nilC))
        (consF (consC (litU hc' cF) (consC (litU hc cT) nilC))
        (consF (consC (litU hc' cT) (consC (litU ha cF) (consC (litU hc cF) nilC))) nilF))))))
    · exact consF (consC (litU (h1.vCC hsnd h1.p) cF) nilC) nilF
theorem checkCls : PT (fun x => (Y x).checkCls) enc encCNF := by
  unfold Lay.checkCls
  refine flatMapWithInput (range.comp h.B) ?_
  have h1 := h.comp (hfst (enc := enc))
  refine flatMapWithInput (range.comp h1.t) ?_
  have h2 := h1.comp (hfst (enc := encPair enc encUnary))
  refine flatMapWithInput (range.comp h2.Q) ?_
  have h3 := h2.comp (hfst (enc := encPair (encPair enc encUnary) encUnary))
  have hc3 : PT (fun p : ((γ × ℕ) × ℕ) × ℕ => p.1.1.2)
      (encPair (encPair (encPair enc encUnary) encUnary) encUnary) encUnary :=
    (hsnd.comp hfst).comp hfst
  have hr3 : PT (fun p : ((γ × ℕ) × ℕ) × ℕ => p.1.2)
      (encPair (encPair (encPair enc encUnary) encUnary) encUnary) encUnary := hsnd.comp hfst
  have hj3 : PT (fun p : ((γ × ℕ) × ℕ) × ℕ => p.2)
      (encPair (encPair (encPair enc encUnary) encUnary) encUnary) encUnary := hsnd
  refine consF (consC (litU (h3.vP hc3 hr3 hj3 (constU 0)) cF)
    (consC (litU (h3.vW hc3 hr3) cF) (consC (litU (h3.vA hc3 hj3) cT) nilC))) ?_
  refine flatMapWithInput (range.comp h3.ell) ?_
  have h4 := h3.comp (hfst (enc := encPair (encPair (encPair enc encUnary) encUnary) encUnary))
  have hc4 := hc3.comp (hfst (enc := encPair (encPair (encPair enc encUnary) encUnary) encUnary))
  have hr4 := hr3.comp (hfst (enc := encPair (encPair (encPair enc encUnary) encUnary) encUnary))
  have hj4 := hj3.comp (hfst (enc := encPair (encPair (encPair enc encUnary) encUnary) encUnary))
  have hb4 : PT (fun p : (((γ × ℕ) × ℕ) × ℕ) × ℕ => p.2)
      (encPair (encPair (encPair (encPair enc encUnary) encUnary) encUnary) encUnary)
      encUnary := hsnd
  exact consF (consC (litU (h4.vP hc4 hr4 hj4 (addU (mulU (constU 2) hb4) (constU 1))) cF)
      (consC (litU (h4.vW hc4 hr4) cF) (consC (litU (h4.vZ hc4 hj4 hb4) cF) nilC)))
    (consF (consC (litU (h4.vP hc4 hr4 hj4 (addU (mulU (constU 2) hb4) (constU 2))) cF)
      (consC (litU (h4.vW hc4 hr4) cF) (consC (litU (h4.vZ hc4 hj4 hb4) cT) nilC))) nilF)
end LayPT
end HSK.PTB

end


