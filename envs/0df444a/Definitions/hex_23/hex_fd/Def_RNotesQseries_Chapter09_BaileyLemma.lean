-- Prove2me | Definitions.hex_23.hex_fd.Def_RNotesQseries_Chapter09_BaileyLemma
-- name    : RNotesQseries_Chapter09_BaileyLemma
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:38:52.956932+00:00
-- url     : https://prove2.me/theorems/23fd73c7-29b1-5c15-93e8-cee3bb015986
-- title:
--   q-series library module Chapter09_BaileyLemma (rnote support copy)
-- statement:
--   Support module `Chapter09_BaileyLemma` of the Lean formalization of Chan, *An Invitation to $q$-Series*, copied verbatim except that the namespace `QseriesFormalization` is renamed to `RNotesQseries`. It supplies lemmas used by the formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I. It declares 13 names.
-- source:
--   H.-C. Chan, An Invitation to q-Series, World Scientific 2011; Lean module QseriesFormalization.Chapter09_BaileyLemma of the qseries formalization, branch upgrade/lean-4.33 at 25b7e545d93bae73a6567e8998b231f301f0546a.

import Definitions.hex_5b.hex_86.Def_RNotesQseries_Chapter09
import Definitions.hex_78.hex_3c.Def_RNotesQseries_Chapter03

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 9 — Bailey lemma operator form

This file isolates the operator statement of Bailey's lemma from the larger
Chapter 9 development.  The underlying finite Bailey-transform identity is
already proved in `Chapter09` modulo the q-Pfaff--Saalschutz kernel evaluation;
here we package it as Chan's matrix equation `LM = MD` and its two immediate
consequences.
-/

namespace RNotesQseries
namespace PartII
namespace Ch09

section Field

variable {R : Type*} [Field R]

/-- Chan's matrix `L(x)`, Eq. (9.6):
`L_{n,k} = x^k q^{k^2} / (q;q)_{n-k}` for `k ≤ n`. -/
noncomputable def L (x q : R) (β : Nat → R) (n : Nat) : R :=
  ∑ k ∈ Finset.range (n + 1),
    x ^ k * q ^ (k * k) / qPochhammer q (n - k) * β k

/-- Chan's Bailey matrix `M(x)`, Eq. (9.7):
`M_{n,k} = 1 / ((q;q)_{n-k} (xq;q)_{n+k})` for `k ≤ n`. -/
noncomputable def M (x q : R) (α : Nat → R) (n : Nat) : R :=
  BaileyBeta x q α n

/-- Chan's diagonal matrix `D(x)`, Eq. (9.8):
`D_{n,n} = x^n q^{n^2}`. -/
noncomputable def D (x q : R) (α : Nat → R) (n : Nat) : R :=
  x ^ n * q ^ (n * n) * α n





/-- Bailey pairs, stated in the operator language `b = M a`. -/
def IsBaileyPairByM (a q : R) (α β : Nat → R) : Prop :=
  ∀ n : Nat, β n = M a q α n





/-- The second iterate of Chan's `L(x)`. -/
noncomputable def L2 (x q : R) (β : Nat → R) (n : Nat) : R :=
  L x q (L x q β) n

/-- The second iterate of Chan's `D(x)`. -/
noncomputable def D2 (x q : R) (α : Nat → R) (n : Nat) : R :=
  D x q (D x q α) n









/-- Lemma 9.1, Eq. (9.10), in the shifted variables `j = m + k` and
`N = n - m`.  This is the coefficient identity behind `LM = MD`; the
nonzero hypotheses are needed because the PDF uses reciprocal Pochhammer
factors while Lean's field division is total. -/
theorem lemma91_matrix_entry_shifted (x q : R) (m N : Nat)
    (hxq : ∀ k, k < N + 2 * m → (1 : R) - x * q ^ (k + 1) ≠ 0)
    (hQ : ∀ k, k ≤ N → qPochhammer q k ≠ 0) :
    (∑ k ∈ Finset.range (N + 1),
      x ^ (m + k) * q ^ ((m + k) * (m + k)) /
        (qPochhammer q (N - k) * qPochhammer q k * qPoch (x * q) q (k + 2 * m))) =
      x ^ m * q ^ (m * m) /
        (qPochhammer q N * qPoch (x * q) q (N + 2 * m)) := by
  have hbase := lemma91BaseM_eq x q (2 * m) N hxq
  unfold lemma91BaseM lemma91TargetM at hbase
  have hN : qPochhammer q N ≠ 0 := hQ N le_rfl
  calc
    (∑ k ∈ Finset.range (N + 1),
      x ^ (m + k) * q ^ ((m + k) * (m + k)) /
        (qPochhammer q (N - k) * qPochhammer q k * qPoch (x * q) q (k + 2 * m)))
        = x ^ m * q ^ (m * m) / qPochhammer q N *
            (∑ k ∈ Finset.range (N + 1),
              x ^ k * q ^ (k * (k + 2 * m)) * gaussianBinom q N k /
                qPoch (x * q) q (k + 2 * m)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          have hkN : k ≤ N := by
            simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
          have hNk : N - k ≤ N := Nat.sub_le N k
          have hQk : qPochhammer q k ≠ 0 := hQ k hkN
          have hQNk : qPochhammer q (N - k) ≠ 0 := hQ (N - k) hNk
          have hgb :=
            RNotesQseries.PartI.Ch03.gaussianBinom_mul_qPochhammer_eq
              (R := R) q N k hkN
          have hxpow : x ^ (m + k) = x ^ m * x ^ k := by
            rw [pow_add]
          have hexp : (m + k) * (m + k) = m * m + k * (k + 2 * m) := by
            ring
          rw [hxpow, hexp, pow_add]
          by_cases hP : qPoch (x * q) q (k + 2 * m) = 0
          · simp [hP]
          · field_simp [hN, hQk, hQNk, hP]
            have hgb' :
                qPochhammer q N =
                  qPochhammer q (N - k) * qPochhammer q k * gaussianBinom q N k := by
              rw [← hgb]
              ring
            rw [hgb']
            ring
    _ = x ^ m * q ^ (m * m) / qPochhammer q N *
          (1 / qPoch (x * q) q (N + 2 * m)) := by
          rw [hbase]
    _ = x ^ m * q ^ (m * m) /
          (qPochhammer q N * qPoch (x * q) q (N + 2 * m)) := by
          ring

open Finset in
/-- Expansion and triangular Fubini step for the operator product `L (M α)`. -/
private theorem L_comp_M_double_sum (x q : R) (α : Nat → R) (n : Nat) :
    L x q (M x q α) n =
      ∑ j ∈ range (n + 1),
        α j * ∑ k ∈ (range (n + 1)).filter (fun k => j ≤ k),
          x ^ k * q ^ (k * k) /
            (qPochhammer q (n - k) * qPochhammer q (k - j) *
              qPoch (x * q) q (k + j)) := by
  unfold L M
  rw [show (∑ k ∈ range (n + 1),
              x ^ k * q ^ (k * k) / qPochhammer q (n - k) * BaileyBeta x q α k) =
            ∑ k ∈ range (n + 1),
              x ^ k * q ^ (k * k) / qPochhammer q (n - k) *
                ∑ j ∈ range (k + 1), BaileyTerm x q α k j from by
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        rw [BaileyBeta_eq_sum]]
  set F : Nat → Nat → R := fun k j =>
    x ^ k * q ^ (k * k) / qPochhammer q (n - k) *
      (α j / (qPochhammer q (k - j) * qPoch (x * q) q (k + j))) with hF
  have step1 :
      ∀ k ∈ range (n + 1),
        x ^ k * q ^ (k * k) / qPochhammer q (n - k) *
            ∑ j ∈ range (k + 1), BaileyTerm x q α k j =
          ∑ j ∈ range (k + 1), F k j := by
    intro k _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [BaileyTerm, hF]
  rw [Finset.sum_congr rfl step1]
  have step2 :
      ∀ k ∈ range (n + 1),
        ∑ j ∈ range (k + 1), F k j =
          ∑ j ∈ (range (n + 1)).filter (fun j => j ≤ k), F k j := by
    intro k hk
    have hkn : k ≤ n := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp [Finset.mem_range, Finset.mem_filter]
    omega
  rw [Finset.sum_congr rfl step2]
  rw [show (∑ k ∈ range (n + 1),
              ∑ j ∈ (range (n + 1)).filter (fun j => j ≤ k), F k j) =
          ∑ j ∈ range (n + 1),
              ∑ k ∈ (range (n + 1)).filter (fun k => j ≤ k), F k j from by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [hF]
  ring

open Finset in
/-- The inner triangular sum after fixing the lower index `j`. -/
private theorem lemma91_operator_inner_sum (x q : R) (n j : Nat)
    (hj : j ∈ range (n + 1))
    (hxq : ∀ k, k < 2 * n → (1 : R) - x * q ^ (k + 1) ≠ 0)
    (hQ : ∀ k, k ≤ n → qPochhammer q k ≠ 0) :
    (∑ k ∈ (range (n + 1)).filter (fun k => j ≤ k),
      x ^ k * q ^ (k * k) /
        (qPochhammer q (n - k) * qPochhammer q (k - j) *
          qPoch (x * q) q (k + j))) =
      x ^ j * q ^ (j * j) /
        (qPochhammer q (n - j) * qPoch (x * q) q (n + j)) := by
  have hjn : j ≤ n := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
  let e : Nat ↪ Nat := ⟨fun t => j + t, by intro a b h; exact Nat.add_left_cancel h⟩
  have he : ∀ t, e t = j + t := fun _ => rfl
  have hfilter_eq :
      (range (n + 1)).filter (fun k => j ≤ k) =
        (range (n - j + 1)).map e := by
    ext k
    simp [he, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro h
      refine ⟨k - j, ?_, ?_⟩
      · omega
      · omega
    · intro h
      rcases h with ⟨t, ht, rfl⟩
      omega
  rw [hfilter_eq, Finset.sum_map]
  have hshift := lemma91_matrix_entry_shifted x q j (n - j)
    (fun k hk => hxq k (by omega))
    (fun k hk => hQ k (by omega))
  calc
    (∑ t ∈ range (n - j + 1),
      x ^ (j + t) * q ^ ((j + t) * (j + t)) /
        (qPochhammer q (n - (j + t)) * qPochhammer q (j + t - j) *
          qPoch (x * q) q (j + t + j)))
        = (∑ t ∈ range (n - j + 1),
            x ^ (j + t) * q ^ ((j + t) * (j + t)) /
              (qPochhammer q (n - j - t) * qPochhammer q t *
                qPoch (x * q) q (t + 2 * j))) := by
          refine Finset.sum_congr rfl fun t ht => ?_
          have htle : t ≤ n - j := by simpa [Finset.mem_range, Nat.lt_succ_iff] using ht
          have h1 : n - (j + t) = n - j - t := by omega
          have h2 : j + t - j = t := by omega
          have h3 : j + t + j = t + 2 * j := by omega
          rw [h1, h2, h3]
    _ = x ^ j * q ^ (j * j) /
        (qPochhammer q (n - j) * qPoch (x * q) q ((n - j) + 2 * j)) := hshift
    _ = x ^ j * q ^ (j * j) /
        (qPochhammer q (n - j) * qPoch (x * q) q (n + j)) := by
          have hidx : (n - j) + 2 * j = n + j := by omega
          rw [hidx]

set_option maxHeartbeats 1200000 in
/-- Component form of Lemma 9.1: `L(x) (M(x) α) = M(x) (D(x) α)`. -/
theorem lemma91_operator_at (x q : R) (α : Nat → R) (n : Nat)
    (hxq : ∀ k, k < 2 * n → (1 : R) - x * q ^ (k + 1) ≠ 0)
    (hQ : ∀ k, k ≤ n → qPochhammer q k ≠ 0) :
    L x q (M x q α) n = M x q (D x q α) n := by
  calc
    L x q (M x q α) n =
        ∑ j ∈ Finset.range (n + 1),
          α j * ∑ k ∈ (Finset.range (n + 1)).filter (fun k => j ≤ k),
            x ^ k * q ^ (k * k) /
              (qPochhammer q (n - k) * qPochhammer q (k - j) *
                qPoch (x * q) q (k + j)) :=
      L_comp_M_double_sum x q α n
    _ = ∑ j ∈ Finset.range (n + 1),
          α j * (x ^ j * q ^ (j * j) /
            (qPochhammer q (n - j) * qPoch (x * q) q (n + j))) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [lemma91_operator_inner_sum x q n j hj hxq hQ]
    _ = M x q (D x q α) n := by
      unfold M D
      rw [BaileyBeta_eq_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [BaileyTerm]
      ring

/-- Lemma 9.1 in operator form: `L(x) ∘ M(x) = M(x) ∘ D(x)`.

The hypotheses are only the nonzero denominator conditions needed by
`lemma91_matrix_entry_shifted`; no Bailey kernel identity is used. -/
theorem lemma91_operator (x q : R) (α : Nat → R)
    (hxq : ∀ k, (1 : R) - x * q ^ (k + 1) ≠ 0)
    (hQ : ∀ k, qPochhammer q k ≠ 0) :
    ∀ n : Nat, L x q (M x q α) n = M x q (D x q α) n := by
  intro n
  exact lemma91_operator_at x q α n (fun k _ => hxq k) (fun k _ => hQ k)

/-- Chan Theorem 9.1: if `β = M(x) α`, then `L(x) β = M(x) (D(x) α)`. -/
theorem theorem91 (x q : R) {α β : Nat → R}
    (hxq : ∀ k, (1 : R) - x * q ^ (k + 1) ≠ 0)
    (hQ : ∀ k, qPochhammer q k ≠ 0)
    (hpair : IsBaileyPairByM x q α β) :
    ∀ n : Nat, L x q β n = M x q (D x q α) n := by
  intro n
  calc
    L x q β n = L x q (M x q α) n := by
      unfold L
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hpair k]
    _ = M x q (D x q α) n := lemma91_operator x q α hxq hQ n

/-- Chan Theorem 9.2: the two-step operator identity `L(x)^2 β = M(x) D(x)^2 α`. -/
theorem theorem92 (x q : R) {α β : Nat → R}
    (hxq : ∀ k, (1 : R) - x * q ^ (k + 1) ≠ 0)
    (hQ : ∀ k, qPochhammer q k ≠ 0)
    (hpair : IsBaileyPairByM x q α β) :
    ∀ n : Nat, L2 x q β n = M x q (D2 x q α) n := by
  have hpair₁ : IsBaileyPairByM x q (D x q α) (L x q β) := by
    intro n
    exact theorem91 x q hxq hQ hpair n
  intro n
  exact
    theorem91 x q (α := D x q α) (β := L x q β) hxq hQ hpair₁ n







































end Field

end Ch09
end PartII
end RNotesQseries


