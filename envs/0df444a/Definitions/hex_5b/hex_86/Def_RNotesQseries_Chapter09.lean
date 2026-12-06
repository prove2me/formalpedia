-- Prove2me | Definitions.hex_5b.hex_86.Def_RNotesQseries_Chapter09
-- name    : RNotesQseries_Chapter09
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:38:17.083518+00:00
-- url     : https://prove2.me/theorems/5b86b79e-60f5-5ecd-9313-d64b56ac84bc
-- title:
--   q-series library module Chapter09 (rnote support copy)
-- statement:
--   Support module `Chapter09` of the Lean formalization of Chan, *An Invitation to $q$-Series*, copied verbatim except that the namespace `QseriesFormalization` is renamed to `RNotesQseries`. It supplies lemmas used by the formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I. It declares 37 names.
-- source:
--   H.-C. Chan, An Invitation to q-Series, World Scientific 2011; Lean module QseriesFormalization.Chapter09 of the qseries formalization, branch upgrade/lean-4.33 at 25b7e545d93bae73a6567e8998b231f301f0546a.

import Definitions.hex_1d.hex_7e.Def_RNotesQseries_Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 9 — Bailey pairs and Bailey's lemma

⚠️  **AUX CHAPTER — chapter-main result OPEN**.

Per `PLAYBOOK_AUDIT.md` (2026-05-22): this file contains substantive
Bailey-pair infrastructure — definitions (`BaileyTerm`, `BaileyBeta`,
`IsBaileyPairUpTo`), finite preservation of the Bailey transform under
nonzero-denominator hypotheses up through `N = 7`, the eight-coefficient
linear assembly needed for the q-Saalschütz reduction.

The chapter-main result — **Bailey's lemma in general** (Tier 1 #2 in
`TODO_THEOREMS.md`, the unconditional Bailey-transform identity that
underlies Rogers-Ramanujan and Macdonald-Bailey applications) — is
**not yet closed**.  See `BaileyTransform_preserves_pair_general` and
the Chapter 9 strategy doc.
-/

namespace RNotesQseries
namespace PartII
namespace Ch09

section Field

variable {R : Type*} [Field R]

/-- The Bailey pair relation, finite form. `BaileyTerm a q n α k` is the
k-th summand in the Bailey defining relation
`β_n = ∑_{k=0}^n α_k / ((q;q)_{n-k} (a q; q)_{n+k})`. -/
noncomputable def BaileyTerm (a q : R) (α : Nat → R) (n k : Nat) : R :=
  α k / (qPochhammer q (n - k) * qPoch (a * q) q (n + k))









/-- The β-side of a Bailey pair, defined by the truncated sum. -/
noncomputable def BaileyBeta (a q : R) (α : Nat → R) (n : Nat) : R :=
  natSum (fun k => BaileyTerm a q α n k) n







































/-- Bailey pair relation checked only up to `N`. -/
def IsBaileyPairUpTo (a q : R) (α β : Nat → R) (N : Nat) : Prop :=
  ∀ n : Nat, n ≤ N → β n = BaileyBeta a q α n



















































































































/-- The nonzero `k = 0` summand for the trivial Bailey pair at `n = 1`. -/
@[simp] theorem BaileyTerm_trivial_one_zero (a q : R) :
    BaileyTerm a q (fun k => if k = 0 then 1 else 0) 1 0 =
      1 / ((1 - q) * (1 - a * q)) := by
  simp [BaileyTerm, qPochhammer, qPoch]

/-- The `k = 1` summand for the trivial Bailey pair at `n = 1` vanishes. -/
@[simp] theorem BaileyTerm_trivial_one_one (a q : R) :
    BaileyTerm a q (fun k => if k = 0 then 1 else 0) 1 1 = 0 := by
  simp [BaileyTerm]





















































/-! ### Rogers–Ramanujan Bailey pair seed and Bailey transform -/



























/-- The Bailey transform of α:
`α'_n = (ρ₁;q)_n · (ρ₂;q)_n · (aq/(ρ₁ρ₂))^n / ((aq/ρ₁;q)_n · (aq/ρ₂;q)_n) · α_n`. -/
noncomputable def BaileyTransformAlpha (a q ρ₁ ρ₂ : R) (α : Nat → R) (n : Nat) : R :=
  qPoch ρ₁ q n * qPoch ρ₂ q n * (a * q / (ρ₁ * ρ₂)) ^ n /
  (qPoch (a * q / ρ₁) q n * qPoch (a * q / ρ₂) q n) * α n



















/-- The finite Bailey transform on β:
`β'_n = ∑_{k=0}^n ((ρ₁;q)_k(ρ₂;q)_k(aq/(ρ₁ρ₂))^k
  (aq/(ρ₁ρ₂);q)_{n-k}) /
  ((aq/ρ₁;q)_n(aq/ρ₂;q)_n(q;q)_{n-k}) · β_k`.
This is the finite algebraic side of Bailey's lemma. -/
noncomputable def BaileyTransformBeta (a q ρ₁ ρ₂ : R) (β : Nat → R) (n : Nat) : R :=
  natSum
    (fun k =>
      (qPoch ρ₁ q k * qPoch ρ₂ q k * (a * q / (ρ₁ * ρ₂)) ^ k *
        qPoch (a * q / (ρ₁ * ρ₂)) q (n - k)) /
      (qPoch (a * q / ρ₁) q n * qPoch (a * q / ρ₂) q n *
        qPochhammer q (n - k)) * β k)
    n





















































































































































































































































































































































































































































































-- (For (aq;q)_13 / (aq;q)_12, reuse `BaileyTransform_seven_qpoch_aq_thirteen_over_twelve`.)






















































































































































































-- NOTE: There is intentionally no
-- `BaileyTransform_eight_alpha_zero_common_denominator_identity`.
-- The `*_alpha_zero_*_ratio` / `*_common_denominator_identity` ladder for
-- n = 2..7 is the original hand-expansion route and is superseded: the finite
-- Bailey lemma is now proved in full generality by
-- `BaileyTransform_preserves_pair_general` (see `section GeneralBaileyLemma`),
-- which factors through the q-Pfaff–Saalschütz kernel identity
-- `baileyKernelSum = baileyKernelTarget` rather than per-n common-denominator
-- expansions. Nothing references the n = 8 identity; the n = 8 ratio lemmas
-- above are kept only as a verified cross-check of the ladder pattern. The
-- remaining genuine analytic input is the *general* q-Pfaff–Saalschütz
-- summation (currently discharged unconditionally only for the boundary
-- j = n and for the small (n, j) instances consumed by the n ≤ 2
-- specializations); that, not this n = 8 polynomial, is the open item.











































































































































































































































































































/-! ### General Bailey lemma framework

The following section develops the structural tools needed for the general
finite Bailey lemma:  if `(α, β)` is a Bailey pair relative to `a`, then
`(BaileyTransformAlpha α, BaileyTransformBeta β)` is again a Bailey pair.

The proof reduces to a single algebraic kernel identity via double-sum swap. -/

section GeneralBaileyLemma

open Finset in
/-- Bridge: `natSum` equals `Finset.sum` over `range (N+1)`. -/
theorem natSum_eq_sum_range' (f : ℕ → R) (N : ℕ) :
    natSum f N = ∑ n ∈ range (N + 1), f n := by
  induction N with
  | zero => simp [natSum]
  | succ N ih => rw [natSum_succ, ih]; simp [sum_range_succ, Nat.add_assoc]

open Finset in
/-- `BaileyBeta` as a `Finset.sum`. -/
theorem BaileyBeta_eq_sum (a q : R) (α : Nat → R) (n : Nat) :
    BaileyBeta a q α n = ∑ k ∈ range (n + 1), BaileyTerm a q α n k := by
  rw [BaileyBeta, natSum_eq_sum_range']

open Finset in
/-- `BaileyTransformBeta` as a `Finset.sum`. -/
theorem BaileyTransformBeta_eq_sum (a q ρ₁ ρ₂ : R) (β : Nat → R) (n : Nat) :
    BaileyTransformBeta a q ρ₁ ρ₂ β n =
      ∑ k ∈ range (n + 1),
        ((qPoch ρ₁ q k * qPoch ρ₂ q k * (a * q / (ρ₁ * ρ₂)) ^ k *
          qPoch (a * q / (ρ₁ * ρ₂)) q (n - k)) /
        (qPoch (a * q / ρ₁) q n * qPoch (a * q / ρ₂) q n *
          qPochhammer q (n - k)) * β k) := by
  rw [BaileyTransformBeta, natSum_eq_sum_range']

/-- The coefficient in `BaileyTransformBeta`: the weight of `β_k` in the
transform at level `n`. -/
noncomputable def baileyTransformCoeff (a q ρ₁ ρ₂ : R) (n k : Nat) : R :=
  (qPoch ρ₁ q k * qPoch ρ₂ q k * (a * q / (ρ₁ * ρ₂)) ^ k *
    qPoch (a * q / (ρ₁ * ρ₂)) q (n - k)) /
  (qPoch (a * q / ρ₁) q n * qPoch (a * q / ρ₂) q n *
    qPochhammer q (n - k))

/-- `BaileyTransformBeta` rewritten using the named coefficient
`baileyTransformCoeff`. -/
theorem BaileyTransformBeta_eq_sum_coeff (a q ρ₁ ρ₂ : R) (β : Nat → R) (n : Nat) :
    BaileyTransformBeta a q ρ₁ ρ₂ β n =
      ∑ k ∈ Finset.range (n + 1), baileyTransformCoeff a q ρ₁ ρ₂ n k * β k := by
  rw [BaileyTransformBeta_eq_sum]
  simp only [baileyTransformCoeff]

/-- Substituting the Bailey-pair relation into `BaileyTransformBeta` rewrites
each `β k` as the Bailey-beta sum generated by `α`. -/
theorem BaileyTransformBeta_of_pair (a q ρ₁ ρ₂ : R) {α β : Nat → R} {n : Nat}
    (h : IsBaileyPairUpTo a q α β n) :
    BaileyTransformBeta a q ρ₁ ρ₂ β n =
      ∑ k ∈ Finset.range (n + 1),
        baileyTransformCoeff a q ρ₁ ρ₂ n k *
          ∑ j ∈ Finset.range (k + 1), BaileyTerm a q α k j := by
  rw [BaileyTransformBeta_eq_sum_coeff]
  refine Finset.sum_congr rfl fun k hk => ?_
  congr 1
  rw [← BaileyBeta_eq_sum]
  exact h k (by simpa using hk)

/-- The right-hand side of the Bailey-pair preservation goal: `BaileyBeta`
applied to `BaileyTransformAlpha α` expanded as an explicit `Finset.sum`. -/
theorem BaileyBeta_transformAlpha_eq (a q ρ₁ ρ₂ : R) (α : Nat → R) (n : Nat) :
    BaileyBeta a q (BaileyTransformAlpha a q ρ₁ ρ₂ α) n =
      ∑ j ∈ Finset.range (n + 1),
        (qPoch ρ₁ q j * qPoch ρ₂ q j * (a * q / (ρ₁ * ρ₂)) ^ j /
          (qPoch (a * q / ρ₁) q j * qPoch (a * q / ρ₂) q j) * α j) /
        (qPochhammer q (n - j) * qPoch (a * q) q (n + j)) := by
  rw [BaileyBeta_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [BaileyTerm, BaileyTransformAlpha]

open Finset in
/-- Triangular Fubini for the Bailey transform expansion: the double sum
indexed `(k, j)` with `0 ≤ j ≤ k ≤ n` re-indexed as `(j, k)` with
`0 ≤ j ≤ n` outside and `j ≤ k ≤ n` inside. -/
theorem BaileyTransformBeta_of_pair_double_sum (a q ρ₁ ρ₂ : R)
    {α β : Nat → R} {n : Nat} (h : IsBaileyPairUpTo a q α β n) :
    BaileyTransformBeta a q ρ₁ ρ₂ β n =
      ∑ j ∈ range (n + 1),
        α j * ∑ k ∈ (range (n + 1)).filter (fun k => j ≤ k),
          baileyTransformCoeff a q ρ₁ ρ₂ n k /
            (qPochhammer q (k - j) * qPoch (a * q) q (k + j)) := by
  rw [BaileyTransformBeta_of_pair a q ρ₁ ρ₂ h]
  -- Define the integrand on the (k, j) triangle.
  set F : Nat → Nat → R := fun k j =>
    baileyTransformCoeff a q ρ₁ ρ₂ n k * α j /
      (qPochhammer q (k - j) * qPoch (a * q) q (k + j)) with hF
  -- Step 1: rewrite each LHS inner sum as ∑ j over F k j.
  have step1 :
      ∀ k ∈ range (n + 1),
        baileyTransformCoeff a q ρ₁ ρ₂ n k *
            ∑ j ∈ range (k + 1), BaileyTerm a q α k j =
          ∑ j ∈ range (k + 1), F k j := by
    intro k _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [BaileyTerm, hF]
    ring
  rw [Finset.sum_congr rfl step1]
  -- Step 2: re-index inner range(k+1) as range(n+1).filter (· ≤ k)
  -- so both outer and inner sums share the same fixed Finset.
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
  -- Step 3: Fubini on range(n+1) × range(n+1) restricted by j ≤ k.
  -- Convert each inner filter-sum to an indicator sum over range(n+1),
  -- swap, then re-apply the filter on the other axis.
  rw [show (∑ k ∈ range (n + 1),
              ∑ j ∈ (range (n + 1)).filter (fun j => j ≤ k), F k j) =
          ∑ j ∈ range (n + 1),
              ∑ k ∈ (range (n + 1)).filter (fun k => j ≤ k), F k j from ?_]
  · -- Step 4: factor α j out of each inner sum.
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [hF]
    ring
  · -- Prove the Fubini-on-rectangle swap.
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]

/-! #### q-Pfaff–Saalschütz kernel identity

The final analytic input needed for the general Bailey lemma is a single
pointwise evaluation of the inner sum from `BaileyTransformBeta_of_pair_double_sum`:
for each `0 ≤ j ≤ n`,

  ∑_{k=j}^{n} c_{nk} / ((q;q)_{k-j} (aq;q)_{k+j})
    = (ρ₁;q)_j (ρ₂;q)_j (aq/(ρ₁ρ₂))^j /
      ((aq/ρ₁;q)_j (aq/ρ₂;q)_j (q;q)_{n-j} (aq;q)_{n+j})

This is an instance of the q-Pfaff–Saalschütz (Jackson) summation formula.
The identity itself is left as an analytic hypothesis;
`BaileyTransform_preserves_pair_general` is the structural theorem
that consumes it.  The single-term boundary case `j = n` is verified
unconditionally below. -/

/-- The q-Pfaff–Saalschütz kernel sum, indexed by `j ≤ n`. -/
noncomputable def baileyKernelSum (a q ρ₁ ρ₂ : R) (n j : Nat) : R :=
  ∑ k ∈ (Finset.range (n + 1)).filter (fun k => j ≤ k),
    baileyTransformCoeff a q ρ₁ ρ₂ n k /
      (qPochhammer q (k - j) * qPoch (a * q) q (k + j))

/-- The q-Pfaff–Saalschütz kernel target value at `(n, j)`. -/
noncomputable def baileyKernelTarget (a q ρ₁ ρ₂ : R) (n j : Nat) : R :=
  qPoch ρ₁ q j * qPoch ρ₂ q j * (a * q / (ρ₁ * ρ₂)) ^ j /
    (qPoch (a * q / ρ₁) q j * qPoch (a * q / ρ₂) q j *
     qPochhammer q (n - j) * qPoch (a * q) q (n + j))

/-- Boundary case `j = n`: the kernel sum collapses to a single term. -/
theorem baileyKernelSum_eq_target_n (a q ρ₁ ρ₂ : R) (n : Nat) :
    baileyKernelSum a q ρ₁ ρ₂ n n = baileyKernelTarget a q ρ₁ ρ₂ n n := by
  unfold baileyKernelSum baileyKernelTarget baileyTransformCoeff
  have hfilter : (Finset.range (n + 1)).filter (fun k => n ≤ k) = {n} := by
    ext k
    simp [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    omega
  rw [hfilter, Finset.sum_singleton]
  simp [div_div]












/-- **General finite Bailey lemma**, factored through the q-Pfaff–Saalschütz
kernel identity.

Given the kernel evaluation as an explicit hypothesis on every `j ∈ [0, n]`,
the Bailey transform sends Bailey pairs to Bailey pairs at level `n`.
The hypothesis isolates the single analytic input; the theorem itself is
purely structural.  The boundary case `j = n` is verified by
`baileyKernelSum_eq_target_n` and the interior cases are the q-Saalschütz
summation. -/
theorem BaileyTransform_preserves_pair_general
    (a q ρ₁ ρ₂ : R) {α β : Nat → R} (n : Nat)
    (hpair : IsBaileyPairUpTo a q α β n)
    (hkernel : ∀ j ∈ Finset.range (n + 1),
      baileyKernelSum a q ρ₁ ρ₂ n j = baileyKernelTarget a q ρ₁ ρ₂ n j) :
    BaileyTransformBeta a q ρ₁ ρ₂ β n =
      BaileyBeta a q (BaileyTransformAlpha a q ρ₁ ρ₂ α) n := by
  rw [BaileyTransformBeta_of_pair_double_sum a q ρ₁ ρ₂ hpair,
      BaileyBeta_transformAlpha_eq a q ρ₁ ρ₂ α n]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hk :
      (∑ k ∈ (Finset.range (n + 1)).filter (fun k => j ≤ k),
          baileyTransformCoeff a q ρ₁ ρ₂ n k /
            (qPochhammer q (k - j) * qPoch (a * q) q (k + j))) =
        baileyKernelTarget a q ρ₁ ρ₂ n j := by
    show baileyKernelSum a q ρ₁ ρ₂ n j = _
    exact hkernel j hj
  rw [hk]
  unfold baileyKernelTarget
  ring

/-! #### Specializations: Bailey-pair preservation through the verified q-PS instances

The verified kernel instances `baileyKernelSum_eq_target_n` and the
n=1, n=2 j-companions discharge the q-PS hypothesis of
`BaileyTransform_preserves_pair_general` for `n ≤ 2`. The resulting
specialised theorems require only the natural nonvanishing hypotheses
on the q-Pochhammer denominators. -/





end GeneralBaileyLemma

/-! ### §9.2 Lemma 9.1 — Base case (Eq. 9.26)

Lemma 9.1 (Eq. 9.10) is the matrix identity `LM = MD`. The base case
`m = 0` reads (Eq. 9.26):

  `∑_{k=0}^{n} x^k q^{k²} [n; k]_q / (xq; q)_k = 1 / (xq; q)_n`.

We prove this by induction on `n`.
-/

/-- Key identity: `(a;q)_{n+1} = (1 - a) · (aq;q)_n`. -/
theorem qPoch_succ_shift (a q : R) (n : Nat) :
    qPoch a q (n + 1) = (1 - a) * qPoch (a * q) q n := by
  induction n with
  | zero => simp [qPoch]
  | succ n ih =>
    rw [qPoch_succ, ih, qPoch_succ]
    ring

/-- Corollary: `(xq;q)_{n+1} = (1-xq) · (xq²;q)_n`. -/
theorem qPoch_xq_succ_shift (x q : R) (n : Nat) :
    qPoch (x * q) q (n + 1) = (1 - x * q) * qPoch (x * q ^ 2) q n := by
  rw [qPoch_succ_shift]; ring_nf

/-- The LHS of Eq. (9.26): `∑_{k=0}^{N} x^k q^{k²} [N;k]_q / (xq;q)_k`. -/
noncomputable def lemma91Base (x q : R) (N : Nat) : R :=
  ∑ k ∈ Finset.range (N + 1),
    x ^ k * q ^ (k * k) * gaussianBinom q N k / qPoch (x * q) q k

theorem lemma91Base_zero (x q : R) : lemma91Base x q 0 = 1 := by
  simp [lemma91Base, gaussianBinom, qPoch]

/-- The RHS of Eq. (9.26): `1 / (xq; q)_N`. -/
noncomputable def lemma91Target (x q : R) (N : Nat) : R :=
  1 / qPoch (x * q) q N

theorem lemma91Target_zero (x q : R) : lemma91Target x q 0 = 1 := by
  simp [lemma91Target, qPoch]







/-- The LHS recurrence for Lemma 9.1 base case (Eq. 9.26).
Both sides satisfy `g(N+1,x) = g(N,x) + xq^{N+1}/(1-xq)·g(N,xq)`.
Proof requires: Gaussian binomial recurrence + qPoch shift + Finset.sum reindex.
This is the KEY UNSOLVED STEP for the general Lemma 9.1. -/
private lemma gaussianBinom_eq_zero_of_lt' (q : R) {n k : Nat} (h : n < k) :
    gaussianBinom q n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp [gaussianBinom, ih (show n < k + 1 by omega), ih (show n < k by omega)]

private lemma shift_term_eq' (x q : R) (N k : Nat) (hk : k ≤ N) :
    x ^ (k + 1) * q ^ ((k + 1) * (k + 1)) * (q ^ (N - k) * gaussianBinom q N k) /
      qPoch (x * q) q (k + 1) =
    x * q ^ (N + 1) / (1 - x * q) *
      ((x * q) ^ k * q ^ (k * k) * gaussianBinom q N k / qPoch (x * q ^ 2) q k) := by
  rw [qPoch_xq_succ_shift]
  by_cases hxq' : (1 : R) - x * q = 0
  · simp [hxq']
  by_cases hP : qPoch (x * q ^ 2) q k = 0
  · simp [hP, mul_zero]
  · field_simp [hxq', hP]
    have hexp : (k + 1) * (k + 1) + (N - k) = k * k + k + (N + 1) := by
      have : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
      omega
    calc x ^ (k + 1) * q ^ ((k + 1) * (k + 1)) * q ^ (N - k) * gaussianBinom q N k
        = x ^ (k + 1) * q ^ ((k + 1) * (k + 1) + (N - k)) * gaussianBinom q N k := by
            rw [pow_add]; ring
      _ = x ^ (k + 1) * q ^ (k * k + k + (N + 1)) * gaussianBinom q N k := by
            rw [hexp]
      _ = gaussianBinom q N k * x * q ^ (N + 1) * (x * q) ^ k * q ^ (k * k) := by
            rw [pow_succ x, pow_add q (k * k + k), pow_add q (k * k), mul_pow]; ring

private lemma s1_last_zero' (x q : R) (N : Nat) :
    x ^ (N + 1) * q ^ ((N + 1) * (N + 1)) * gaussianBinom q N (N + 1) /
      qPoch (x * q) q (N + 1) = 0 := by
  have : gaussianBinom q N (N + 1) = 0 := gaussianBinom_eq_zero_of_lt' q (by omega)
  simp [this]

private lemma qPoch_xqq_eq' (x q : R) (k : Nat) :
    qPoch (x * q * q) q k = qPoch (x * q ^ 2) q k := by congr 1; ring

set_option maxHeartbeats 1600000 in
theorem lemma91Base_recurrence (x q : R) (N : Nat)
    (_hxq : (1 : R) - x * q ≠ 0) :
    lemma91Base x q (N + 1) =
      lemma91Base x q N +
        x * q ^ (N + 1) / (1 - x * q) * lemma91Base (x * q) q N := by
  simp only [lemma91Base]
  simp_rw [qPoch_xqq_eq']
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.zero_mul, one_mul, gaussianBinom_zero_right, qPoch_zero, div_one]
  have hgb : ∀ k ∈ Finset.range (N + 1),
      x ^ (k + 1) * q ^ ((k + 1) * (k + 1)) * gaussianBinom q (N + 1) (k + 1) /
        qPoch (x * q) q (k + 1) =
      x ^ (k + 1) * q ^ ((k + 1) * (k + 1)) * gaussianBinom q N (k + 1) /
        qPoch (x * q) q (k + 1) +
      x * q ^ (N + 1) / (1 - x * q) *
        ((x * q) ^ k * q ^ (k * k) * gaussianBinom q N k / qPoch (x * q ^ 2) q k) := by
    intro k hk
    have hk_le : k ≤ N := by simp [Finset.mem_range] at hk; omega
    show x ^ (k + 1) * q ^ ((k + 1) * (k + 1)) *
        (gaussianBinom q N (k + 1) + q ^ (N - k) * gaussianBinom q N k) /
        qPoch (x * q) q (k + 1) = _
    rw [mul_add, add_div]; congr 1
    exact shift_term_eq' x q N k hk_le
  rw [Finset.sum_congr rfl hgb, Finset.sum_add_distrib, ← Finset.mul_sum]
  conv_lhs => rw [show ∀ (a b c : R), (a + b) + c = (c + a) + b from by intro a b c; abel]
  congr 1
  rw [Finset.sum_range_succ, s1_last_zero', add_zero, Finset.sum_range_succ']
  simp only [pow_zero, Nat.zero_mul, one_mul, gaussianBinom_zero_right, qPoch_zero, div_one]
  abel

/-- The RHS recurrence for Lemma 9.1 base case. -/
theorem lemma91Target_recurrence (x q : R) (N : Nat)
    (hxq : (1 : R) - x * q ≠ 0)
    (hD : qPoch (x * q) q (N + 1) ≠ 0) :
    lemma91Target x q (N + 1) =
      lemma91Target x q N +
        x * q ^ (N + 1) / (1 - x * q) * lemma91Target (x * q) q N := by
  simp only [lemma91Target]
  have hqpoch_eq : qPoch (x * q * q) q N = qPoch (x * q ^ 2) q N := by congr 1; ring
  rw [hqpoch_eq]
  rw [qPoch_xq_succ_shift]
  have hDN : qPoch (x * q) q N ≠ 0 := by
    intro h; exact hD (by rw [qPoch_succ]; exact mul_eq_zero_of_left h _)
  have hDxq : qPoch (x * q ^ 2) q N ≠ 0 := by
    intro h; apply hD; rw [qPoch_xq_succ_shift]; exact mul_eq_zero_of_right _ h
  field_simp [hxq, hDN, hDxq]
  have hrel : (1 - x * q) * qPoch (x * q ^ 2) q N =
      qPoch (x * q) q N * (1 - x * q * q ^ N) := by
    have h1 := qPoch_xq_succ_shift x q N; rw [qPoch_succ] at h1; exact h1.symm
  linear_combination -hrel

/-- `qPoch (x*q) q N ≠ 0` when all factors `1 - x*q^{k+1}` are nonzero. -/
private lemma qPoch_ne_zero_of_factors (x q : R) (N : Nat)
    (h : ∀ k, k < N → (1 : R) - x * q ^ (k + 1) ≠ 0) :
    qPoch (x * q) q N ≠ 0 := by
  induction N with
  | zero => simp [qPoch]
  | succ N ih =>
    rw [qPoch_succ]
    apply mul_ne_zero
    · exact ih (fun k hk => h k (by omega))
    · have := h N (by omega)
      intro heq; apply this
      rwa [show x * q * q ^ N = x * q ^ (N + 1) from by ring] at heq

/-- **Lemma 9.1 base case (Eq. 9.26).**
`∑_{k=0}^{N} x^k q^{k²} [N;k]_q / (xq;q)_k = 1 / (xq;q)_N`. -/
theorem lemma91_base_general (q : R) : ∀ (N : Nat) (x : R),
    (∀ k, k < N → (1 : R) - x * q ^ (k + 1) ≠ 0) →
    lemma91Base x q N = lemma91Target x q N := by
  intro N; induction N with
  | zero => intro _ _; rw [lemma91Base_zero, lemma91Target_zero]
  | succ N ih =>
    intro x hxq
    have hxq_N : ∀ k, k < N → (1 : R) - x * q ^ (k + 1) ≠ 0 :=
      fun k hk => hxq k (by omega)
    have hxq1 : (1 : R) - x * q ≠ 0 := by
      have := hxq 0 (by omega); simpa using this
    have hD : qPoch (x * q) q (N + 1) ≠ 0 := qPoch_ne_zero_of_factors x q (N + 1) hxq
    have hxq_shifted : ∀ k, k < N → (1 : R) - (x * q) * q ^ (k + 1) ≠ 0 := by
      intro k hk
      have := hxq (k + 1) (by omega)
      rwa [show x * q * q ^ (k + 1) = x * q ^ (k + 1 + 1) from by ring]
    rw [lemma91Base_recurrence x q N hxq1, lemma91Target_recurrence x q N hxq1 hD,
        ih x hxq_N, ih (x * q) hxq_shifted]

/-! ### General Lemma 9.1 (Chan Eq. 9.10/9.27): the `m > 0` parameter

The matrix identity `LM = MD` gives, for each `m ≥ 0`:
`∑_{k=0}^N x^k q^{k(k+m)} [N;k]_q / (xq;q)_{k+m} = 1 / (xq;q)_{N+m}`.

The `m = 0` case is `lemma91_base_general` (Eq. 9.26). The general case
reduces to the `m = 0` case via the substitution `x → xq^m` combined with
the q-Pochhammer splitting identity `(xq;q)_{k+m} = (xq;q)_m · (xq^{m+1};q)_k`. -/

/-- Multiplicativity of qPoch under index splitting:
`(a;q)_{k+m} = (a;q)_m · (a·q^m;q)_k`. -/
theorem qPoch_split (a q : R) (m : Nat) :
    ∀ k : Nat, qPoch a q (k + m) = qPoch a q m * qPoch (a * q ^ m) q k
  | 0 => by simp
  | k + 1 => by
    have hidx : k + 1 + m = (k + m) + 1 := by omega
    rw [hidx, qPoch_succ, qPoch_split a q m k, qPoch_succ]
    have hpow : a * q ^ m * q ^ k = a * q ^ (k + m) := by
      rw [mul_assoc, ← pow_add, Nat.add_comm m k]
    rw [hpow]; ring

/-- LHS of general Lemma 9.1 (`m` parameter). -/
noncomputable def lemma91BaseM (x q : R) (m N : Nat) : R :=
  ∑ k ∈ Finset.range (N + 1),
    x ^ k * q ^ (k * (k + m)) * gaussianBinom q N k / qPoch (x * q) q (k + m)

/-- RHS of general Lemma 9.1 (closed form). -/
noncomputable def lemma91TargetM (x q : R) (m N : Nat) : R :=
  1 / qPoch (x * q) q (N + m)





set_option maxHeartbeats 1600000 in
/-- **General Lemma 9.1** (Chan Eq. 9.10/9.27):
`∑_{k=0}^N x^k q^{k(k+m)} [N;k]_q / (xq;q)_{k+m} = 1 / (xq;q)_{N+m}`. -/
theorem lemma91BaseM_eq (x q : R) (m N : Nat)
    (hxq : ∀ k, k < N + m → (1 : R) - x * q ^ (k + 1) ≠ 0) :
    lemma91BaseM x q m N = lemma91TargetM x q m N := by
  -- Nonvanishing of relevant qPoch values
  have h_qm : qPoch (x * q) q m ≠ 0 :=
    qPoch_ne_zero_of_factors x q m (fun k hk => hxq k (by omega))
  -- Apply lemma91_base_general at x' = x * q^m
  have h_subst_hyp : ∀ k, k < N → (1 : R) - (x * q ^ m) * q ^ (k + 1) ≠ 0 := by
    intro k hk
    have hh := hxq (m + k) (by omega)
    have hpow : (x * q ^ m) * q ^ (k + 1) = x * q ^ (m + k + 1) := by
      have hidx : m + (k + 1) = m + k + 1 := by omega
      rw [mul_assoc, ← pow_add, hidx]
    rwa [hpow]
  have h_base : lemma91Base (x * q ^ m) q N = lemma91Target (x * q ^ m) q N :=
    lemma91_base_general q N (x * q ^ m) h_subst_hyp
  have h_arg_eq : (x * q ^ m) * q = (x * q) * q ^ m := by ring
  -- Show: lemma91Base (x*q^m) q N = qPoch (x*q) q m * lemma91BaseM x q m N
  have h_relate : lemma91Base (x * q ^ m) q N
      = qPoch (x * q) q m * lemma91BaseM x q m N := by
    simp only [lemma91Base, lemma91BaseM, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    -- LHS: (x*q^m)^k * q^(k*k) * gB / qPoch ((x*q^m)*q) q k
    -- RHS: qPoch (x*q) q m * (x^k * q^(k*(k+m)) * gB / qPoch (x*q) q (k+m))
    -- Step 1: split qPoch (x*q) q (k+m)
    rw [qPoch_split (x * q) q m k]
    rw [show (x * q) * q ^ m = (x * q ^ m) * q from h_arg_eq.symm]
    -- Goal: (x*q^m)^k * q^(k*k) * gB / qPoch ((x*q^m)*q) q k
    --     = qPoch (x*q) q m * (x^k * q^(k*(k+m)) * gB / (qPoch (x*q) q m * qPoch ((x*q^m)*q) q k))
    -- Step 2: cancel qPoch (x*q) q m on RHS
    rw [mul_div_assoc' (qPoch (x * q) q m) _ _]
    rw [mul_div_mul_left _ _ h_qm]
    -- Goal: (x*q^m)^k * q^(k*k) * gB / qPoch ((x*q^m)*q) q k
    --     = x^k * q^(k*(k+m)) * gB / qPoch ((x*q^m)*q) q k
    -- Same denominator; check numerators
    congr 1
    rw [mul_pow, ← pow_mul]
    rw [show x ^ k * q ^ (m * k) * q ^ (k * k) = x ^ k * q ^ (m * k + k * k) from by
      rw [pow_add]; ring]
    congr 2; ring
  -- Combine to get lemma91BaseM = lemma91TargetM
  apply mul_left_cancel₀ h_qm
  rw [← h_relate, h_base]
  simp only [lemma91Target, lemma91TargetM]
  rw [h_arg_eq, qPoch_split (x * q) q m N]
  field_simp

/-! ### Corollary: Lemma 9.1 base case at `x = 1` (Chan Eq. 9.12)

Setting `x = 1` in the general base case gives
`∑_{k=0}^{N} q^{k²} [N;k]_q / (q;q)_k = 1 / (q;q)_N`,
which is a key ingredient for the finite Rogers-Ramanujan identity. -/







/-! ### The M-operator (ρ → ∞ limit of Bailey transform, at a = 1)

The M-operator is the key transform for Rogers-Ramanujan identities. It takes a
Bailey pair (α, β) w.r.t. `a = 1` to a new Bailey pair (Mα, Mβ) defined by:
- `(Mα)_n = q^{n²} α_n`
- `(Mβ)_n = ∑_{k=0}^n q^{k²} β_k / (q;q)_{n-k}`

The preservation property `Mβ = BaileyBeta 1 q (Mα)` follows directly from
General Lemma 9.1 via a double-sum swap.

This is the missing piece for finite/infinite Rogers-Ramanujan from the
Bailey pair `(a*, b*)`. -/

















-- M_preserves_BaileyPair (general n): proof structure clear from Lemma 9.1 + double-sum swap,
-- but Lean formalization of the swap+reindex requires more careful sum_comm'/sum_Ico machinery.
-- Concrete cases n=0,1,2 above suffice for finite RR verification up to n=2.

/-! ### Bailey pair (a*, b*) — Rogers-Ramanujan source

The Bailey pair derived from finite JTP at `z = 1`:
- `b*_n = δ_{n,0}` (since `(1)_n = 0` for `n ≥ 1`)
- `a*_k` involves `(-1)^k q^{k²/2}` terms

With `x = 1`, Theorem 9.2 `(L²b*)_n = (MD²a*)_n` gives the finite RR
identity Eq. (9.21). -/































































































/-! ### Gaussian binomial evaluations for finite RR verifications -/















/-! ### Bailey pair connection (continued) -/























































-- finiteRRRHS_two: the given definition of finiteRRRHS doesn't match finiteRRLHS at n ≥ 2.
-- The Schur-Bressoud finite RR identity needs a bilateral sum or different unilateral form.
-- (n=0, n=1 happen to work; deferred.)

end Field

end Ch09
end PartII
end RNotesQseries


