-- Prove2me | Definitions.hex_91.hex_a5.Def_RNotes_Foundation_FiniteBaileyTransform
-- name    : RNotes_Foundation_FiniteBaileyTransform
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:43:14.68351+00:00
-- url     : https://prove2.me/theorems/91a5d26b-b2b9-5640-9446-491d9a45c7d9
-- title:
--   Lost Notebook formalization support module Foundation.FiniteBaileyTransform
-- statement:
--   Support module `RNotes.Foundation.FiniteBaileyTransform` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 2 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Foundation.FiniteBaileyTransform of the rnote repository at 10f18208.

import Definitions.hex_21.hex_a9.Def_RNotes_Upstream_Bailey

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# A reusable regular locus for the finite Bailey transform

The upstream q-Pfaff--Saalschutz proof establishes Bailey-pair preservation
at one outer index, with every possible divisor listed explicitly.  To apply
that result successively, RNotes needs one uniform hypothesis through a
truncation level `N`.  `TransformRegular` is exactly that pointwise generic
locus, and `transformPairUpTo` restricts it to each `n <= N`.

No summation identity is included in the regularity predicate: its fields
only assert that the finite products and linear factors appearing as
denominators in the upstream algebra do not vanish.
-/

namespace RNotes.Foundation.FiniteBaileyTransform

open RNotes

/-- Uniform nonvanishing data for the finite Bailey transform through level
`N`.  The final field is the explicit product denominator in the kernel
target; retaining it verbatim makes the facade faithful to the audited
upstream theorem and permits factorwise discharge in concrete applications. -/
def TransformRegular (a q rho1 rho2 : ℂ) (N : ℕ) : Prop :=
  rho1 ≠ 0 ∧ rho2 ≠ 0 ∧ a ≠ 0 ∧ q ≠ 0 ∧
  (∀ n, n ≤ N → Upstream.finiteQPoch (a * q / rho1) q n ≠ 0) ∧
  (∀ n, n ≤ N → Upstream.finiteQPoch (a * q / rho2) q n ≠ 0) ∧
  (∀ j, j < N → 1 - rho1 * q ^ j ≠ 0) ∧
  (∀ j, j < N → 1 - rho2 * q ^ j ≠ 0) ∧
  (∀ m, 1 ≤ m → m ≤ N → 1 - q ^ m ≠ 0) ∧
  (∀ m, m ≤ 2 * N → 1 - a * q * q ^ m ≠ 0) ∧
  (∀ m, m ≤ N → Upstream.finiteQPochhammer q m ≠ 0) ∧
  (∀ m, m ≤ 2 * N → Upstream.finiteQPoch (a * q) q m ≠ 0) ∧
  (∀ m, m ≤ N → 1 - (a * q / (rho1 * rho2)) * q ^ m ≠ 0) ∧
  (∀ n, n ≤ N → ∀ j, j ≤ n →
    (rho1 * rho2) ^ j *
      (Upstream.finiteQPoch (a * q / rho1) q j *
        Upstream.finiteQPoch (a * q / rho2) q j *
        Upstream.finiteQPochhammer q (n - j) *
        Upstream.finiteQPoch (a * q) q (n + j)) ≠ 0)

/-- The audited finite Bailey transform preserves a pair uniformly through
`N` on `TransformRegular`.  The proof performs no new hypergeometric
algebra: it specializes the upstream kernel theorem at each outer index and
weakens every uniform nonvanishing bound from `N` to that index. -/
theorem transformPairUpTo (a q rho1 rho2 : ℂ)
    (alpha beta : ℕ → ℂ) (N : ℕ)
    (hpair : Upstream.Bailey.IsPairUpTo a q alpha beta N)
    (hreg : TransformRegular a q rho1 rho2 N) :
    Upstream.Bailey.IsPairUpTo a q
      (Upstream.Bailey.TransformAlpha a q rho1 rho2 alpha)
      (Upstream.Bailey.TransformBeta a q rho1 rho2 beta) N := by
  rcases hreg with
    ⟨hrho1, hrho2, ha, hq, hE1, hE2, hR1, hR2, hQm, hAQ,
      hPoch, hAQP, hBq, hDj⟩
  intro n hn
  apply Upstream.Bailey.transform_preserves_pair a q rho1 rho2 n
    (fun m hm => hpair m (hm.trans hn)) hrho1 hrho2 ha hq
    (hE1 n hn) (hE2 n hn)
  · intro j hj
    exact hR1 j (hj.trans_le hn)
  · intro j hj
    exact hR2 j (hj.trans_le hn)
  · intro m hm1 hmn
    exact hQm m hm1 (hmn.trans hn)
  · intro m hm
    exact hAQ m (by omega)
  · intro m hm
    exact hPoch m (hm.trans hn)
  · intro m hm
    exact hAQP m (by omega)
  · intro m hm
    exact hBq m (hm.trans hn)
  · exact hDj n hn

end RNotes.Foundation.FiniteBaileyTransform


