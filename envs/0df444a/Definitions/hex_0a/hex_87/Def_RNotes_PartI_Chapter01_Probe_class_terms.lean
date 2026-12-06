-- Prove2me | Definitions.hex_0a.hex_87.Def_RNotes_PartI_Chapter01_Probe_class_terms
-- name    : RNotes_PartI_Chapter01_Probe_class_terms
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:30:43.577846+00:00
-- url     : https://prove2.me/theorems/0a8760ea-8878-51b9-8e4a-835a130e3294
-- title:
--   Lost Notebook formalization support module PartI.Chapter01.Probe_class_terms
-- statement:
--   Support module `RNotes.PartI.Chapter01.Probe_class_terms` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 44 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter01.Probe_class_terms of the rnote repository at 163a232e.

import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Definitions.hex_64.hex_89.Def_RNotes_Foundation_RamanujanThetaDissection
import Definitions.hex_95.hex_e7.Def_RNotes_PartI_Chapter01_Entry_1_2_2_Dissection
import Definitions.hex_85.hex_ab.Def_RNotes_PartI_Chapter01_Probe_class234

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
Probe: Nat-form exponent lemmas and termwise dissections for residue classes
0, 2, -2, -1 of `T(λ,r) = f(-r,-λr²)`.

The residue class `m = 5n + t` term factors as a prefactor times the `n`-th
term of a re-scaled theta.  Mirroring the verified class-1 architectecture, each
termwise identity reduces to a λ- and (combined) r-exponent balance at the Nat
level plus a sign-parity comparison:

```text
class 0 (m = 5n)    :  term(-r,-λr²,5n)        =        term(-λ^10 r^35,-λ^15 r^40,n)
class 2 (m = 5n+2)  :  term(-r,-λr²,5n+2)      =  λr^5·term(-λ^20 r^65,-λ^5 r^10,n)
class 3 (m = 5n-2)  :  term(-r,-λr²,5n-2)      =  λ³r^7·term(-r^5,-λ^25 r^70,n)
class 4 (m = 5n-1)  :  term(-r,-λr²,5n-1)      =  -λr²·term(-λ^5 r^20,-λ^20 r^55,n)
```

The Integer exponent identities are proved in `Probe_class234.lean`; here we
cast them to Nat powers and assemble the termwise factorizations.
-/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace RNotes

namespace Entry_1_2_2_Probe

open RNotes.PartI.Chapter01.Entry_1_2_2

/-! ## Class-0 Nat exponents (`m = 5n`) -/

/-- Nat form: the power of `λ` on the class-0 term. -/
private theorem class0_exp_lambda_nat (n : ℤ) :
    thetaBackwardExponent (5 * n) =
      10 * thetaForwardExponent n + 15 * thetaBackwardExponent n := by
  apply Int.ofNat_inj.mp
  change ((thetaBackwardExponent (5 * n) : ℕ) : ℤ) =
      ((10 * thetaForwardExponent n + 15 * thetaBackwardExponent n : ℕ) : ℤ)
  norm_num
  rw [thetaBackwardExponent_cast, thetaForwardExponent_cast,
    thetaBackwardExponent_cast]
  exact class0_exp_lambda n

/-- Nat form: the combined power of `r` on the class-0 term. -/
private theorem class0_exp_r_nat (n : ℤ) :
    thetaForwardExponent (5 * n) + 2 * thetaBackwardExponent (5 * n) =
      35 * thetaForwardExponent n + 40 * thetaBackwardExponent n := by
  apply Int.ofNat_inj.mp
  change (((thetaForwardExponent (5 * n) : ℕ) + 2 * thetaBackwardExponent (5 * n) : ℕ) : ℤ) =
      ((35 * thetaForwardExponent n + 40 * thetaBackwardExponent n : ℕ) : ℤ)
  push_cast
  rw [thetaForwardExponent_cast, thetaBackwardExponent_cast,
    thetaForwardExponent_cast, thetaBackwardExponent_cast]
  exact class0_exp_r n

/-- Sign for the class-0 term: the two `(-1)`-powers agree. -/
private theorem class0_sign_nat (n : ℤ) :
    (-1 : ℂ) ^ (thetaForwardExponent (5 * n) + thetaBackwardExponent (5 * n)) =
      (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n) := by
  let u : ℤ := thetaForwardInteger (5 * n) + thetaBackwardInteger (5 * n)
  let v : ℤ := thetaForwardInteger n + thetaBackwardInteger n
  have hu : ((thetaForwardExponent (5 * n) + thetaBackwardExponent (5 * n) : ℕ) : ℤ) = u := by
    dsimp [u]
    push_cast
    rw [thetaForwardExponent_cast, thetaBackwardExponent_cast]
  have hv : ((thetaForwardExponent n + thetaBackwardExponent n : ℕ) : ℤ) = v := by
    dsimp [v]
    push_cast
    rw [thetaForwardExponent_cast, thetaBackwardExponent_cast]
  have hsign : (u.negOnePow : ℂ) = (v.negOnePow : ℂ) := by
    dsimp [u, v]
    exact class0_sign_parity n
  rw [← zpow_natCast, ← zpow_natCast]
  rw [hu]
  rw [hv]
  rw [← (Int.cast_negOnePow ℂ u)]
  rw [← (Int.cast_negOnePow ℂ v)]
  exact hsign

/-! ## Class-2 Nat exponents (`m = 5n + 2`) -/

/-- Nat form: the power of `λ` on the class-2 term. -/
private theorem class2_exp_lambda_nat (n : ℤ) :
    thetaBackwardExponent (5 * n + 2) =
      1 + 20 * thetaForwardExponent n + 5 * thetaBackwardExponent n := by
  apply Int.ofNat_inj.mp
  change ((thetaBackwardExponent (5 * n + 2) : ℕ) : ℤ) =
      ((1 + 20 * thetaForwardExponent n + 5 * thetaBackwardExponent n : ℕ) : ℤ)
  norm_num
  rw [thetaBackwardExponent_cast, thetaForwardExponent_cast,
    thetaBackwardExponent_cast]
  exact class2_exp_lambda n

/-- Nat form: the combined power of `r` on the class-2 term. -/
private theorem class2_exp_r_nat (n : ℤ) :
    thetaForwardExponent (5 * n + 2) + 2 * thetaBackwardExponent (5 * n + 2) =
      5 + 65 * thetaForwardExponent n + 10 * thetaBackwardExponent n := by
  apply Int.ofNat_inj.mp
  change (((thetaForwardExponent (5 * n + 2) : ℕ) + 2 * thetaBackwardExponent (5 * n + 2) : ℕ) : ℤ) =
      ((5 + 65 * thetaForwardExponent n + 10 * thetaBackwardExponent n : ℕ) : ℤ)
  push_cast
  rw [thetaForwardExponent_cast, thetaBackwardExponent_cast,
    thetaForwardExponent_cast, thetaBackwardExponent_cast]
  exact class2_exp_r n

/-- Sign for the class-2 term: the two `(-1)`-powers agree. -/
private theorem class2_sign_nat (n : ℤ) :
    (-1 : ℂ) ^ (thetaForwardExponent (5 * n + 2) + thetaBackwardExponent (5 * n + 2)) =
      (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n) := by
  let u : ℤ := thetaForwardInteger (5 * n + 2) + thetaBackwardInteger (5 * n + 2)
  let v : ℤ := thetaForwardInteger n + thetaBackwardInteger n
  have hu : ((thetaForwardExponent (5 * n + 2) + thetaBackwardExponent (5 * n + 2) : ℕ) : ℤ) = u := by
    dsimp [u]
    push_cast
    rw [thetaForwardExponent_cast, thetaBackwardExponent_cast]
  have hv : ((thetaForwardExponent n + thetaBackwardExponent n : ℕ) : ℤ) = v := by
    dsimp [v]
    push_cast
    rw [thetaForwardExponent_cast, thetaBackwardExponent_cast]
  have hsign : (u.negOnePow : ℂ) = (v.negOnePow : ℂ) := by
    dsimp [u, v]
    exact class2_sign_parity n
  rw [← zpow_natCast, ← zpow_natCast]
  rw [hu]
  rw [hv]
  rw [← (Int.cast_negOnePow ℂ u)]
  rw [← (Int.cast_negOnePow ℂ v)]
  exact hsign

/-! ## Class-3 Nat exponents (`m = 5n - 2`) -/

/-- Nat form: the power of `λ` on the class-3 term. -/
private theorem class3_exp_lambda_nat (n : ℤ) :
    thetaBackwardExponent (5 * n - 2) =
      3 + 25 * thetaBackwardExponent n := by
  apply Int.ofNat_inj.mp
  change ((thetaBackwardExponent (5 * n - 2) : ℕ) : ℤ) =
      ((3 + 25 * thetaBackwardExponent n : ℕ) : ℤ)
  norm_num
  rw [thetaBackwardExponent_cast, thetaBackwardExponent_cast]
  exact class3_exp_lambda n

/-- Nat form: the combined power of `r` on the class-3 term. -/
private theorem class3_exp_r_nat (n : ℤ) :
    thetaForwardExponent (5 * n - 2) + 2 * thetaBackwardExponent (5 * n - 2) =
      7 + 5 * thetaForwardExponent n + 70 * thetaBackwardExponent n := by
  apply Int.ofNat_inj.mp
  change (((thetaForwardExponent (5 * n - 2) : ℕ) + 2 * thetaBackwardExponent (5 * n - 2) : ℕ) : ℤ) =
      ((7 + 5 * thetaForwardExponent n + 70 * thetaBackwardExponent n : ℕ) : ℤ)
  push_cast
  rw [thetaForwardExponent_cast, thetaBackwardExponent_cast,
    thetaForwardExponent_cast, thetaBackwardExponent_cast]
  exact class3_exp_r n

/-- Sign for the class-3 term: the two `(-1)`-powers agree. -/
private theorem class3_sign_nat (n : ℤ) :
    (-1 : ℂ) ^ (thetaForwardExponent (5 * n - 2) + thetaBackwardExponent (5 * n - 2)) =
      (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n) := by
  let u : ℤ := thetaForwardInteger (5 * n - 2) + thetaBackwardInteger (5 * n - 2)
  let v : ℤ := thetaForwardInteger n + thetaBackwardInteger n
  have hu : ((thetaForwardExponent (5 * n - 2) + thetaBackwardExponent (5 * n - 2) : ℕ) : ℤ) = u := by
    dsimp [u]
    push_cast
    rw [thetaForwardExponent_cast, thetaBackwardExponent_cast]
  have hv : ((thetaForwardExponent n + thetaBackwardExponent n : ℕ) : ℤ) = v := by
    dsimp [v]
    push_cast
    rw [thetaForwardExponent_cast, thetaBackwardExponent_cast]
  have hsign : (u.negOnePow : ℂ) = (v.negOnePow : ℂ) := by
    dsimp [u, v]
    exact class3_sign_parity n
  rw [← zpow_natCast, ← zpow_natCast]
  rw [hu]
  rw [hv]
  rw [← (Int.cast_negOnePow ℂ u)]
  rw [← (Int.cast_negOnePow ℂ v)]
  exact hsign

/-! ## Class-4 Nat exponents (`m = 5n - 1`) -/

/-- Nat form: the power of `λ` on the class-4 term. -/
private theorem class4_exp_lambda_nat (n : ℤ) :
    thetaBackwardExponent (5 * n - 1) =
      1 + 5 * thetaForwardExponent n + 20 * thetaBackwardExponent n := by
  apply Int.ofNat_inj.mp
  change ((thetaBackwardExponent (5 * n - 1) : ℕ) : ℤ) =
      ((1 + 5 * thetaForwardExponent n + 20 * thetaBackwardExponent n : ℕ) : ℤ)
  norm_num
  rw [thetaBackwardExponent_cast, thetaForwardExponent_cast,
    thetaBackwardExponent_cast]
  exact class4_exp_lambda n

/-- Nat form: the combined power of `r` on the class-4 term. -/
private theorem class4_exp_r_nat (n : ℤ) :
    thetaForwardExponent (5 * n - 1) + 2 * thetaBackwardExponent (5 * n - 1) =
      2 + 20 * thetaForwardExponent n + 55 * thetaBackwardExponent n := by
  apply Int.ofNat_inj.mp
  change (((thetaForwardExponent (5 * n - 1) : ℕ) + 2 * thetaBackwardExponent (5 * n - 1) : ℕ) : ℤ) =
      ((2 + 20 * thetaForwardExponent n + 55 * thetaBackwardExponent n : ℕ) : ℤ)
  push_cast
  rw [thetaForwardExponent_cast, thetaBackwardExponent_cast,
    thetaForwardExponent_cast, thetaBackwardExponent_cast]
  exact class4_exp_r n

/-- Sign for the class-4 term: the LHS carries an extra `(-1)` relative to the
residual theta (the odd-difference sign from `class4_sign_parity`). -/
private theorem class4_sign_nat (n : ℤ) :
    (-1 : ℂ) ^ (thetaForwardExponent (5 * n - 1) + thetaBackwardExponent (5 * n - 1)) =
      -((-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n)) := by
  let u : ℤ := thetaForwardInteger (5 * n - 1) + thetaBackwardInteger (5 * n - 1)
  let v : ℤ := thetaForwardInteger n + thetaBackwardInteger n
  have hu : ((thetaForwardExponent (5 * n - 1) + thetaBackwardExponent (5 * n - 1) : ℕ) : ℤ) = u := by
    dsimp [u]
    push_cast
    rw [thetaForwardExponent_cast, thetaBackwardExponent_cast]
  have hv : ((thetaForwardExponent n + thetaBackwardExponent n : ℕ) : ℤ) = v := by
    dsimp [v]
    push_cast
    rw [thetaForwardExponent_cast, thetaBackwardExponent_cast]
  have hsign : (u.negOnePow : ℂ) = -((v.negOnePow) : ℂ) := by
    dsimp [u, v]
    exact class4_sign_parity n
  rw [← zpow_natCast, ← zpow_natCast]
  rw [hu]
  rw [hv]
  rw [← (Int.cast_negOnePow ℂ u)]
  rw [← (Int.cast_negOnePow ℂ v)]
  exact hsign

/-! ## Termwise class-0 dissection (`m = 5n`) -/

/-- The canonical monomial both sides of the class-0 termwise identity reduce
to. -/
def class0_CN (lambda r : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n)
    * lambda ^ (10 * thetaForwardExponent n + 15 * thetaBackwardExponent n)
    * r ^ (35 * thetaForwardExponent n + 40 * thetaBackwardExponent n)

/-- Sign powers on the left (class-0) side. -/
private lemma class0_lhs_sign (n : ℤ) :
    (-1 : ℂ) ^ thetaForwardExponent (5 * n) *
      (-1 : ℂ) ^ thetaBackwardExponent (5 * n) =
    (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n) := by
  rw [← pow_add, class0_sign_nat]

/-- λ powers on the left (class-0) side. -/
private lemma class0_lhs_lambda (lambda : ℂ) (n : ℤ) :
    lambda ^ thetaBackwardExponent (5 * n) =
    lambda ^ (10 * thetaForwardExponent n + 15 * thetaBackwardExponent n) := by
  rw [class0_exp_lambda_nat]

/-- r powers on the left (class-0) side. -/
private lemma class0_lhs_r (r : ℂ) (n : ℤ) :
    r ^ thetaForwardExponent (5 * n) * r ^ (2 * thetaBackwardExponent (5 * n)) =
    r ^ (35 * thetaForwardExponent n + 40 * thetaBackwardExponent n) := by
  rw [← pow_add, class0_exp_r_nat]

/-- LHS placement: the left side of `class0_T` reduces to `class0_CN`. -/
private theorem class0_T_lhs_eq (lambda r : ℂ) (n : ℤ) :
    ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n) =
      class0_CN lambda r n := by
  unfold class0_CN
  rw [ramanujanThetaTerm]
  rw [show (-r : ℂ) = (-1 : ℂ) * r by ring]
  rw [show (-(lambda * r ^ 2) : ℂ) = (-1 : ℂ) * (lambda * r ^ 2) by ring]
  simp only [mul_pow, pow_mul]
  calc
    _ = ((-1 : ℂ) ^ thetaForwardExponent (5 * n) *
          (-1 : ℂ) ^ thetaBackwardExponent (5 * n)) *
        lambda ^ thetaBackwardExponent (5 * n) *
        (r ^ thetaForwardExponent (5 * n) * r ^ (2 * thetaBackwardExponent (5 * n))) := by
        ring
    _ = (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n) *
        lambda ^ (10 * thetaForwardExponent n + 15 * thetaBackwardExponent n) *
        r ^ (35 * thetaForwardExponent n + 40 * thetaBackwardExponent n) := by
        rw [← class0_lhs_sign, ← class0_lhs_lambda, ← class0_lhs_r]

/-- Sign powers on the right (class-0) side. -/
private lemma class0_rhs_sign (n : ℤ) :
    (-1 : ℂ) ^ thetaForwardExponent n *
      (-1 : ℂ) ^ thetaBackwardExponent n =
    (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n) := by
  rw [← pow_add]

/-- λ powers on the right (class-0) side. -/
private lemma class0_rhs_lambda (lambda : ℂ) (n : ℤ) :
    lambda ^ (10 * thetaForwardExponent n) *
      lambda ^ (15 * thetaBackwardExponent n) =
    lambda ^ (10 * thetaForwardExponent n + 15 * thetaBackwardExponent n) := by
  rw [← pow_add]

/-- r powers on the right (class-0) side. -/
private lemma class0_rhs_r (r : ℂ) (n : ℤ) :
    r ^ (35 * thetaForwardExponent n) * r ^ (40 * thetaBackwardExponent n) =
    r ^ (35 * thetaForwardExponent n + 40 * thetaBackwardExponent n) := by
  rw [← pow_add]

/-- RHS placement: the right side of `class0_T` reduces to `class0_CN`. -/
private theorem class0_T_rhs_eq (lambda r : ℂ) (n : ℤ) :
    ramanujanThetaTerm (-(lambda ^ 10 * r ^ 35)) (-(lambda ^ 15 * r ^ 40)) n =
      class0_CN lambda r n := by
  unfold class0_CN
  rw [ramanujanThetaTerm]
  rw [show (-(lambda ^ 10 * r ^ 35) : ℂ) = (-1 : ℂ) * (lambda ^ 10 * r ^ 35) by ring]
  rw [show (-(lambda ^ 15 * r ^ 40) : ℂ) = (-1 : ℂ) * (lambda ^ 15 * r ^ 40) by ring]
  simp only [mul_pow]
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
  calc
    _ = ((-1 : ℂ) ^ thetaForwardExponent n *
          (lambda ^ (10 * thetaForwardExponent n) *
            r ^ (35 * thetaForwardExponent n))) *
        ((-1 : ℂ) ^ thetaBackwardExponent n *
          (lambda ^ (15 * thetaBackwardExponent n) *
            r ^ (40 * thetaBackwardExponent n))) := by
        ring
    _ = ((-1 : ℂ) ^ thetaForwardExponent n *
          (-1 : ℂ) ^ thetaBackwardExponent n) *
        (lambda ^ (10 * thetaForwardExponent n) *
          lambda ^ (15 * thetaBackwardExponent n)) *
        (r ^ (35 * thetaForwardExponent n) * r ^ (40 * thetaBackwardExponent n)) := by
        ring
    _ = (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n) *
        lambda ^ (10 * thetaForwardExponent n + 15 * thetaBackwardExponent n) *
        r ^ (35 * thetaForwardExponent n + 40 * thetaBackwardExponent n) := by
        rw [← class0_rhs_sign, ← class0_rhs_lambda, ← class0_rhs_r]

/-- Termwise class-0 dissection identity. -/
theorem class0_T (lambda r : ℂ) (n : ℤ) :
    ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n) =
      ramanujanThetaTerm (-(lambda ^ 10 * r ^ 35)) (-(lambda ^ 15 * r ^ 40)) n := by
  exact (class0_T_lhs_eq lambda r n).trans (class0_T_rhs_eq lambda r n).symm

/-! ## Termwise class-2 dissection (`m = 5n + 2`) -/

/-- The canonical monomial both sides of the class-2 termwise identity reduce
to. -/
def class2_CN (lambda r : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n)
    * lambda ^ (1 + 20 * thetaForwardExponent n + 5 * thetaBackwardExponent n)
    * r ^ (5 + 65 * thetaForwardExponent n + 10 * thetaBackwardExponent n)

/-- Sign powers on the left (class-2) side. -/
private lemma class2_lhs_sign (n : ℤ) :
    (-1 : ℂ) ^ thetaForwardExponent (5 * n + 2) *
      (-1 : ℂ) ^ thetaBackwardExponent (5 * n + 2) =
    (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n) := by
  rw [← pow_add, class2_sign_nat]

/-- λ powers on the left (class-2) side. -/
private lemma class2_lhs_lambda (lambda : ℂ) (n : ℤ) :
    lambda ^ thetaBackwardExponent (5 * n + 2) =
    lambda ^ (1 + 20 * thetaForwardExponent n + 5 * thetaBackwardExponent n) := by
  rw [class2_exp_lambda_nat]

/-- r powers on the left (class-2) side. -/
private lemma class2_lhs_r (r : ℂ) (n : ℤ) :
    r ^ thetaForwardExponent (5 * n + 2) * r ^ (2 * thetaBackwardExponent (5 * n + 2)) =
    r ^ (5 + 65 * thetaForwardExponent n + 10 * thetaBackwardExponent n) := by
  rw [← pow_add, class2_exp_r_nat]

/-- LHS placement: the left side of `class2_T` reduces to `class2_CN`. -/
private theorem class2_T_lhs_eq (lambda r : ℂ) (n : ℤ) :
    ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n + 2) =
      class2_CN lambda r n := by
  unfold class2_CN
  rw [ramanujanThetaTerm]
  rw [show (-r : ℂ) = (-1 : ℂ) * r by ring]
  rw [show (-(lambda * r ^ 2) : ℂ) = (-1 : ℂ) * (lambda * r ^ 2) by ring]
  simp only [mul_pow, pow_mul]
  calc
    _ = ((-1 : ℂ) ^ thetaForwardExponent (5 * n + 2) *
          (-1 : ℂ) ^ thetaBackwardExponent (5 * n + 2)) *
        lambda ^ thetaBackwardExponent (5 * n + 2) *
        (r ^ thetaForwardExponent (5 * n + 2) * r ^ (2 * thetaBackwardExponent (5 * n + 2))) := by
        ring
    _ = (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n) *
        lambda ^ (1 + 20 * thetaForwardExponent n + 5 * thetaBackwardExponent n) *
        r ^ (5 + 65 * thetaForwardExponent n + 10 * thetaBackwardExponent n) := by
        rw [← class2_lhs_sign, ← class2_lhs_lambda, ← class2_lhs_r]

/-- RHS placement: the right side of `class2_T` reduces to `class2_CN`. -/
private theorem class2_T_rhs_eq (lambda r : ℂ) (n : ℤ) :
    (lambda * r ^ 5) * ramanujanThetaTerm (-(lambda ^ 20 * r ^ 65))
        (-(lambda ^ 5 * r ^ 10)) n =
      class2_CN lambda r n := by
  unfold class2_CN
  rw [ramanujanThetaTerm]
  rw [show (-(lambda ^ 20 * r ^ 65) : ℂ) = (-1 : ℂ) * (lambda ^ 20 * r ^ 65) by ring]
  rw [show (-(lambda ^ 5 * r ^ 10) : ℂ) = (-1 : ℂ) * (lambda ^ 5 * r ^ 10) by ring]
  simp only [mul_pow]
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
  calc
    _ = (lambda ^ 1 * r ^ 5) *
          ((-1 : ℂ) ^ thetaForwardExponent n *
            (lambda ^ (20 * thetaForwardExponent n) *
              r ^ (65 * thetaForwardExponent n))) *
          ((-1 : ℂ) ^ thetaBackwardExponent n *
            (lambda ^ (5 * thetaBackwardExponent n) *
              r ^ (10 * thetaBackwardExponent n))) := by
          ring
    _ = ((-1 : ℂ) ^ thetaForwardExponent n *
          (-1 : ℂ) ^ thetaBackwardExponent n) *
        (lambda ^ 1 * lambda ^ (20 * thetaForwardExponent n) *
          lambda ^ (5 * thetaBackwardExponent n)) *
        (r ^ 5 * r ^ (65 * thetaForwardExponent n) *
          r ^ (10 * thetaBackwardExponent n)) := by
        ring
    _ = (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n) *
        lambda ^ (1 + 20 * thetaForwardExponent n + 5 * thetaBackwardExponent n) *
        r ^ (5 + 65 * thetaForwardExponent n + 10 * thetaBackwardExponent n) := by
        simp only [pow_add]

/-- Termwise class-2 dissection identity. -/
theorem class2_T (lambda r : ℂ) (n : ℤ) :
    ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n + 2) =
      (lambda * r ^ 5) * ramanujanThetaTerm (-(lambda ^ 20 * r ^ 65))
        (-(lambda ^ 5 * r ^ 10)) n := by
  exact (class2_T_lhs_eq lambda r n).trans (class2_T_rhs_eq lambda r n).symm

/-! ## Termwise class-3 dissection (`m = 5n - 2`) -/

/-- The canonical monomial both sides of the class-3 termwise identity reduce
to. -/
def class3_CN (lambda r : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n)
    * lambda ^ (3 + 25 * thetaBackwardExponent n)
    * r ^ (7 + 5 * thetaForwardExponent n + 70 * thetaBackwardExponent n)

/-- Sign powers on the left (class-3) side. -/
private lemma class3_lhs_sign (n : ℤ) :
    (-1 : ℂ) ^ thetaForwardExponent (5 * n - 2) *
      (-1 : ℂ) ^ thetaBackwardExponent (5 * n - 2) =
    (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n) := by
  rw [← pow_add, class3_sign_nat]

/-- λ powers on the left (class-3) side. -/
private lemma class3_lhs_lambda (lambda : ℂ) (n : ℤ) :
    lambda ^ thetaBackwardExponent (5 * n - 2) =
    lambda ^ (3 + 25 * thetaBackwardExponent n) := by
  rw [class3_exp_lambda_nat]

/-- r powers on the left (class-3) side. -/
private lemma class3_lhs_r (r : ℂ) (n : ℤ) :
    r ^ thetaForwardExponent (5 * n - 2) * r ^ (2 * thetaBackwardExponent (5 * n - 2)) =
    r ^ (7 + 5 * thetaForwardExponent n + 70 * thetaBackwardExponent n) := by
  rw [← pow_add, class3_exp_r_nat]

/-- LHS placement: the left side of `class3_T` reduces to `class3_CN`. -/
private theorem class3_T_lhs_eq (lambda r : ℂ) (n : ℤ) :
    ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n - 2) =
      class3_CN lambda r n := by
  unfold class3_CN
  rw [ramanujanThetaTerm]
  rw [show (-r : ℂ) = (-1 : ℂ) * r by ring]
  rw [show (-(lambda * r ^ 2) : ℂ) = (-1 : ℂ) * (lambda * r ^ 2) by ring]
  simp only [mul_pow, pow_mul]
  calc
    _ = ((-1 : ℂ) ^ thetaForwardExponent (5 * n - 2) *
          (-1 : ℂ) ^ thetaBackwardExponent (5 * n - 2)) *
        lambda ^ thetaBackwardExponent (5 * n - 2) *
        (r ^ thetaForwardExponent (5 * n - 2) * r ^ (2 * thetaBackwardExponent (5 * n - 2))) := by
        ring
    _ = (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n) *
        lambda ^ (3 + 25 * thetaBackwardExponent n) *
        r ^ (7 + 5 * thetaForwardExponent n + 70 * thetaBackwardExponent n) := by
        rw [← class3_lhs_sign, ← class3_lhs_lambda, ← class3_lhs_r]

/-- RHS placement: the right side of `class3_T` reduces to `class3_CN`. -/
private theorem class3_T_rhs_eq (lambda r : ℂ) (n : ℤ) :
    (lambda ^ 3 * r ^ 7) * ramanujanThetaTerm (-(r ^ 5))
        (-(lambda ^ 25 * r ^ 70)) n =
      class3_CN lambda r n := by
  unfold class3_CN
  rw [ramanujanThetaTerm]
  rw [show (-(r ^ 5) : ℂ) = (-1 : ℂ) * (r ^ 5) by ring]
  rw [show (-(lambda ^ 25 * r ^ 70) : ℂ) = (-1 : ℂ) * (lambda ^ 25 * r ^ 70) by ring]
  simp only [mul_pow]
  rw [← pow_mul, ← pow_mul]
  calc
    _ = (lambda ^ 3 * r ^ 7) *
          ((-1 : ℂ) ^ thetaForwardExponent n * r ^ (5 * thetaForwardExponent n)) *
          ((-1 : ℂ) ^ thetaBackwardExponent n *
            (lambda ^ (25 * thetaBackwardExponent n) *
              r ^ (70 * thetaBackwardExponent n))) := by
          ring
    _ = ((-1 : ℂ) ^ thetaForwardExponent n *
          (-1 : ℂ) ^ thetaBackwardExponent n) *
        (lambda ^ 3 * lambda ^ (25 * thetaBackwardExponent n)) *
        (r ^ 7 * r ^ (5 * thetaForwardExponent n) *
          r ^ (70 * thetaBackwardExponent n)) := by
        ring
    _ = (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n) *
        lambda ^ (3 + 25 * thetaBackwardExponent n) *
        r ^ (7 + 5 * thetaForwardExponent n + 70 * thetaBackwardExponent n) := by
        simp only [pow_add]

/-- Termwise class-3 dissection identity. -/
theorem class3_T (lambda r : ℂ) (n : ℤ) :
    ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n - 2) =
      (lambda ^ 3 * r ^ 7) * ramanujanThetaTerm (-(r ^ 5))
        (-(lambda ^ 25 * r ^ 70)) n := by
  exact (class3_T_lhs_eq lambda r n).trans (class3_T_rhs_eq lambda r n).symm

/-! ## Termwise class-4 dissection (`m = 5n - 1`) -/

/-- Sign match for the class-4 term: the two `(-1)`-powers from the shifted
index (`Tf(5n-1)+Tb(5n-1)`, odd difference) equal `1+Tf(n)+Tb(n)`, absorbing
the prefactor `-` of `-λr²`. -/
private lemma class4_sign_match (n : ℤ) :
    (-1 : ℂ) ^ (thetaForwardExponent (5 * n - 1) + thetaBackwardExponent (5 * n - 1)) =
      (-1 : ℂ) ^ (1 + thetaForwardExponent n + thetaBackwardExponent n) := by
  rw [class4_sign_nat]
  rw [show 1 + thetaForwardExponent n + thetaBackwardExponent n =
      (thetaForwardExponent n + thetaBackwardExponent n) + 1 by omega]
  conv_rhs => rw [pow_add]
  rw [pow_one]
  rw [mul_comm, neg_mul, one_mul]

/-- The canonical monomial both sides of the class-4 termwise identity reduce
to. -/
def class4_CN (lambda r : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ (1 + thetaForwardExponent n + thetaBackwardExponent n)
    * lambda ^ (1 + 5 * thetaForwardExponent n + 20 * thetaBackwardExponent n)
    * r ^ (2 + 20 * thetaForwardExponent n + 55 * thetaBackwardExponent n)

/-- Sign powers on the left (class-4) side. -/
private lemma class4_lhs_sign (n : ℤ) :
    (-1 : ℂ) ^ thetaForwardExponent (5 * n - 1) *
      (-1 : ℂ) ^ thetaBackwardExponent (5 * n - 1) =
    (-1 : ℂ) ^ (1 + thetaForwardExponent n + thetaBackwardExponent n) := by
  rw [← pow_add]
  exact class4_sign_match n

/-- λ powers on the left (class-4) side. -/
private lemma class4_lhs_lambda (lambda : ℂ) (n : ℤ) :
    lambda ^ thetaBackwardExponent (5 * n - 1) =
    lambda ^ (1 + 5 * thetaForwardExponent n + 20 * thetaBackwardExponent n) := by
  rw [class4_exp_lambda_nat]

/-- r powers on the left (class-4) side. -/
private lemma class4_lhs_r (r : ℂ) (n : ℤ) :
    r ^ thetaForwardExponent (5 * n - 1) * r ^ (2 * thetaBackwardExponent (5 * n - 1)) =
    r ^ (2 + 20 * thetaForwardExponent n + 55 * thetaBackwardExponent n) := by
  rw [← pow_add, class4_exp_r_nat]

/-- LHS placement: the left side of `class4_T` reduces to `class4_CN`. -/
private theorem class4_T_lhs_eq (lambda r : ℂ) (n : ℤ) :
    ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n - 1) =
      class4_CN lambda r n := by
  unfold class4_CN
  rw [ramanujanThetaTerm]
  rw [show (-r : ℂ) = (-1 : ℂ) * r by ring]
  rw [show (-(lambda * r ^ 2) : ℂ) = (-1 : ℂ) * (lambda * r ^ 2) by ring]
  simp only [mul_pow, pow_mul]
  calc
    _ = ((-1 : ℂ) ^ thetaForwardExponent (5 * n - 1) *
          (-1 : ℂ) ^ thetaBackwardExponent (5 * n - 1)) *
        lambda ^ thetaBackwardExponent (5 * n - 1) *
        (r ^ thetaForwardExponent (5 * n - 1) * r ^ (2 * thetaBackwardExponent (5 * n - 1))) := by
        ring
    _ = (-1 : ℂ) ^ (1 + thetaForwardExponent n + thetaBackwardExponent n) *
        lambda ^ (1 + 5 * thetaForwardExponent n + 20 * thetaBackwardExponent n) *
        r ^ (2 + 20 * thetaForwardExponent n + 55 * thetaBackwardExponent n) := by
        rw [← class4_lhs_sign, ← class4_lhs_lambda, ← class4_lhs_r]

/-- RHS placement: the right side of `class4_T` reduces to `class4_CN`. -/
private theorem class4_T_rhs_eq (lambda r : ℂ) (n : ℤ) :
    (-(lambda * r ^ 2)) * ramanujanThetaTerm (-(lambda ^ 5 * r ^ 20))
        (-(lambda ^ 20 * r ^ 55)) n =
      class4_CN lambda r n := by
  unfold class4_CN
  rw [ramanujanThetaTerm]
  rw [show (-(lambda * r ^ 2) : ℂ) = (-1 : ℂ) * (lambda * r ^ 2) by ring]
  rw [show (-(lambda ^ 5 * r ^ 20) : ℂ) = (-1 : ℂ) * (lambda ^ 5 * r ^ 20) by ring]
  rw [show (-(lambda ^ 20 * r ^ 55) : ℂ) = (-1 : ℂ) * (lambda ^ 20 * r ^ 55) by ring]
  simp only [mul_pow]
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
  calc
    _ = (-1 : ℂ) * (lambda ^ 1 * r ^ 2) *
          ((-1 : ℂ) ^ thetaForwardExponent n *
            (lambda ^ (5 * thetaForwardExponent n) *
              r ^ (20 * thetaForwardExponent n))) *
          ((-1 : ℂ) ^ thetaBackwardExponent n *
            (lambda ^ (20 * thetaBackwardExponent n) *
              r ^ (55 * thetaBackwardExponent n))) := by
          ring
    _ = ((-1 : ℂ) ^ 1 * (-1 : ℂ) ^ thetaForwardExponent n *
          (-1 : ℂ) ^ thetaBackwardExponent n) *
        (lambda ^ 1 * lambda ^ (5 * thetaForwardExponent n) *
          lambda ^ (20 * thetaBackwardExponent n)) *
        (r ^ 2 * r ^ (20 * thetaForwardExponent n) *
          r ^ (55 * thetaBackwardExponent n)) := by
        ring
    _ = (-1 : ℂ) ^ (1 + thetaForwardExponent n + thetaBackwardExponent n) *
        lambda ^ (1 + 5 * thetaForwardExponent n + 20 * thetaBackwardExponent n) *
        r ^ (2 + 20 * thetaForwardExponent n + 55 * thetaBackwardExponent n) := by
        simp only [pow_add]

/-- Termwise class-4 dissection identity. -/
theorem class4_T (lambda r : ℂ) (n : ℤ) :
    ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n - 1) =
      (-(lambda * r ^ 2)) * ramanujanThetaTerm (-(lambda ^ 5 * r ^ 20))
        (-(lambda ^ 20 * r ^ 55)) n := by
  exact (class4_T_lhs_eq lambda r n).trans (class4_T_rhs_eq lambda r n).symm

end Entry_1_2_2_Probe

end RNotes

end


