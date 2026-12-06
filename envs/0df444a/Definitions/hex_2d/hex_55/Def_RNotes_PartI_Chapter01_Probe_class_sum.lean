-- Prove2me | Definitions.hex_2d.hex_55.Def_RNotes_PartI_Chapter01_Probe_class_sum
-- name    : RNotes_PartI_Chapter01_Probe_class_sum
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:31:35.708772+00:00
-- url     : https://prove2.me/theorems/2d558f1e-0955-5313-afff-b4453d4bc38a
-- title:
--   Lost Notebook formalization support module PartI.Chapter01.Probe_class_sum
-- statement:
--   Support module `RNotes.PartI.Chapter01.Probe_class_sum` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 8 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter01.Probe_class_sum of the rnote repository at 163a232e.

import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Definitions.hex_64.hex_89.Def_RNotes_Foundation_RamanujanThetaDissection
import Definitions.hex_95.hex_e7.Def_RNotes_PartI_Chapter01_Entry_1_2_2_Dissection
import Definitions.hex_06.hex_5b.Def_RNotes_PartI_Chapter01_Probe_class1
import Definitions.hex_0a.hex_87.Def_RNotes_PartI_Chapter01_Probe_class_terms
import Definitions.hex_70.hex_0e.Def_RNotes_PartI_Chapter01_Probe_split

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
Probe: summed mod-5 dissection of `T(λ,r) = f(-r,-λr²)`.

Applying `tsum_split_mod5` to the term series of `T` and reindexing each
residue class by the verified termwise factorizations (`class0_T` … `class4_T`)
yields the five-class dissection of `T`.  This file proves each class sum and
then assembles the summed identity needed for `firstCleared`:

```text
T = R0 + R1 + R2 + R3 + R4
R0 = f(-λ^10 r^35,-λ^15 r^40)
R1 = -r·A(λ,r^5)          (after f(a,b)=f(b,a) symmetry)
R2 = λr^5·f(-λ^5 r^10,-λ^20 r^65)
R3 = λ^3 r^7·f(-r^5,-λ^25 r^70)
R4 = -λr^2·f(-λ^5 r^20,-λ^20 r^55)
```

so that `NP(λ,r^5) - r^2 NQ(λ,r^5) = r A(λ,r^5) + T(λ,r)`.
-/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace RNotes

namespace Entry_1_2_2_Probe

/-- The `m`-th term of `T(λ,r)`. -/
def Tterm (lambda r : ℂ) (m : ℤ) : ℂ :=
  ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) m

/-- Class-0 residue sum: `Σ' m≡0 (mod 5) Tterm m` reindexed as `Σ' n Tterm(5n)`. -/
theorem class0_sum (lambda r : ℂ) (hs : Summable (Tterm lambda r)) :
    (∑' n : ℤ, Tterm lambda r (5 * n + 0)) =
      ramanujanTheta (-(lambda ^ 10 * r ^ 35)) (-(lambda ^ 15 * r ^ 40)) := by
  unfold Tterm
  rw [ramanujanTheta]
  refine tsum_congr ?_
  intro n
  simpa using class0_T lambda r n

/-- Class-2 residue sum. -/
theorem class2_sum (lambda r : ℂ) (hs : Summable (Tterm lambda r)) :
    (∑' n : ℤ, Tterm lambda r (5 * n + 2)) =
      (lambda * r ^ 5) * ramanujanTheta (-(lambda ^ 20 * r ^ 65))
        (-(lambda ^ 5 * r ^ 10)) := by
  unfold Tterm
  rw [ramanujanTheta]
  rw [← tsum_mul_left]
  refine tsum_congr ?_
  intro n
  exact class2_T lambda r n

/-- Class-1 residue sum: `Σ' n Tterm(5n+1) = -r·f(-λ^15 r^50,-λ^10 r^25)`. -/
theorem class1_sum (lambda r : ℂ) (hs : Summable (Tterm lambda r)) :
    (∑' n : ℤ, Tterm lambda r (5 * n + 1)) =
      (-r : ℂ) * ramanujanTheta (-(lambda ^ 15 * r ^ 50))
        (-(lambda ^ 10 * r ^ 25)) := by
  unfold Tterm
  rw [ramanujanTheta]
  rw [← tsum_mul_left]
  refine tsum_congr ?_
  intro n
  exact class1_T lambda r n

/-- Class-3 residue sum: reindex `5n+3 = 5(n+1)-2` then apply `class3_T`. -/
theorem class3_sum (lambda r : ℂ) (hs : Summable (Tterm lambda r)) :
    (∑' n : ℤ, Tterm lambda r (5 * n + 3)) =
      (lambda ^ 3 * r ^ 7) * ramanujanTheta (-(r ^ 5)) (-(lambda ^ 25 * r ^ 70)) := by
  have hreindex :
      (∑' n : ℤ, Tterm lambda r (5 * n + 3)) =
        (∑' n : ℤ, Tterm lambda r (5 * n - 2)) := by
    calc
      (∑' n : ℤ, Tterm lambda r (5 * n + 3))
          = ∑' n : ℤ, Tterm lambda r (5 * (n + 1) - 2) := by
              refine tsum_congr ?_
              intro n
              congr 1
              ring
      _ = ∑' n : ℤ, Tterm lambda r (5 * n - 2) := by
              apply (Equiv.addRight (1 : ℤ)).tsum_eq (fun k : ℤ =>
                Tterm lambda r (5 * k - 2))
  rw [hreindex]
  unfold Tterm
  rw [ramanujanTheta]
  rw [← tsum_mul_left]
  refine tsum_congr ?_
  intro n
  exact class3_T lambda r n

/-- Class-4 residue sum: reindex `5n+4 = 5(n+1)-1` then apply `class4_T`. -/
theorem class4_sum (lambda r : ℂ) (hs : Summable (Tterm lambda r)) :
    (∑' n : ℤ, Tterm lambda r (5 * n + 4)) =
      (-(lambda * r ^ 2)) * ramanujanTheta (-(lambda ^ 5 * r ^ 20))
        (-(lambda ^ 20 * r ^ 55)) := by
  have hreindex :
      (∑' n : ℤ, Tterm lambda r (5 * n + 4)) =
        (∑' n : ℤ, Tterm lambda r (5 * n - 1)) := by
    calc
      (∑' n : ℤ, Tterm lambda r (5 * n + 4))
          = ∑' n : ℤ, Tterm lambda r (5 * (n + 1) - 1) := by
              refine tsum_congr ?_
              intro n
              congr 1
              ring
      _ = ∑' n : ℤ, Tterm lambda r (5 * n - 1) := by
              apply (Equiv.addRight (1 : ℤ)).tsum_eq (fun k : ℤ =>
                Tterm lambda r (5 * k - 1))
  rw [hreindex]
  unfold Tterm
  rw [ramanujanTheta]
  rw [← tsum_mul_left]
  refine tsum_congr ?_
  intro n
  exact class4_T lambda r n

/-- `f(a,b) = f(b,a)` symmetry of the bilateral theta function: the reindexing
`n ↦ -n` exchanges the two parameters. -/
theorem ramanujanTheta_swap (a b : ℂ) :
    ramanujanTheta a b = ramanujanTheta b a := by
  rw [ramanujanTheta, ramanujanTheta]
  calc
    (∑' n : ℤ, ramanujanThetaTerm a b n) =
        ∑' n : ℤ, ramanujanThetaTerm a b (-n) := by
      exact ((Equiv.neg ℤ).tsum_eq (ramanujanThetaTerm a b)).symm
    _ = ∑' n : ℤ, ramanujanThetaTerm b a n := by
      exact tsum_congr fun n => ramanujanThetaTerm_swap_neg a b n

/-- The mod-5 dissection of `T(λ,r) = f(-r,-λr²)` into five theta pieces used
by the cleared (1.2.1):

```text
T = P0 + P2 + Q2 + Q1 + (-r)·A(λ,r^5)
```
where the class-1 residue sum `-r·f(-λ^15r^50,-λ^10r^25)` becomes
`-r·A(λ,r^5)` after the `f(a,b)=f(b,a)` symmetry, and the class-2 residue sum
`λr⁵·f(-λ^20r^65,-λ^5r^10)` becomes the symmetrized `P2`. -/
theorem Tterm_dissection (lambda r : ℂ) (hsum : Summable (Tterm lambda r)) :
    ramanujanTheta (-r) (-(lambda * r ^ 2)) =
      ramanujanTheta (-(lambda ^ 10 * r ^ 35)) (-(lambda ^ 15 * r ^ 40)) +
        (lambda * r ^ 5) * ramanujanTheta (-(lambda ^ 5 * r ^ 10)) (-(lambda ^ 20 * r ^ 65)) +
        (lambda ^ 3 * r ^ 7) * ramanujanTheta (-(r ^ 5)) (-(lambda ^ 25 * r ^ 70)) +
        (-(lambda * r ^ 2)) * ramanujanTheta (-(lambda ^ 5 * r ^ 20)) (-(lambda ^ 20 * r ^ 55)) +
        (-r) * ramanujanTheta (-(lambda ^ 10 * r ^ 25)) (-(lambda ^ 15 * r ^ 50)) := by
  have hswap1 :
      (-r : ℂ) * ramanujanTheta (-(lambda ^ 15 * r ^ 50)) (-(lambda ^ 10 * r ^ 25)) =
        (-r : ℂ) * ramanujanTheta (-(lambda ^ 10 * r ^ 25)) (-(lambda ^ 15 * r ^ 50)) := by
    rw [ramanujanTheta_swap]
  have hswap2 :
      (lambda * r ^ 5) * ramanujanTheta (-(lambda ^ 20 * r ^ 65)) (-(lambda ^ 5 * r ^ 10)) =
        (lambda * r ^ 5) * ramanujanTheta (-(lambda ^ 5 * r ^ 10)) (-(lambda ^ 20 * r ^ 65)) := by
    rw [ramanujanTheta_swap]
  rw [ramanujanTheta]
  calc
    (∑' m : ℤ, ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) m)
        = (∑' n : ℤ, ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n + 0)) +
          (∑' n : ℤ, ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n + 1)) +
          (∑' n : ℤ, ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n + 2)) +
          (∑' n : ℤ, ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n + 3)) +
          (∑' n : ℤ, ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n + 4)) := by
      exact tsum_split_mod5 (ramanujanThetaTerm (-r) (-(lambda * r ^ 2))) hsum
    _ = ramanujanTheta (-(lambda ^ 10 * r ^ 35)) (-(lambda ^ 15 * r ^ 40)) +
        (lambda * r ^ 5) * ramanujanTheta (-(lambda ^ 5 * r ^ 10)) (-(lambda ^ 20 * r ^ 65)) +
        (lambda ^ 3 * r ^ 7) * ramanujanTheta (-(r ^ 5)) (-(lambda ^ 25 * r ^ 70)) +
        (-(lambda * r ^ 2)) * ramanujanTheta (-(lambda ^ 5 * r ^ 20)) (-(lambda ^ 20 * r ^ 55)) +
        (-r) * ramanujanTheta (-(lambda ^ 10 * r ^ 25)) (-(lambda ^ 15 * r ^ 50)) := by
      change (∑' n : ℤ, Tterm lambda r (5 * n + 0)) +
        (∑' n : ℤ, Tterm lambda r (5 * n + 1)) +
        (∑' n : ℤ, Tterm lambda r (5 * n + 2)) +
        (∑' n : ℤ, Tterm lambda r (5 * n + 3)) +
        (∑' n : ℤ, Tterm lambda r (5 * n + 4)) =
          ramanujanTheta (-(lambda ^ 10 * r ^ 35)) (-(lambda ^ 15 * r ^ 40)) +
        (lambda * r ^ 5) * ramanujanTheta (-(lambda ^ 5 * r ^ 10)) (-(lambda ^ 20 * r ^ 65)) +
        (lambda ^ 3 * r ^ 7) * ramanujanTheta (-(r ^ 5)) (-(lambda ^ 25 * r ^ 70)) +
        (-(lambda * r ^ 2)) * ramanujanTheta (-(lambda ^ 5 * r ^ 20)) (-(lambda ^ 20 * r ^ 55)) +
        (-r) * ramanujanTheta (-(lambda ^ 10 * r ^ 25)) (-(lambda ^ 15 * r ^ 50))
      rw [class0_sum lambda r hsum, class1_sum lambda r hsum, class2_sum lambda r hsum,
        class3_sum lambda r hsum, class4_sum lambda r hsum]
      rw [hswap1, hswap2]
      ring

end Entry_1_2_2_Probe

end RNotes


