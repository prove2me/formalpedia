-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.corollary_1_2_1_p01
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T19:04:52.390976+00:00
-- url     : https://prove2.me/submissions/decc237a-379c-4870-ac8f-289b4b3dd779

import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_ce.hex_02.Def_RNotes_PartI_Chapter01_Entry_1_3_1_Products
import Definitions.hex_91.hex_13.Def_RNotes_Upstream_RogersRamanujan
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_1_2_1_p01`

Title: Theta product at residues modulo five.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Corollary 1.2.1, p. 13, unnumbered.
Follows from: only in part, from `RNotes.PartI.Chapter01.Entry_1_3_1_Products.theta_residue_product`. No rnote theorem states f(-q,-q^4)f(-q^2,-q^3)=e(q)e(q^5). theta_residue_product (i+j=5, used at (1,4) and (2,3)) gives each factor as residueProduct q i * residueProduct q j * eulerFunction (q^5), and RNotes.Upstream.qPochhammerInfinity_self_eq_modFiveProducts (module RNotes.Upstream.RogersRamanujan) gives (q;q)_inf as the product of the five mod-5 products, so the
node follows in a few lines from these two; confidence medium that this is the intended route, high that the final identity is not itself a declaration. Both modules have no sorry.
Difference: the rnote theorem is the single-factor product formula `ramanujanTheta (-(q^i)) (-(q^j)) = residueProduct q i * residueProduct q j * eulerFunction (q^5)` for i+j=5; the node's product of two theta values equal to `eulerF q * eulerF (q^5)` needs the two instances multiplied and regrouped with `qPochhammerInfinity_self_eq_modFiveProducts` (stated with `modFiveProduct q k`, equal to `qPochhammerInfinity (q^k) (q^5)` by `modFiveProduct_eq_qPochhammer`)
Difference: platform `ramanujanTheta` and `eulerF` (= `qPochInf q q`) versus rnote `RNotes.ramanujanTheta` and `RNotes.eulerFunction` (= `qPochhammerInfinity q q`); same bilateral series and same product after unfolding
Difference: the first theta factor needs `-q = -(q^1)` to match rnote's `-(q^i)` form, as in `U_eq_theta_ratio`
Difference: same domain `‖q‖ < 1`
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    ((ramanujanTheta ((-q)) ((-(q ^ 4)))) * (ramanujanTheta ((-(q ^ 2))) ((-(q ^ 3))))) = ((eulerF (q)) * (eulerF ((q ^ 5)))) := by
  change RNotes.ramanujanTheta (-q) (-(q ^ 4)) *
      RNotes.ramanujanTheta (-(q ^ 2)) (-(q ^ 3)) =
    RNotes.eulerFunction q * RNotes.eulerFunction (q ^ 5)
  have h14 : RNotes.ramanujanTheta (-q) (-(q ^ 4)) =
      RNotes.PartI.Chapter01.Entry_1_3_1_Products.residueProduct q 1 *
        RNotes.PartI.Chapter01.Entry_1_3_1_Products.residueProduct q 4 *
          RNotes.eulerFunction (q ^ 5) := by
    simpa only [pow_one] using
      RNotes.PartI.Chapter01.Entry_1_3_1_Products.theta_residue_product
        q hq 1 4 (by norm_num) (by norm_num) (by norm_num)
  have h23 :=
    RNotes.PartI.Chapter01.Entry_1_3_1_Products.theta_residue_product
      q hq 2 3 (by norm_num) (by norm_num) (by norm_num)
  have hprod : RNotes.eulerFunction q =
      RNotes.PartI.Chapter01.Entry_1_3_1_Products.residueProduct q 1 *
        RNotes.PartI.Chapter01.Entry_1_3_1_Products.residueProduct q 2 *
        RNotes.PartI.Chapter01.Entry_1_3_1_Products.residueProduct q 3 *
        RNotes.PartI.Chapter01.Entry_1_3_1_Products.residueProduct q 4 *
          RNotes.eulerFunction (q ^ 5) := by
    simpa only [RNotes.eulerFunction,
      RNotes.PartI.Chapter01.Entry_1_3_1_Products.residueProduct,
      RNotes.Upstream.modFiveProduct_eq_qPochhammer] using
      RNotes.Upstream.qPochhammerInfinity_self_eq_modFiveProducts q hq
  rw [h14, h23, hprod]
  ring
