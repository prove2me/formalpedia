-- Prove2me | solution 1 for CrystallineSemistableComparison.CyclicComplexMaps.cyc_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:32:58.190516+00:00
-- url     : https://prove2.me/submissions/43ef4b7a-c094-4671-9304-a0f20a4829e4

import Mathlib
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_62.hex_81.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_BocksteinLemmas
import Definitions.hex_7f.hex_85.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_ReductionLemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open CrystallineSemistableComparison CrystallineSemistableComparison.CyclicComplexMaps
open GlobalTheory.EtC
namespace CrystallineSemistableComparison.CyclicComplexMaps
theorem _root_.solution (Q q : ℕ) (hQ : Q ≠ 0) (h : q ∣ Q) :
    Polynomial.cyclotomic Q ℤ ∣ (Polynomial.cyclotomic q ℤ).comp (Polynomial.X ^ (Q / q)) := by
  have hq : q ≠ 0 := by
    rintro rfl
    exact hQ (Nat.eq_zero_of_zero_dvd h)
  have hμ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / Q)) Q := Complex.isPrimitiveRoot_exp Q hQ
  have hm0 : Q / q ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hQ) h) (Nat.pos_of_ne_zero hq)).ne'
  have hξ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / Q) ^ (Q / q)) q := by
    have := hμ.pow_of_dvd hm0 (Nat.div_dvd_of_dvd h)
    rwa [Nat.div_div_self h hQ] at this
  rw [Polynomial.cyclotomic_eq_minpoly hμ (Nat.pos_of_ne_zero hQ)]
  apply minpoly.isIntegrallyClosed_dvd (hμ.isIntegral (Nat.pos_of_ne_zero hQ))
  rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X,
    Polynomial.cyclotomic_eq_minpoly hξ (Nat.pos_of_ne_zero hq), minpoly.aeval]
end CrystallineSemistableComparison.CyclicComplexMaps
