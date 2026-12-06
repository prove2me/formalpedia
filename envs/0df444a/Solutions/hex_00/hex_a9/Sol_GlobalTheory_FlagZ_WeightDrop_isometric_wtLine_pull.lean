-- Prove2me | solution 1 for GlobalTheory.FlagZ.WeightDrop.isometric_wtLine_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:52:10.614961+00:00
-- url     : https://prove2.me/submissions/9dd04291-e34b-4bc4-9616-28d058adecd4

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_6d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFlagSmoothArithmetic
import Definitions.hex_3e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellVarietyDimensionCounts
import Definitions.hex_36.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricPullDetDual
import Theorems.hex_44.hex_48.Thm_GlobalTheory_FlagZ_WeightDrop_isometric_pull_detDual
import Theorems.hex_8a.hex_b2.Thm_GlobalTheory_FlagZ_WeightDrop_icls_wtLine
import Theorems.hex_60.hex_85.Thm_GlobalTheory_ArInt_icls_comb
import Theorems.hex_cc.hex_73.Thm_GlobalTheory_HermLB_icls_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.FlagZ GlobalTheory.ArInt Formalism.DegreeFormula GlobalTheory.HermLB
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.WeightDrop
variable {ι : Type} [Fintype ι] {N : ℕ}
open Classical
namespace GlobalTheory.FlagZ.WeightDrop
theorem _root_.solution (lam : ι → Fin N → ℤ) (x : ι × Fin (N + 1)) (hx : coef lam x = 0) :
    (wtLine lam).Isometric ((comb (detDual (fun y : {y // y ≠ x} => y.1.1) (fun y => y.1.2))
      fun y => coef lam y.1).pull (forget x) (toZ_ext _ _)) := by
  classical
  refine icls_eq_iff.1 ?_
  rw [icls_wtLine, icls_pull, icls_comb, map_sum, Fintype.sum_eq_add_sum_subtype_ne _ x, hx, zero_smul, zero_add]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_zsmul, ← icls_pull, icls_eq_iff.2 (isometric_pull_detDual x y)]
end GlobalTheory.FlagZ.WeightDrop
