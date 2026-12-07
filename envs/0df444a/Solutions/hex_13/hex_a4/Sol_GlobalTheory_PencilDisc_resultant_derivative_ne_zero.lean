-- Prove2me | solution 1 for GlobalTheory.PencilDisc.resultant_derivative_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T19:04:55.125938+00:00
-- url     : https://prove2.me/submissions/2899b078-47b3-4351-a3d0-0be6c141840f

import Mathlib
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_61.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FramedLatticeZeroCycleHeight
import Definitions.hex_18.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapLine
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PencilLinePolynomialNatDegreeLeAndCoeffStatement
import Definitions.hex_f2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreePencilLineDiscriminantLeStatement
import Definitions.hex_c7.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotSquareLinearFactorOfPencilLineDiscriminantNeZStatement
import Definitions.hex_ac.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreduciblePencilLinePolynomialGenericLineStatement
import Definitions.hex_dd.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResultantDerivativeNeZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_8d.hex_eb.Thm_GlobalTheory_PencilDiscDeg_CoeffDeg_derivative
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HSCore GlobalTheory.HSChoice
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.PencilDisc
namespace GlobalTheory.PencilDisc
theorem _root_.solution : ∀ (σ F : Type) [Fintype σ] [Field F] [CharZero F] (p : Polynomial (MvPolynomial σ F)) (δ : ℕ), 1 ≤ δ → p.natDegree = δ → Irreducible p → Polynomial.resultant p (Polynomial.derivative p) δ (δ - 1) ≠ 0 := by
  intro σ F _ _ _ p δ hδ hp hirr
  let K := FractionRing (MvPolynomial σ F)
  have hinj : Function.Injective (algebraMap (MvPolynomial σ F) K) := IsFractionRing.injective _ _
  haveI : CharZero K := charZero_of_injective_algebraMap hinj
  have hprim : p.IsPrimitive := hirr.isPrimitive (by omega)
  have h1 : Irreducible (p.map (algebraMap _ K)) := hprim.irreducible_iff_irreducible_map_fraction_map.1 hirr
  have h2 := Polynomial.resultant_ne_zero _ _ h1.separable
  rw [Polynomial.natDegree_derivative, Polynomial.natDegree_map_eq_of_injective hinj, hp, Polynomial.derivative_map,
    Polynomial.resultant_map_map] at h2
  intro h
  exact h2 (by rw [h, map_zero])
end GlobalTheory.PencilDisc
