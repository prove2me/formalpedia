-- Prove2me | solution 1 for GlobalTheory.T.arithmetic_variety_generic_fibre_projective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T01:12:52.701178+00:00
-- url     : https://prove2.me/submissions/6ec8aa01-02cd-4787-9c0a-6b18eaf13f67

import Mathlib
import Definitions.hex_6e.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ArithmeticVarietyGenericFibreProjective
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_e6.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ArithmeticVarietyGenericFibreProjectiveStatement
import Theorems.hex_0f.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_PB_varieties_over_rat_arith_contract


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (n : ℕ), (∀ V : Ideal (MRingOver ℚ ι), Nonempty K → IsProjVarF V n → IsArithVar (V.comap (MvPolynomial.map (Int.castRingHom ℚ))) (n + 1) ∧ (V.comap (MvPolynomial.map (Int.castRingHom ℚ))).map (MvPolynomial.map (Int.castRingHom ℚ)) = V) ∧ ∀ P : Ideal (MRing ι), IsArithVar P (n + 1) → IsProjVarF (P.map (MvPolynomial.map (Int.castRingHom ℚ))) n ∧ (P.map (MvPolynomial.map (Int.castRingHom ℚ))).comap (MvPolynomial.map (Int.castRingHom ℚ)) = P := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.varieties_over_rat_arith_contract | exact GlobalTheory.CompanionTheory.Ar.PB.varieties_over_rat_arith_contract | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.varieties_over_rat_arith_contract <;> assumption)
end _root_.GlobalTheory.T
