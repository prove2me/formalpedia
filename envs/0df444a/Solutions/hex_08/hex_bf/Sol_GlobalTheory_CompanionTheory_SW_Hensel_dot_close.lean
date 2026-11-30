-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Hensel.dot_close
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:04:41.252556+00:00
-- url     : https://prove2.me/submissions/4dbd0f15-d784-4db1-a621-8bc12a1c1901

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_2e.hex_d6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalHaarQuadraticSubstitutionInvariantStatement
import Definitions.hex_d5.hex_a4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardLocalHaarPropertiesStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_17.hex_20.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_PrimitiveVectorQuadraticLevelMeasure
import Theorems.hex_2e.hex_da.Thm_GlobalTheory_CompanionTheory_SW_Hensel_v_le_of_close
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_CompanionTheory_SW_Hensel_mulVec_le
import Theorems.hex_7a.hex_84.Thm_GlobalTheory_CompanionTheory_SW_Hensel_mulVec_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Hensel
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.SW.Hensel
theorem _root_.solution {B : Matrix ι ι (Fv F v)} (hB : ∀ i j, Valued.v (B i j) ≤ 1)
    {x y : ι → Fv F v} (hy : ∀ i, Valued.v (y i) ≤ 1) (h : ∀ i, Valued.v (x i - y i) < 1) :
    Valued.v (x ⬝ᵥ (B *ᵥ x) - y ⬝ᵥ (B *ᵥ y)) < 1 := by
  have hx : ∀ i, Valued.v (x i) ≤ 1 := fun i => v_le_of_close (hy i) (h i)
  have e : x ⬝ᵥ (B *ᵥ x) - y ⬝ᵥ (B *ᵥ y) = (x - y) ⬝ᵥ (B *ᵥ x) + y ⬝ᵥ (B *ᵥ (x - y)) := by
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]; ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ ?_
  · refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (mulVec_le hB hx j)) (h j)
  · refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (hy j)) (mulVec_lt hB (x := x - y) h j)
end GlobalTheory.CompanionTheory.SW.Hensel
