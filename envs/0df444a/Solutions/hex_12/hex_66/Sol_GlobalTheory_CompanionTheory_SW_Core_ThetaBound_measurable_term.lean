-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Core.ThetaBound.measurable_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:02:16.982372+00:00
-- url     : https://prove2.me/submissions/6c8550d5-0157-47af-ab20-32b0dcfc9ead

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_e9.hex_90.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GaussianSumOfCounting
import Definitions.hex_b2.hex_bb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaAverageExpectedCount
import Theorems.hex_42.hex_83.Thm_GlobalTheory_CompanionTheory_SW_Core_ThetaBound_measurable_fin
import Theorems.hex_74.hex_97.Thm_GlobalTheory_CompanionTheory_SW_Core_ThetaBound_measurable_inf
import Theorems.hex_bd.hex_30.Thm_GlobalTheory_CompanionTheory_SW_Core_ThetaBound_continuous_gauss
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_9c.hex_0d.Thm_GlobalTheory_T_mem_Oh_iff_and_nat_mul_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.ThetaBound
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.SW.Core.ThetaBound
theorem _root_.solution {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace (A F)] [BorelSpace (A F)]
    (B : Matrix ι ι F) (ρ : InfinitePlace F → (F →+* ℝ)) (P : InfinitePlace F → Matrix ι ι ℝ)
    {gf : Ω → Matrix ι ι (A F)} {gi : Ω → InfinitePlace F → Matrix ι ι ℝ}
    (hf : ∀ i j, Measurable fun ω => gf ω i j) (hi : ∀ w i j, Measurable fun ω => gi ω w i j)
    {φ : (ι → A F) → ℂ} (hφ : SB φ) (τ : InfinitePlace F → ℂ) (x : ι → F) :
    Measurable fun ω => thTerm B ρ P (gf ω) (gi ω) φ τ x := by
  haveI : SecondCountableTopology (A F) := (GlobalTheory.T.mem_Oh_iff_and_nat_mul_properties F).2.1
  unfold thTerm
  exact (hφ.1.continuous.measurable.comp (measurable_fin hf x)).mul
    ((continuous_gauss B ρ P τ).measurable.comp (measurable_inf hi ρ x))
end GlobalTheory.CompanionTheory.SW.Core.ThetaBound
