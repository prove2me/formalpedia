-- Prove2me | solution 1 for GlobalTheory.ScaleSelfDual.cong_iff_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:06:43.448173+00:00
-- url     : https://prove2.me/submissions/2c895b76-9f5c-473e-8933-363d831ccadc

import Mathlib
import Definitions.hex_1a.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsCoreLat
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_aa.hex_82.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_EisRegularAtOfEisPoleLE
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_1a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodIdealZpowCompletionAdeleConjIff
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_1c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolarisationTwistLatticeSelfDualSameStabilisers
import Theorems.hex_94.hex_01.Thm_GlobalTheory_ScaleSelfDual_mem_iff_of_pass
import Theorems.hex_2f.hex_12.Thm_GlobalTheory_ScaleSelfDual_cong_of_char
import Theorems.hex_fd.hex_26.Thm_P2M_GlobalTheory_ScaleSelfDual_ideal_smul_pass__12d20edbe91a
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.SepRows GlobalTheory.CoreOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct nonZeroDivisors
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.ScaleSelfDual
open Matrix
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable {A : Type} [CommRing A] {ι : E →+* A} {Lc : Submodule (𝓞 E) (Fin n → E) → AddSubgroup (Fin n → A)}
  {𝔟 : FractionalIdeal (𝓞 E)⁰ E} {Λ M : Submodule (𝓞 E) (Fin n → E)}
namespace GlobalTheory.ScaleSelfDual
theorem _root_.solution (h𝔟 : 𝔟 ≠ 0) (hL : ScalarsPass ι Lc) (hA : ∀ a ∈ 𝔟, ∀ x ∈ Λ, a • x ∈ M)
    (hB : ∀ c ∈ 𝔟⁻¹, ∀ y ∈ M, c • y ∈ Λ) (𝔪 : Ideal (𝓞 E)) (g : Matrix (Fin n) (Fin n) A) :
    (∀ y ∈ Lc M, g *ᵥ y - y ∈ Lc (𝔪 • M)) ↔ (∀ y ∈ Lc Λ, g *ᵥ y - y ∈ Lc (𝔪 • Λ)) := by
  have hA' : ∀ a ∈ 𝔟, ∀ x ∈ 𝔪 • Λ, a • x ∈ 𝔪 • M := fun a ha => ideal_smul_pass' (hA a ha)
  have hB' : ∀ c ∈ 𝔟⁻¹, ∀ x ∈ 𝔪 • M, c • x ∈ 𝔪 • Λ := fun c hc => ideal_smul_pass' (hB c hc)
  constructor
  · exact cong_of_char (fun y => (mem_iff_of_pass hL (inv_mul_cancel₀ h𝔟) hB hA y).1)
      (fun y => (mem_iff_of_pass hL (inv_mul_cancel₀ h𝔟) hB' hA' y).2) g
  · exact cong_of_char (fun y => (mem_iff_of_pass hL (mul_inv_cancel₀ h𝔟) hA hB y).1)
      (fun y => (mem_iff_of_pass hL (mul_inv_cancel₀ h𝔟) hA' hB' y).2) g
end GlobalTheory.ScaleSelfDual
