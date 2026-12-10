-- Prove2me | Definitions.hex_1c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolarisationTwistLatticeSelfDualSameStabilisers
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolarisationTwistLatticeSelfDualSameStabilisers
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T16:37:03.315655+00:00
-- url     : https://prove2.me/theorems/1c6a93cc-341f-50a5-9c03-166d38ee7f27
-- title:
--   Polarisation Twist Lattice Self Dual Same Stabilisers
-- statement:
--   Definitions and structural lemmas for Polarisation Twist Lattice Self Dual Same Stabilisers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PolarisationTwistLatticeSelfDualSameStabilisers.lean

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
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
namespace GlobalTheory.ScaleSelfDual
open Matrix
section Gen
variable {E A : Type} [Field E] [NumberField E] [CommRing A] (ι : E →+* A) {n : ℕ}
  (Lc : Submodule (𝓞 E) (Fin n → E) → AddSubgroup (Fin n → A))
def ScalarsPass : Prop :=
  ∀ (N N' : Submodule (𝓞 E) (Fin n → E)) (c : E), (∀ x ∈ N, c • x ∈ N') → ∀ y ∈ Lc N, ι c • y ∈ Lc N'
variable {ι Lc}
end Gen
end GlobalTheory.ScaleSelfDual
noncomputable section
namespace GlobalTheory.ScaleSelfDual
open Matrix
section Sc
variable {D : D7} {n : ℕ}
end Sc
end GlobalTheory.ScaleSelfDual
noncomputable section
namespace GlobalTheory.ScaleSelfDual
open Matrix
section Rel
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable {A : Type} [CommRing A] {ι : E →+* A} {Lc : Submodule (𝓞 E) (Fin n → E) → AddSubgroup (Fin n → A)}
  {𝔟 : FractionalIdeal (𝓞 E)⁰ E} {Λ M : Submodule (𝓞 E) (Fin n → E)}
end Rel
section Pass
end Pass
end GlobalTheory.ScaleSelfDual
noncomputable section
namespace GlobalTheory.ScaleSelfDual
open Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Dual
variable {D : D7}
def hf (V : HSp D) (x y : Fin V.rank → D.host.E) : D.host.E := ∑ i, ∑ j, star (x i) * V.gram i j * y j
end Dual
end GlobalTheory.ScaleSelfDual
noncomputable section
namespace GlobalTheory.ScaleSelfDual
open Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.ScaleSelfDual


