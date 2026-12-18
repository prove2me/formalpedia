-- Prove2me | Definitions.hex_f9.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LaConv
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LaConv
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T11:47:57.012292+00:00
-- url     : https://prove2.me/theorems/f915fd63-9a1b-58f5-a7ed-ec0f077f0c56
-- title:
--   La Conv
-- statement:
--   Definitions and structural lemmas for La Conv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/LaConv.lean

import Definitions.hex_43.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ContinuousResP
import Definitions.hex_47.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IotaSpec
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_c9.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HeckeLAdicParameterAbove_3b4df0594ed887d0
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_63.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LaExists
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LaDeRham
import Definitions.hex_c7.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FiniteEmb
import Definitions.hex_e6.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_MulMemDeRhamPeriodFiltrationOfMemZero
import Definitions.hex_49.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrIff
import Definitions.hex_39.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IqBasic
import Definitions.hex_1c.hex_52.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_DdRLeFilAndInfFilEqBotOfHodgeTateMult
import Definitions.hex_e6.hex_1f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocComplY
import Definitions.hex_61.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepERankOne
import Definitions.hex_99.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalArtinLocalIdeleInjective
import Definitions.hex_f1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChevalleyUnits
import Definitions.hex_2a.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompositionGroupEquivLocalGaloisGroup
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.WeilDeligne GlobalTheory.GalOfCusp GlobalTheory.HeckeGal GlobalTheory.LocLanglands GlobalTheory.Published UpperTheory.V.W
namespace UpperTheory.V.Loc.LaConv
open GlobalTheory.Pst GlobalTheory.TripleGal Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Topology
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
section Char
variable {F : Type} [Field F] [NumberField F] {l : ℕ} [Fact l.Prime] {w : Plc F}
end Char
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime]
  {A : ValuationSubring Ω} {w : Plc F}
end UpperTheory.V.Loc.LaConv


