-- Prove2me | solution 1 for GlobalTheory.DelEps.Twist.continuous_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:11:13.090222+00:00
-- url     : https://prove2.me/submissions/f81c0a8e-c270-4c30-8ebc-63ac54fea033

import Mathlib
import Definitions.hex_58.hex_df.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeAndRangePowLe
import Definitions.hex_5b.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsLocExtFinrankEq
import Definitions.hex_b2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKummerField
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryCharOfOpenSubgroupAndHom
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_0d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharFiniteOrderOfTrivialAtInfinity
import Definitions.hex_a1.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteChars
import Definitions.hex_33.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHcharPrescribedTrivial
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocLanglands
open GlobalTheory GlobalTheory.DelEps GlobalTheory.DelEps.Twist
open Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {k : Type} [Field k] [NumberField k]
namespace GlobalTheory.DelEps.Twist
theorem _root_.solution (w : HeightOneSpectrum (𝓞 k)) : Continuous (comp w) :=
  Continuous.units_map _ ((RestrictedProduct.continuous_eval w).comp continuous_snd)
end GlobalTheory.DelEps.Twist
