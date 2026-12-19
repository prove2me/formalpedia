-- Prove2me | solution 1 for UpperTheory.BaseChangeIdentities.speh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T09:07:17.60042+00:00
-- url     : https://prove2.me/submissions/48af4d00-c891-4e6e-869c-6d24c7e6581d

import Definitions.hex_44.hex_39.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_NarrowCondition
import Definitions.hex_97.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_NarrowAsc
import Definitions.hex_d0.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeOfPublishedStatement
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Definitions.hex_5b.hex_b0.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_NarrowSwap
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_81.hex_a4.Thm_UpperTheory_BaseChangeIdentities_ascComp
import Theorems.hex_b2.hex_58.Thm_UpperTheory_BaseChangeIdentities_bcSpeh_of
import Theorems.hex_21.hex_29.Thm_UpperTheory_BaseChangeIdentities_definiteN_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.BaseChangeIdentities
namespace UpperTheory.BaseChangeIdentities
theorem _root_.solution (h : PositivityTheory.Rg.BcN.BaseChangeIsobaricN) : GlobalTheory.BcSpeh.BcSpeh := bcSpeh_of ascComp (definiteN_of h)
end UpperTheory.BaseChangeIdentities
