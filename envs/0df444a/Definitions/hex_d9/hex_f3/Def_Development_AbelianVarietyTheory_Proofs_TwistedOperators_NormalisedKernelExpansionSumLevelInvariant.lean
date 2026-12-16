-- Prove2me | Definitions.hex_d9.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalisedKernelExpansionSumLevelInvariant
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalisedKernelExpansionSumLevelInvariant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T10:10:06.465642+00:00
-- url     : https://prove2.me/theorems/d9f3ebfd-ab8b-5beb-8179-bf9259f86cd0
-- title:
--   Normalised Kernel Expansion Sum Level Invariant
-- statement:
--   Definitions and structural lemmas for Normalised Kernel Expansion Sum Level Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormalisedKernelExpansionSumLevelInvariant.lean

import Mathlib
import Definitions.hex_83.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsClasses
import Definitions.hex_3a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExpansionPairingInvariantInnerVertexLevelStatement
import Definitions.hex_7f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExpansionPairingInvariantParabolicBasePointStatement
import Definitions.hex_fd.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExpansionPairingInvariantInnerVertexLevelTer
import Definitions.hex_ca.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExpansionPairingInvariantLastVertexLevelStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
namespace GlobalTheory.ExpansionInvariance
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}
end GlobalTheory.ExpansionInvariance
end


