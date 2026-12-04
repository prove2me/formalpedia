-- Prove2me | Definitions.hex_a4.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetCharEqOneOfHasWt
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetCharEqOneOfHasWt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T09:25:16.520558+00:00
-- url     : https://prove2.me/theorems/a4f96779-bb16-58d8-b4d1-ad985f90cfca
-- title:
--   Det Char Eq One Of Has Wt
-- statement:
--   Definitions and structural lemmas for Det Char Eq One Of Has Wt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetCharEqOneOfHasWt.lean

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryCharOfOpenSubgroupAndHom
import Definitions.hex_4f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfTameLoc
import Definitions.hex_1f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousInfIdele
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_73.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHeckeCharTrivOnRealSubfieldInfinityType
import Definitions.hex_92.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharExponentOfInfinityType
import Definitions.hex_f9.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DualWeylZeroConst
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
namespace GlobalTheory.DefU.NonTriv
section Char
open Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end Char
section Char
open Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable (E) in

abbrev expT : ℤ := 2 * (Nat.card (Units.torsion E) : ℤ)
end Char
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open Formalism.L2.Host
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.DefU.NonTriv
end


