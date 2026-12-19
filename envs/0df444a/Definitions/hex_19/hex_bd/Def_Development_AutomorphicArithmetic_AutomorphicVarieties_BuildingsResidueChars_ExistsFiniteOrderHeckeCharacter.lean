-- Prove2me | Definitions.hex_19.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsFiniteOrderHeckeCharacter
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsFiniteOrderHeckeCharacter
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T01:49:37.522165+00:00
-- url     : https://prove2.me/theorems/19bd6642-1fea-5fe8-8cf8-bc44c5e52d9e
-- title:
--   Exists Finite Order Hecke Character
-- statement:
--   Definitions and structural lemmas for Exists Finite Order Hecke Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsFiniteOrderHeckeCharacter.lean

import Definitions.hex_cd.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_AdjointEta_EtaOK
import Definitions.hex_28.hex_8e.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeLocal
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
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
open NumberField IsDedekindDomain Polynomial Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.SmGL
open UpperTheory.V.Z.Gam UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter GlobalTheory.HenQ UpperTheory.V.Z.Inf UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.Ad
open GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.LocalField
open GroundTheory.Automorphic.GodementSection (localChar)
open Ad3P.DihedralUnramifiedPlaces (toH)
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL


