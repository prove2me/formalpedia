-- Prove2me | Definitions.hex_ed.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharacterFiniteIdeleEqProdValuesZpow
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharacterFiniteIdeleEqProdValuesZpow
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-17T22:37:09.610572+00:00
-- url     : https://prove2.me/theorems/ed535769-5c8e-5241-9e76-48d34aa48a6b
-- title:
--   Hecke Character Finite Idele Eq Prod Values Zpow
-- statement:
--   Definitions and structural lemmas for Hecke Character Finite Idele Eq Prod Values Zpow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeCharacterFiniteIdeleEqProdValuesZpow.lean

import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_e0.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormOneIdeleOrderOneTrivialElsewhere
import Definitions.hex_a0.hex_0e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HeckeLocalProduct_PvLocalSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
noncomputable section
namespace GlobalTheory.HeckeFinVal
open Neutral.B1 Formalism.L2.Host PI.HeckeProdW
end GlobalTheory.HeckeFinVal


