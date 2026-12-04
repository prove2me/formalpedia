-- Prove2me | Definitions.hex_57.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelCharactersEqReference
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelCharactersEqReference
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T15:23:47.728155+00:00
-- url     : https://prove2.me/theorems/577dafed-533e-556f-bbbc-86cbaeccbf59
-- title:
--   Kernel Characters Eq Reference
-- statement:
--   Definitions and structural lemmas for Kernel Characters Eq Reference, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/KernelCharactersEqReference.lean

import Mathlib
import Definitions.hex_05.hex_03.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MtType
import Definitions.hex_49.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InfDiagMulFinPartI
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DeterminantCharacterUnitaryApply
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Theorems.hex_77.hex_39.Thm_GlobalTheory_Mem_Chr_finPartI_eq_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.KerJ.CharModel
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory.Mem.Chr (finPartI finPartI_eq_self unitIdl)
section General
variable {L : Type} [Field L] [NumberField L]
end General
variable {D : D7} {C : CharFrame D} (Dt : DtTied D C) {nch : NChoice D} (Tp : TupTied D C nch)
end GlobalTheory.KerJ.CharModel


