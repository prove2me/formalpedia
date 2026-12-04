-- Prove2me | Definitions.hex_35.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentCoprimeAtGoodPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentCoprimeAtGoodPlaces
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T20:21:57.867302+00:00
-- url     : https://prove2.me/theorems/359227b4-c2fa-5309-9c9f-fe2e922bbf2c
-- title:
--   Different Coprime At Good Places
-- statement:
--   Definitions and structural lemmas for Different Coprime At Good Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentCoprimeAtGoodPlaces.lean

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_fb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPrimeAdditiveCharacterUnramified
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormallyUnramifiedRingOfIntegersIffDifferentIdea
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cf.hex_82.Thm_GlobalTheory_StdDual_codiff_ne_zero
import Theorems.hex_a7.hex_05.Thm_GlobalTheory_StdDual_one_le_codiff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors
open Formalism.L2.Host (aboveF)
noncomputable section
namespace GlobalTheory.DiffCoprimeP
open GlobalTheory.Idele WithZero
open GlobalTheory.StdDual (codiff codiff_ne_zero one_le_codiff)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
end GlobalTheory.DiffCoprimeP


