-- Prove2me | Definitions.hex_59.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckePreservesGoodPartStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckePreservesGoodPartStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:06:10.216067+00:00
-- url     : https://prove2.me/theorems/5961fd5f-961c-55b4-8d24-26d324cb504d
-- title:
--   Hecke Preserves Good Part Statement
-- statement:
--   Definitions and structural lemmas for Hecke Preserves Good Part Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckePreservesGoodPartStatement.lean

import Mathlib
import Definitions.hex_ed.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckePreservesGoodPart
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.LiftLeaf GlobalTheory.SupLaw
open scoped TensorProduct


