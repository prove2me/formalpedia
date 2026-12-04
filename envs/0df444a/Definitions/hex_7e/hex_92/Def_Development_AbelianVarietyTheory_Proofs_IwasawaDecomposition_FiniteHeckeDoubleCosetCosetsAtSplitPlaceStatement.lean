-- Prove2me | Definitions.hex_7e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteHeckeDoubleCosetCosetsAtSplitPlaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteHeckeDoubleCosetCosetsAtSplitPlaceStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:52:12.167588+00:00
-- url     : https://prove2.me/theorems/7e920fe1-c21f-597f-bd86-2a1c641c5e4b
-- title:
--   Finite Hecke Double Coset Cosets At Split Place Statement
-- statement:
--   Definitions and structural lemmas for Finite Hecke Double Coset Cosets At Split Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteHeckeDoubleCosetCosetsAtSplitPlaceStatement.lean

import Mathlib
import Definitions.hex_1f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteHeckeDoubleCosetCosetsAtSplitPlace
import Mathlib
import Definitions.hex_82.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjSplit
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


