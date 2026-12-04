-- Prove2me | Definitions.hex_c2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SatakeEigenvalueInvNormalisedEqEsymm
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SatakeEigenvalueInvNormalisedEqEsymm
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T17:50:12.753702+00:00
-- url     : https://prove2.me/theorems/c210101b-3795-543b-9437-a5c548fb73d1
-- title:
--   Satake Eigenvalue Inv Normalised Eq Esymm
-- statement:
--   Definitions and structural lemmas for Satake Eigenvalue Inv Normalised Eq Esymm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SatakeEigenvalueInvNormalisedEqEsymm.lean

import Mathlib
import Definitions.hex_16.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDEqSumOfAgree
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
namespace GlobalTheory.SatEigArith
end GlobalTheory.SatEigArith


