-- Prove2me | Definitions.hex_0e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasTameBlockCharacterTypePlaceNotOverL
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasTameBlockCharacterTypePlaceNotOverL
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T11:40:49.959826+00:00
-- url     : https://prove2.me/theorems/0ece9ccf-f9ab-5a40-bcd4-d1ecfcd3dad9
-- title:
--   Has Tame Block Character Type Place Not Over L
-- statement:
--   Definitions and structural lemmas for Has Tame Block Character Type Place Not Over L, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasTameBlockCharacterTypePlaceNotOverL.lean

import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_6e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenvalueCoprimeConjugation
import Definitions.hex_94.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsResidueCharOfTameCharPrimeResidueFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
namespace GlobalTheory.TameTau
end GlobalTheory.TameTau


