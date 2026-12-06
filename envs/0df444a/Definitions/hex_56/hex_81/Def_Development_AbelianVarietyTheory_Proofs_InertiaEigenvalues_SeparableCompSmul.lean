-- Prove2me | Definitions.hex_56.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeparableCompSmul
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeparableCompSmul
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T22:59:38.115401+00:00
-- url     : https://prove2.me/theorems/5681b6df-081e-5544-ad06-d2f2ddbb1a84
-- title:
--   Separable Comp Smul
-- statement:
--   Definitions and structural lemmas for Separable Comp Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeparableCompSmul.lean

import Mathlib
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_bf.hex_f9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NHkRow
import Definitions.hex_2e.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodProjectorBaseChangeForms
import Definitions.hex_a7.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangePolynomialAnnihilatesDescentStatement
import Definitions.hex_39.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeCommutationRealExpansionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.LiftLeaf GlobalTheory.SupLaw
open Formalism.IndefR.NX
open scoped TensorProduct
namespace GlobalTheory.GoodSS
end GlobalTheory.GoodSS


