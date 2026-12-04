-- Prove2me | Definitions.hex_38.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FixedSpaceLeSupEigenspaces
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FixedSpaceLeSupEigenspaces
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:48:20.779153+00:00
-- url     : https://prove2.me/theorems/38c870bf-2f16-5b8c-9d9b-8a7672e47c6d
-- title:
--   Fixed Space Le Sup Eigenspaces
-- statement:
--   Definitions and structural lemmas for Fixed Space Le Sup Eigenspaces, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FixedSpaceLeSupEigenspaces.lean

import Mathlib
import Definitions.hex_f5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvRoots
import Definitions.hex_5a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupEigenspaceEqTopOfAeval
import Definitions.hex_14.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckePolyMulCentralIdempotentMulGenericProjectorStatement
import Definitions.hex_89.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeIdempotentProjectorVanishingBaseChangeTwistStatement
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericCharacterProjectorOnTwistFormsFixStatement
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
namespace GlobalTheory.HeightCounting.FormsStep
end GlobalTheory.HeightCounting.FormsStep


