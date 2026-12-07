-- Prove2me | Definitions.hex_2d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HkSSOfSides
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HkSSOfSides
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:16:24.123514+00:00
-- url     : https://prove2.me/theorems/2d41e20f-4a01-56e1-bf2d-e2fcd07f7cf3
-- title:
--   Hk SSOf Sides
-- statement:
--   Definitions and structural lemmas for Hk SSOf Sides, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HkSSOfSides.lean

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_71.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HkSSOfRowsGuarded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TwHkSS
end GlobalTheory.TwHkSS


