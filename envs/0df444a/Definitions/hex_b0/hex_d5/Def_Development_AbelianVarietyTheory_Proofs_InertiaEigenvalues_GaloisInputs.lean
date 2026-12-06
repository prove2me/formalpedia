-- Prove2me | Definitions.hex_b0.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisInputs
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisInputs
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:02:36.349084+00:00
-- url     : https://prove2.me/theorems/b0d56743-51c0-50ff-a2b8-1bcf103cf4ae
-- title:
--   Galois Inputs
-- statement:
--   Definitions and structural lemmas for Galois Inputs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisInputs.lean

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_53.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_VpBounds
import Definitions.hex_00.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetHypOfIsTripleOfGalHodge
import Definitions.hex_98.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankOneCuspidalUnitaryCharEquivApplySymm
import Definitions.hex_2f.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemMaximalIdealIff
import Definitions.hex_1d.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOneOfIsOfFinOrderOfCharpoly
import Definitions.hex_74.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToricPropertiesAllOfBound
import Definitions.hex_a0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsToricEltOfIsLamTie
import Definitions.hex_cb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FullDegreeLabelForcesTrivialWildInertiaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 800000
namespace GlobalTheory.TwGalInputs
end GlobalTheory.TwGalInputs


