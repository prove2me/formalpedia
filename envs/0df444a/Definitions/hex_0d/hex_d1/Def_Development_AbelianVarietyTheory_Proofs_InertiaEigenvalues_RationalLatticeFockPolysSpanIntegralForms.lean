-- Prove2me | Definitions.hex_0d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalLatticeFockPolysSpanIntegralForms
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalLatticeFockPolysSpanIntegralForms
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T11:28:51.06888+00:00
-- url     : https://prove2.me/theorems/0dd1fada-30d4-597c-afb4-a76957e25f96
-- title:
--   Rational Lattice Fock Polys Span Integral Forms
-- statement:
--   Definitions and structural lemmas for Rational Lattice Fock Polys Span Integral Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RationalLatticeFockPolysSpanIntegralForms.lean

import Mathlib
import Definitions.hex_9a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockOfApply
import Definitions.hex_60.hex_09.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ScaledFockFormMemMtLatIff
import Definitions.hex_77.hex_f8.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ExistsFockFormEqOfMemMtLat
import Definitions.hex_e2.hex_22.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ExistsRationalStructureLowestFormSpace
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.FWT IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.ConjTwist GlobalTheory.ChoiceRead
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ)
open Formalism.L2.Host (embLL0)
open Formalism.IndefR.RecTie (Used0)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory.PlaceRead
open GlobalTheory.HeightCounting.Up (PrN)


