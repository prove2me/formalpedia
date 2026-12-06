-- Prove2me | Definitions.hex_7c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarmonicMapExtremalVectorEqPhaseSmulLetters
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarmonicMapExtremalVectorEqPhaseSmulLetters
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T04:13:10.380846+00:00
-- url     : https://prove2.me/theorems/7cf4fcda-6a9a-5495-933a-98ee4977b78b
-- title:
--   Harmonic Map Extremal Vector Eq Phase Smul Letters
-- statement:
--   Definitions and structural lemmas for Harmonic Map Extremal Vector Eq Phase Smul Letters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarmonicMapExtremalVectorEqPhaseSmulLetters.lean

import Mathlib
import Definitions.hex_2a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValRingLocRing
import Definitions.hex_35.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarmVecEqPhaseLetters
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsInertTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LevelSeries
noncomputable section
namespace GlobalTheory.SerIntLetters
open GlobalTheory.AdTh.PhaseMap GlobalTheory.SerLetters
end GlobalTheory.SerIntLetters


