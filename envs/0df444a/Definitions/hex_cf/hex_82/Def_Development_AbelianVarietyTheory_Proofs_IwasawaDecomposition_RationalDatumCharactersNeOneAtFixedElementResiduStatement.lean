-- Prove2me | Definitions.hex_cf.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalDatumCharactersNeOneAtFixedElementResiduStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalDatumCharactersNeOneAtFixedElementResiduStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T09:44:17.264127+00:00
-- url     : https://prove2.me/theorems/cf82b091-ee51-5bb1-8433-5cef64efb460
-- title:
--   Rational Datum Characters Ne One At Fixed Element Residu Statement
-- statement:
--   Definitions and structural lemmas for Rational Datum Characters Ne One At Fixed Element Residu Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RationalDatumCharactersNeOneAtFixedElementResiduStatement.lean

import Mathlib
import Definitions.hex_e3.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalDatumCharactersNeOneAtFixedElementResidu
import Mathlib
import Definitions.hex_6b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsHecke
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
open Formalism.AUTREP (GAf)
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab IsGlobalArtin)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory.LevCmp
open GlobalTheory.TwistChoice (Reading ReadsAt)


