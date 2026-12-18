-- Prove2me | Definitions.hex_f4.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideReadHeckeOfAdmissibleTwist
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideReadHeckeOfAdmissibleTwist
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T10:53:37.537645+00:00
-- url     : https://prove2.me/theorems/f44a77f2-6d17-593c-aa30-0c2e05346f81
-- title:
--   Side Read Hecke Of Admissible Twist
-- statement:
--   Definitions and structural lemmas for Side Read Hecke Of Admissible Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideReadHeckeOfAdmissibleTwist.lean

import Mathlib
import Definitions.hex_6b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsHecke
import Definitions.hex_f3.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharacterSplitPlaceLocalComponent
import Definitions.hex_84.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QPlacesOfAdmissibleTwistStatement
import Definitions.hex_17.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellPlacesOfAdmissibleTwistStatement
import Definitions.hex_f6.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellPlacesMembershipTwistStatement
import Definitions.hex_a6.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellQPlacesOfAdmissibleTwistStatement
import Definitions.hex_a1.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsHeckeOfSideReadStatement
import Definitions.hex_49.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsHeckeOfSideReadCellStatement
import Definitions.hex_89.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelByPlacesParahoricAtConductorPlaceTameCharacStatement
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
noncomputable section
namespace GlobalTheory.XPara
end GlobalTheory.XPara
end


