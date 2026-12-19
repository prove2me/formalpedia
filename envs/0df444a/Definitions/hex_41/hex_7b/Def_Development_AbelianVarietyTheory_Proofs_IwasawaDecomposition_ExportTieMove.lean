-- Prove2me | Definitions.hex_41.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExportTieMove
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExportTieMove
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T23:41:24.411011+00:00
-- url     : https://prove2.me/theorems/417b771a-ff4d-5bb7-84a6-a544d99b0cde
-- title:
--   Export Tie Move
-- statement:
--   Definitions and structural lemmas for Export Tie Move, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExportTieMove.lean

import Mathlib
import Definitions.hex_d6.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KeepsMatHeqRefl
import Definitions.hex_10.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetupMove
import Definitions.hex_77.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeTieMoveOfPin
import Definitions.hex_27.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingRelationTransferIdentity
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsExtremalVectorOfRealSideBaseChange
import Definitions.hex_e7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TieMove
import Definitions.hex_48.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtremalVectorMemLowestKType
import Definitions.hex_ae.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsScalarScale
import Definitions.hex_68.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LamCopy
import Definitions.hex_e0.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpTiedCopy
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwInputs.Move
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open Formalism.L2.Host (embLL0 CharFrame)
open GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2 (NExpTied)
open Formalism.AUTREP (GAf)
open GlobalTheory.HeightCounting GlobalTheory.HeightCounting.SideCopy GlobalTheory.TwInputs.Move.Forms
namespace GlobalTheory.HeightCounting.SerCarry
variable {D D' : D7} {ι : D.what₂.LL →+* D'.what₂.LL} {e : ↥D'.LL0 ≃+* ↥D.LL0}
end GlobalTheory.HeightCounting.SerCarry
end


