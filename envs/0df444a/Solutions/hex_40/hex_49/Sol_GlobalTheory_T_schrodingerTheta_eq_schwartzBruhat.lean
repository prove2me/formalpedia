-- Prove2me | solution 1 for GlobalTheory.T.schrodingerTheta_eq_schwartzBruhat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T12:18:16.880402+00:00
-- url     : https://prove2.me/submissions/893b4a8f-311a-4c87-8f1e-567c4c2073d4

import Mathlib
import Definitions.hex_c3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchrodingerThetaEqSchwartzBruhat
import Definitions.hex_24.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HeckeFormNSOfHeckeForm
import Definitions.hex_e3.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchrodingerThetaEqSchwartzBruhatStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_e5.hex_73.Thm_GlobalTheory_SchSchwartzAll_schSchwartz


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal ENNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP GlobalTheory.Core.Rk.SWLaw
open GlobalTheory.Core.Rk.SW
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, SchSchwartz D := by
  first | exact @GlobalTheory.SchSchwartzAll.schSchwartz | exact GlobalTheory.SchSchwartzAll.schSchwartz | (intros; apply GlobalTheory.SchSchwartzAll.schSchwartz <;> assumption)
end _root_.GlobalTheory.T
