-- Prove2me | Definitions.hex_22.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHomLatticeCosetIndicatorEqLatticeHomCoset
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHomLatticeCosetIndicatorEqLatticeHomCoset
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T10:26:11.706822+00:00
-- url     : https://prove2.me/theorems/22a3ddc7-5439-5cc5-a986-944856c6683c
-- title:
--   Exists Hom Lattice Coset Indicator Eq Lattice Hom Coset
-- statement:
--   Definitions and structural lemmas for Exists Hom Lattice Coset Indicator Eq Lattice Hom Coset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsHomLatticeCosetIndicatorEqLatticeHomCoset.lean

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_fd.hex_a2.Thm_GlobalTheory_StdFrames_mem_OA_iff
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_92.hex_9c.Thm_P2M_GlobalTheory_FunObj_Comparison__cpt_idemSum_449d7de10902

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.ChiGrid GlobalTheory.GridJoin
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.CosToCoset
open GlobalTheory.FunObj.Comparison₂ GlobalTheory.StdFrames
variable {D : D7}
theorem idem_mem_OA {e : AE D} {P : Finset (Pl D.host.E)} (he : IsIdemSum e P) : toEAf D e ∈ OA D := by
  obtain ⟨-, e1, e2⟩ := cpt_idemSum he
  refine (mem_OA_iff _).2 fun w => ?_
  by_cases hw : w ∈ P
  · rw [e1 w hw]; exact one_mem _
  · rw [e2 w hw]; exact zero_mem _
end GlobalTheory.CosToCoset
namespace GlobalTheory.CosToCoset
open GlobalTheory.FunObj.Comparison₂ GlobalTheory.StdFrames
variable {D : D7} {S T : GlobalTheory.Grid.Node D} {e : AE D} {x : WO S.V T.V}
variable {S T : GlobalTheory.Grid.Node D}
end GlobalTheory.CosToCoset
namespace GlobalTheory.CosToCoset
end GlobalTheory.CosToCoset
namespace GlobalTheory.CosToCoset
open GlobalTheory.FunObj.Comparison₂ GlobalTheory.StdFrames
variable {D : D7} {S T : GlobalTheory.Grid.Node D} {e : AE D} {x : WO S.V T.V}
end GlobalTheory.CosToCoset
namespace GlobalTheory.CosToCoset
open GlobalTheory.FunObj.Comparison₂ GlobalTheory.StdFrames
variable {D : D7} {S T : GlobalTheory.Grid.Node D} {e : AE D} {x : WO S.V T.V}
end GlobalTheory.CosToCoset
namespace GlobalTheory.CosToCoset
open GlobalTheory.FunObj.Comparison₂ GlobalTheory.StdFrames
variable {D : D7} {S T : GlobalTheory.Grid.Node D} {e : AE D}
end GlobalTheory.CosToCoset


