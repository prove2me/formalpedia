-- Prove2me | Definitions.hex_f9.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteDatumLawUnderTwoLevelsModHalfLattice
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteDatumLawUnderTwoLevelsModHalfLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T06:11:03.74505+00:00
-- url     : https://prove2.me/theorems/f9f37fe0-7915-5d90-aa09-bb4ab0c0ee46
-- title:
--   Finite Datum Law Under Two Levels Mod Half Lattice
-- statement:
--   Definitions and structural lemmas for Finite Datum Law Under Two Levels Mod Half Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FiniteDatumLawUnderTwoLevelsModHalfLattice.lean

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_49.hex_08.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevChiEqOne
import Definitions.hex_2f.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTwistRationalLevelElementsSameCharactersStatement
import Definitions.hex_8a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteDatumBasePointsLawRationalTwistPrimesStatement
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.KJInf Formalism.L2.Ker
open GlobalTheory.SeeSaw GlobalTheory.Unf
namespace GlobalTheory.AdForm.XiLaw
end GlobalTheory.AdForm.XiLaw


