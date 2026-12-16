-- Prove2me | Definitions.hex_29.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueColumnsRealDataSpec
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueColumnsRealDataSpec
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:49:49.459228+00:00
-- url     : https://prove2.me/theorems/29ba4380-1a8c-5ee8-bb22-a52131299730
-- title:
--   True Columns Real Data Spec
-- statement:
--   Definitions and structural lemmas for True Columns Real Data Spec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueColumnsRealDataSpec.lean

import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PinColL
import Definitions.hex_36.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiTContinuous
import Definitions.hex_23.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueColumnStepsAreStandardHermitianPairsStatement
import Definitions.hex_07.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCharExponentInfinityKernelShiftStatement
import Definitions.hex_3d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTupleChainAdelicDataStatement
import Definitions.hex_87.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueColumnsBranchingMapEquivariantNonzeroCommonStatement
import Definitions.hex_cd.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastGroupEmbeddingRealComponentsBlockFormStatement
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.KJInf GlobalTheory.SeeSaw GlobalTheory.Fam GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace GlobalTheory.RealTrue
end GlobalTheory.RealTrue


