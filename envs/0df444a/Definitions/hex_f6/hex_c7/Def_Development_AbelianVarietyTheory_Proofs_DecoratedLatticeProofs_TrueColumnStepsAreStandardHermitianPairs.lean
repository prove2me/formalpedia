-- Prove2me | Definitions.hex_f6.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueColumnStepsAreStandardHermitianPairs
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueColumnStepsAreStandardHermitianPairs
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T12:32:42.724843+00:00
-- url     : https://prove2.me/theorems/f6c78e89-0218-5428-b0d6-f3d1b007241f
-- title:
--   True Column Steps Are Standard Hermitian Pairs
-- statement:
--   Definitions and structural lemmas for True Column Steps Are Standard Hermitian Pairs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueColumnStepsAreStandardHermitianPairs.lean

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_49.hex_08.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevChiEqOne
import Definitions.hex_b6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardPairAlongChain
import Definitions.hex_ca.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntMemInverseHalfDifferent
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
namespace GlobalTheory.AdForm.StdStepsT
end GlobalTheory.AdForm.StdStepsT


