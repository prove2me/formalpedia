-- Prove2me | Definitions.hex_2c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChainKernelPreservesRamifiedFormsLiveCharts
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChainKernelPreservesRamifiedFormsLiveCharts
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:55:24.747197+00:00
-- url     : https://prove2.me/theorems/2c0798a9-ff34-576d-a108-c8003d494bf9
-- title:
--   Chain Kernel Preserves Ramified Forms Live Charts
-- statement:
--   Definitions and structural lemmas for Chain Kernel Preserves Ramified Forms Live Charts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ChainKernelPreservesRamifiedFormsLiveCharts.lean

import Mathlib
import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PinColL
import Definitions.hex_18.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChainStepKernelPreservesLevelRamifiedFormsStatement
import Definitions.hex_a9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MovedDatumEqFiniteDatumRepresentativePairStatement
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
namespace GlobalTheory.AdForm
end GlobalTheory.AdForm


