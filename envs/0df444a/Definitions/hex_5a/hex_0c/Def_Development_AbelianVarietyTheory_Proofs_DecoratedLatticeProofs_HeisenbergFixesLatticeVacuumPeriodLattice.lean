-- Prove2me | Definitions.hex_5a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergFixesLatticeVacuumPeriodLattice
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergFixesLatticeVacuumPeriodLattice
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T12:09:24.782431+00:00
-- url     : https://prove2.me/theorems/5a0c6938-d738-5289-87f0-33168070453e
-- title:
--   Heisenberg Fixes Lattice Vacuum Period Lattice
-- statement:
--   Definitions and structural lemmas for Heisenberg Fixes Lattice Vacuum Period Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeisenbergFixesLatticeVacuumPeriodLattice.lean

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_93.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntSubIsLattice
import Definitions.hex_01.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinTensAlgebraMap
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.LatSign
variable {D : D7}
end GlobalTheory.LatSign
namespace GlobalTheory.LatSign
variable {D : D7}
open GlobalTheory.LatVac GlobalTheory.VacSign
end GlobalTheory.LatSign
namespace GlobalTheory.LatSign
variable {D : D7}
open GlobalTheory.LatVac GlobalTheory.VacSign
end GlobalTheory.LatSign
namespace GlobalTheory.LatSign
open GlobalTheory.LatVac GlobalTheory.VacSign
end GlobalTheory.LatSign


