-- Prove2me | Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousFinGL
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousFinGL
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T05:09:48.397708+00:00
-- url     : https://prove2.me/theorems/aef975d5-972c-50ac-a6d8-028cfbb7f6a4
-- title:
--   Continuous Fin GL
-- statement:
--   Definitions and structural lemmas for Continuous Fin GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ContinuousFinGL.lean

import Mathlib
import Definitions.hex_a2.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRatDatum
import Definitions.hex_46.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryClassRepresentativesBijective
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_d4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteAdeleIdempotentOfFMulSelf
import Definitions.hex_d5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousPf
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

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
noncomputable section
namespace GlobalTheory.AdForm.RdLaw
variable {D : D7}
def finGL (V : HSp D) (h : GA D V) : GL (Fin V.rank) (EAf D) := bc (toEAf D) (matHom V h)
end GlobalTheory.AdForm.RdLaw
noncomputable section
namespace GlobalTheory.AdForm.RdLaw
variable {D : D7}
end GlobalTheory.AdForm.RdLaw
noncomputable section
namespace GlobalTheory.AdForm.RdLaw
variable {D : D7}
end GlobalTheory.AdForm.RdLaw
noncomputable section
namespace GlobalTheory.AdForm.RdLaw
end GlobalTheory.AdForm.RdLaw


