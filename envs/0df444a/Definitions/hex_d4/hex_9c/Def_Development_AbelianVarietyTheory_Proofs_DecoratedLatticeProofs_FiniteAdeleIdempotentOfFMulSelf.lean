-- Prove2me | Definitions.hex_d4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteAdeleIdempotentOfFMulSelf
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteAdeleIdempotentOfFMulSelf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T12:46:35.420422+00:00
-- url     : https://prove2.me/theorems/d49ceba6-0cc0-5252-bdda-c27c113caf83
-- title:
--   Finite Adele Idempotent Of FMul Self
-- statement:
--   Definitions and structural lemmas for Finite Adele Idempotent Of FMul Self, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FiniteAdeleIdempotentOfFMulSelf.lean

import Mathlib
import Definitions.hex_a2.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRatDatum
import Definitions.hex_d6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryClassRepresentativesBijectiveStatement
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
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
variable {D : D7}
def e0 (D : D7) : AF D.host.F := ((0, 1) : Ainf D.host.F × Af D.host.F)
def eps (D : D7) : AE D := e0 D ⊗ₜ[D.host.F] (1 : D.host.E)
def PM {r : ℕ} (M : Matrix (Fin r) (Fin r) (AE D)) : Matrix (Fin r) (Fin r) (AE D) :=
  eps D • M + (1 - eps D) • (1 : Matrix (Fin r) (Fin r) (AE D))
end GlobalTheory.AdForm.RdLaw


