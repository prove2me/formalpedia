-- Prove2me | Definitions.hex_b0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartTraceCharacterIdempotentInverseDiffere
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartTraceCharacterIdempotentInverseDiffere
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T04:11:29.903289+00:00
-- url     : https://prove2.me/theorems/b0a546f3-7b7c-5caa-b402-228236741a31
-- title:
--   Finite Part Trace Character Idempotent Inverse Differe
-- statement:
--   Definitions and structural lemmas for Finite Part Trace Character Idempotent Inverse Differe, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FinitePartTraceCharacterIdempotentInverseDiffere.lean

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_20.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardCharacterConductorAlmostAll
import Definitions.hex_37.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeCompletionSelfAnnihilatorAtPlaces
import Definitions.hex_d0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealLocalGeneratorAtBasePrimeStatement
import Definitions.hex_78.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealGeneratedByOneAlmostEverywhereStatement
import Theorems.hex_9a.hex_91.Thm_Formalism_FourierDecayAlt_P_A6x8_Adic_approx
import Theorems.hex_cc.hex_b4.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Adic_approx
import Theorems.hex_24.hex_92.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_Adic_approx
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_aa.hex_5b.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_dual
import Theorems.hex_0f.hex_68.Thm_Formalism_FourierDecayAlt_P_Qx6_ev_ne
import Theorems.hex_ba.hex_c8.Thm_Formalism_FourierDecayAlt_P_S6x6_approx
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_45.Thm_Formalism_L2_NCov_chi_add
import Theorems.hex_f5.hex_0b.Thm_Formalism_L2_NCov_chi_int
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_fd.hex_3d.Thm_GlobalTheory_FinPl_Conductor_approx
import Theorems.hex_db.hex_de.Thm_GlobalTheory_FinPl_Conductor_chi_add
import Theorems.hex_3b.hex_b3.Thm_GlobalTheory_FinPl_Conductor_chi_int
import Theorems.hex_97.hex_4b.Thm_GlobalTheory_FinPl_Conductor_chi_rat
import Theorems.hex_01.hex_1a.Thm_GlobalTheory_FinPl_Conductor_chi_zero
import Theorems.hex_1c.hex_a5.Thm_GlobalTheory_FinPl_Conductor_ev_ne
import Theorems.hex_f4.hex_0c.Thm_GlobalTheory_FinPl_Conductor_ev_same
import Theorems.hex_c9.hex_a6.Thm_GlobalTheory_FinPl_Conductor_lift_mem
import Theorems.hex_e2.hex_6f.Thm_GlobalTheory_FinPl_Conductor_mul_mem_int
import Theorems.hex_15.hex_ae.Thm_GlobalTheory_FinPl_Conductor_psiE_eq_chi
import Theorems.hex_89.hex_2a.Thm_GlobalTheory_FinPl_Conductor_tmul_mem
import Theorems.hex_ec.hex_82.Thm_GlobalTheory_LatVac_approx
import Theorems.hex_a2.hex_75.Thm_GlobalTheory_Mem_ClassFinite_mul_mem_int
import Theorems.hex_6f.hex_26.Thm_GlobalTheory_SelfDualAt_algebraMap_placeIdempotent_mul
import Theorems.hex_80.hex_4e.Thm_GlobalTheory_SelfDualAt_cA_alg
import Theorems.hex_59.hex_58.Thm_GlobalTheory_SelfDualAt_evalV_indP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel IsLocalRing GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.FinPl
open IsDedekindDomain NumberField
open scoped TensorProduct
noncomputable section
open Classical
set_option synthInstance.maxHeartbeats 160000
namespace GlobalTheory.IdeleAA
open GlobalTheory.SelfDualAt (cP indP evalV_indP algebraMap_placeIdempotent_mul cA_alg)
variable {D : D7}
abbrev ex (x : Pl D) : AE D := algebraMap (AF D.host.F) (AE D) (cP (· = x))
def alpha (S : Finset (Pl D)) (a : Pl D → D.host.E) : AE D := 1 + ∑ v ∈ S, ex v * incA D (a v - 1)
end GlobalTheory.IdeleAA
namespace GlobalTheory.IdeleAA
open GlobalTheory.SelfDualAt (cP indP evalV_indP algebraMap_placeIdempotent_mul cA_alg)
variable {D : D7}
def gam (x : Pl D) (c : 𝓞 D.host.F) : Af D.host.F := algebraMap D.host.F (Af D.host.F) ((c : D.host.F))⁻¹ * indP (· = x)
end GlobalTheory.IdeleAA
namespace GlobalTheory.IdeleAA
open GlobalTheory.SelfDualAt (cP indP evalV_indP algebraMap_placeIdempotent_mul cA_alg)
variable {D : D7}
end GlobalTheory.IdeleAA
namespace GlobalTheory.IdeleAA
open GlobalTheory.SelfDualAt (cP indP evalV_indP algebraMap_placeIdempotent_mul cA_alg)
open GlobalTheory.FinPl.Conductor (chi chi_add chi_zero psiE_eq_chi approx tmul_mem mul_mem_int lift_mem chi_rat chi_int ev_same ev_ne)
variable {D : D7}
abbrev Dual (D : D7) : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E := FractionalIdeal.dual ℤ ℚ 1
end GlobalTheory.IdeleAA
namespace GlobalTheory.IdeleAA
open GlobalTheory.SelfDualAt (cP indP evalV_indP algebraMap_placeIdempotent_mul cA_alg)
open GlobalTheory.FinPl.Conductor (chi chi_add chi_zero psiE_eq_chi approx tmul_mem mul_mem_int lift_mem chi_rat chi_int ev_same ev_ne)
variable {D : D7}
end GlobalTheory.IdeleAA
namespace GlobalTheory.IdeleAA
variable {D : D7}
end GlobalTheory.IdeleAA
end


