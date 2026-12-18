-- Prove2me | Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelLatticeDetIdealCharacterEqConstMulDet
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelLatticeDetIdealCharacterEqConstMulDet
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T23:19:59.692192+00:00
-- url     : https://prove2.me/theorems/56c93595-1f42-5edc-a7d0-2b62e8ecf141
-- title:
--   Kernel Lattice Det Ideal Character Eq Const Mul Det
-- statement:
--   Definitions and structural lemmas for Kernel Lattice Det Ideal Character Eq Const Mul Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelLatticeDetIdealCharacterEqConstMulDet.lean

import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_78.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepCoordsConjUnitaryAndCarriesCompanionStatement
import Definitions.hex_fd.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParametersCharOnNormOneIdelesMulUnramifiedClassValueStatement
import Definitions.hex_c2.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ToMatrixCoMulSymm
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetUnitaryAdelicPointGramStepNormOne
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_d0.hex_51.Thm_GlobalTheory_Mem_Col2_AdT_CongE_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TwV.Xc.DetIdChi
open Matrix
def coGL {E : Type} [Field E] {N : ℕ} (f : (Fin N → E) ≃ₗ[E] (Fin N → E)) : GL (Fin N) E :=
  ⟨LinearMap.toMatrix' (f : (Fin N → E) →ₗ[E] (Fin N → E)), LinearMap.toMatrix' ((f.symm : (Fin N → E) ≃ₗ[E] (Fin N → E)) : (Fin N → E) →ₗ[E] (Fin N → E)),
    by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id],
    by rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]⟩
end GlobalTheory.TwV.Xc.DetIdChi


