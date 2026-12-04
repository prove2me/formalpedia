-- Prove2me | solution 1 for Formalism.L2.Ker.KS.MM.fourth_power_image_reindex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:03:20.804268+00:00
-- url     : https://prove2.me/submissions/39fbb639-e9a6-4b4a-b9dd-2a1cab27a723

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_1e.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated
import Definitions.hex_e1.hex_98.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualFourfoldCurveIdealLattice
import Theorems.hex_a7.hex_96.Thm_Formalism_L2_Ker_KS_MM_mem_imgLat
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_89.hex_93.Thm_PI_UnitaryGroupMassFormula_UnitDetRoot_mem_imgLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.KS Formalism.L2.Ker.KS.MM
open Formalism.MainNotions Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open Formalism.L2.Th1.F (cmTheta)
open Formalism.L2.Th1.GD (LocNorm)
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
namespace Formalism.L2.Ker.KS.MM
theorem _root_.solution (e : n' ≃ n) (Λ : AddSubgroup (n → ℂ)) :
    pow4 (imgLat (rx e : (n → ℂ) →ₗ[ℂ] (n' → ℂ)) Λ) = imgLat (rx (e4 e) : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n' → ℂ)) (pow4 Λ) := by
  ext z
  rw [mem_imgLat]
  constructor
  · intro hz a
    exact (mem_imgLat (rx e) Λ _).1 (hz a)
  · intro hz a
    exact (mem_imgLat (rx e) Λ _).2 (hz a)
end Formalism.L2.Ker.KS.MM
