-- Prove2me | solution 1 for Formalism.L2.Ker.KS.MM.apply_mem_imgLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:10:06.743893+00:00
-- url     : https://prove2.me/submissions/17de263d-7759-4b63-b151-0c77d8c2572e

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_1e.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated
import Definitions.hex_e1.hex_98.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualFourfoldCurveIdealLattice
import Theorems.hex_a7.hex_96.Thm_Formalism_L2_Ker_KS_MM_mem_imgLat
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
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace Formalism.L2.Ker.KS.MM
theorem _root_.solution (R : V ≃ₗ[ℂ] W) (Λ : AddSubgroup V) (x : V) : R x ∈ imgLat (R : V →ₗ[ℂ] W) Λ ↔ x ∈ Λ := by
  rw [mem_imgLat, R.symm_apply_apply]
end Formalism.L2.Ker.KS.MM
