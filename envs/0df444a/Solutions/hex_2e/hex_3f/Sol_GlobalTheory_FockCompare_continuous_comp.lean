-- Prove2me | solution 1 for GlobalTheory.FockCompare.continuous_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:31:51.865056+00:00
-- url     : https://prove2.me/submissions/a69918a5-246f-4437-aaac-e74ecc942a2a

import Mathlib
import Definitions.hex_57.hex_16.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedKfin
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_ab.hex_13.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasSign
import Definitions.hex_47.hex_64.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FockOrthogonalDecomposition
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff ComplexOrder
open GlobalTheory GlobalTheory.FockCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
variable {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D}
namespace GlobalTheory.FockCompare
theorem _root_.solution (hθ : IsInfFam θ) (τ : D.what₂.Tau) : Continuous fun z : AE D => θ τ (infPart D z) := by
  let b := Module.finBasis D.host.F D.host.E
  let B := Algebra.TensorProduct.basis (AF D.host.F) b
  have he : (fun z : AE D => θ τ (infPart D z)) = fun z => ∑ i,
      θ τ (fstA D.host.F (B.coord i z) ⊗ₜ[D.host.F] (1 : D.host.E)) * tauE D τ (b i) := by
    funext z
    conv_lhs => rw [← B.sum_repr z]
    rw [show ∀ y, θ τ (infPart D y) = ((θ τ).comp (infPart D)).toAddMonoidHom y from fun _ => rfl, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show θ τ (infPart D _) = _
    rw [Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← (hθ τ).1, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rfl
  rw [he]
  refine continuous_finset_sum _ fun i _ => Continuous.mul ?_ continuous_const
  have h1 : Continuous (B.coord i) := IsModuleTopology.continuous_of_linearMap _
  have h2 : Continuous (fstA D.host.F) := continuous_fst
  exact (hθ τ).2.comp (h2.comp h1)
end GlobalTheory.FockCompare
