-- Prove2me | solution 1 for Formalism.L2.Ker.KS.MM.thMMX_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:34:07.560685+00:00
-- url     : https://prove2.me/submissions/76d3447a-173d-4105-aeb0-d571b5e4b4a1

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_1e.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated
import Definitions.hex_e1.hex_98.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualFourfoldCurveIdealLattice
import Theorems.hex_ec.hex_36.Thm_Formalism_L2_Ker_KS_MM_lamMX_eq
import Theorems.hex_b5.hex_aa.Thm_Formalism_L2_Ker_KS_MM_isom_rx
import Theorems.hex_0b.hex_29.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_stdOK
import Theorems.hex_0e.hex_5b.Thm_Formalism_L2_Ker_Base_stdOK
import Theorems.hex_f5.hex_c9.Thm_Formalism_L2_Ker_Base_thMM_spec
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_8d.hex_09.Thm_Formalism_L2_Th1_H_alphaQRules
import Theorems.hex_e8.hex_0c.Thm_Formalism_L2_Th1_H_thIsom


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
variable {D : D7} {X : Fields} (s : Seam D X) {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ)
namespace Formalism.L2.Ker.KS.MM
theorem _root_.solution (hcc : TaylorLogMetric.IsCurveIdeal D cc) (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) :
    thMMX s B ∈ Th (matH (hOne B.L X.Tau)) (alphaQ (Real.sqrt D.host.d / 2) (matH (hOne B.L X.Tau))) (lamMX s B) := by
  rw [lamMX_eq, thIsom _ _ _ _ (rx s.iT) (isom_rx s B)]
  have h1 : (fun v => thMMX s B (rx s.iT v)) = B.thMM := by
    funext v
    show B.thMM ((rx s.iT).symm (rx s.iT v)) = B.thMM v
    rw [LinearEquiv.symm_apply_apply]
  have h2 : (fun v => alphaQ (Real.sqrt D.host.d / 2) (matH (hOne B.L X.Tau)) (rx s.iT v)) =
      alphaQ (Real.sqrt D.host.d / 2) (matH (hOne B.L D.what₂.Tau)) := by
    funext v
    exact alphaQRules.1 _ _ _ _ _ (isom_rx s B) _ v
  rw [h1, h2]
  exact (B.thMM_spec (B.stdOK hcc hδ)).1
end Formalism.L2.Ker.KS.MM
