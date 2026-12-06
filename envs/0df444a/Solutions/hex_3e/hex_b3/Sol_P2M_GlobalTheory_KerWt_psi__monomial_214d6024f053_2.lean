-- Prove2me | solution 2 for P2M_GlobalTheory_KerWt_psi__monomial_214d6024f053
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:42:05.639074+00:00
-- url     : https://prove2.me/submissions/16fdce95-b699-4762-881f-89ace63daa27

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ee.hex_32.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_DualWeylPoint
import Definitions.hex_79.hex_7f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TensorBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ProdFinEqProdCastLE
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionUnfolded
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.KerWt
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Th1.H
open MvPolynomial Formalism.L2.DIV Formalism.GradedWeylDivisibility
variable {K : Type} [Field K] {n : ℕ} {ι : Type}
namespace GlobalTheory.KerWt
theorem _root_.solution (τ : ι) (r : Off ι n τ →₀ ℕ) (G : MvPolynomial (Fin n × Fin n) K) :
    psi' τ (monomial r G) = blockEmb K τ G * monomial (r.mapDomain Subtype.val) 1 := by
  have h : (monomial (r.mapDomain Subtype.val) 1 : Pol K ι n) = r.prod fun w e => X w.1 ^ e := by
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rw [h, psi', coe_eval₂Hom, eval₂_monomial]
  rfl
end GlobalTheory.KerWt
