-- Prove2me | solution 1 for GlobalTheory.KerWt.psi_monomial
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:25:38.098487+00:00
-- url     : https://prove2.me/submissions/9c26dafa-278e-4715-acd5-e88aad14bb31

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ee.hex_32.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_DualWeylPoint
import Definitions.hex_79.hex_7f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TensorBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ProdFinEqProdCastLE
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionUnfolded
import Theorems.hex_80.hex_c6.Thm_GlobalTheory_KerWt_split_pos
import Theorems.hex_ff.hex_5b.Thm_P2M_GlobalTheory_KerWt_psi_psi__ab96f9ac32ed
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.KerWt
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Th1.H
section WtVVB
open MvPolynomial Formalism.L2.DIV Formalism.GradedWeylDivisibility
variable {K : Type} [Field K] {n : ℕ} {ι : Type}
theorem psi'_monomial (τ : ι) (r : Off ι n τ →₀ ℕ) (G : MvPolynomial (Fin n × Fin n) K) :
    psi' τ (monomial r G) = blockEmb K τ G * monomial (r.mapDomain Subtype.val) 1 := by
  have h : (monomial (r.mapDomain Subtype.val) 1 : Pol K ι n) = r.prod fun w e => X w.1 ^ e := by
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rw [h, psi', coe_eval₂Hom, eval₂_monomial]
  rfl
end WtVVB
end GlobalTheory.KerWt
end
end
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
theorem solution (τ : ι) (m : ι × Fin n × Fin n →₀ ℕ) (c : K) :
    psi τ (monomial m c) = monomial (rOf τ m) (monomial (gOf τ m) c) := by
  have h : (monomial m c : Pol K ι n) = psi' τ (monomial (rOf τ m) (monomial (gOf τ m) c)) := by
    rw [psi'_monomial, blockEmb, rename_monomial, monomial_mul, mul_one, ← split_pos]
  rw [h, psi_psi']
