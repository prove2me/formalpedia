-- Prove2me | solution 1 for GlobalTheory.KerWt.mulFun_evG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:38:56.340004+00:00
-- url     : https://prove2.me/submissions/a47333f4-4e6e-4ebb-8467-85f4ace83a0f

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ee.hex_32.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_DualWeylPoint
import Definitions.hex_79.hex_7f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TensorBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ProdFinEqProdCastLE
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionUnfolded
import Theorems.hex_6b.hex_54.Thm_GlobalTheory_KerWt_eval_frDet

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
open MvPolynomial Formalism.L2.DIV
variable {ι : Type} [Fintype ι] {a b : ℕ} {Y Y' : Type}
namespace GlobalTheory.KerWt
theorem _root_.solution {K : Type} [Field K] {fr : Y → ι → Matrix (Fin a) (Fin a) ℂ} (hdet : ∀ y τ, (fr y τ).det ≠ 0) (σ : K →+* ℂ) (sh sS : ι → ℤ) (n : ι → ℕ)
    (hn : ∀ τ, sh τ + sS τ = n τ) (P : Pol K ι a) :
    mulFun (fun y => ∏ τ, (fr y τ).det ^ sS τ) (evG fr sh σ P) = frPolyG fr (map σ P * ∏ τ, frDet ℂ a τ ^ n τ) := by
  funext y
  show (∏ τ, (fr y τ).det ^ sS τ) * ((∏ τ, (fr y τ).det ^ sh τ) * eval₂ σ (fun k : ι × Fin a × Fin a => fr y k.1 k.2.1 k.2.2) P) =
    eval (fun k : ι × Fin a × Fin a => fr y k.1 k.2.1 k.2.2) (map σ P * ∏ τ, frDet ℂ a τ ^ n τ)
  rw [map_mul, eval_map, map_prod, ← mul_assoc, ← Finset.prod_mul_distrib, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [map_pow, eval_frDet, ← zpow_add₀ (hdet y τ), add_comm, hn, zpow_natCast]
  rfl
end GlobalTheory.KerWt
