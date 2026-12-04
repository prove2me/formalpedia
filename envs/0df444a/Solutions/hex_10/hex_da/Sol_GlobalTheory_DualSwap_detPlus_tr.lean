-- Prove2me | solution 1 for GlobalTheory.DualSwap.detPlus_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:40:29.410282+00:00
-- url     : https://prove2.me/submissions/d65d785a-7f4c-485e-9ff2-d33a1745563b

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_fa.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualGOfGQ
import Definitions.hex_bf.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionInvariantRationalTargetStatement
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionAutomorphySourceGroup
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DualSwap
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
namespace GlobalTheory.DualSwap
theorem _root_.solution {m n : ℕ} (sS a : Matrix (Fin n) (Fin n) ℂ) (sT b : Matrix (Fin m) (Fin m) ℂ) :
    detPlus sTᵀ sSᵀ bᵀ aᵀ = detPlus sS sT a b := by
  unfold detPlus
  have hk : ∀ (x : Matrix (Fin n) (Fin n) ℂ) (y : Matrix (Fin m) (Fin m) ℂ),
      Matrix.kroneckerMap (· * ·) x y =
        (Matrix.kroneckerMap (· * ·) y x).submatrix (Equiv.prodComm (Fin n) (Fin m)) (Equiv.prodComm (Fin n) (Fin m)) :=
    fun x y => Matrix.ext fun _ _ => mul_comm _ _
  rw [← Matrix.det_submatrix_equiv_self (Equiv.prodComm (Fin n) (Fin m)) (_ + _), hk sSᵀ, hk aᵀ,
    ← Matrix.submatrix_one_equiv (Equiv.prodComm (Fin n) (Fin m))]
  congr 1
  exact congrArg₂ (· + ·) (congrArg ((1 / 2 : ℂ) • ·) (Matrix.submatrix_mul_equiv
    (1 + Matrix.kroneckerMap (· * ·) sT sSᵀ) (Matrix.kroneckerMap (· * ·) b aᵀ) _ (Equiv.prodComm (Fin n) (Fin m)) _)) rfl
end GlobalTheory.DualSwap
