-- Prove2me | solution 1 for GlobalTheory.RealWeil.blk_comm_mM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:46:13.636468+00:00
-- url     : https://prove2.me/submissions/d770de8d-3f3e-4284-8b45-129d7cf34529

import Mathlib
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_0e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSmoothOfWeakDerivativeClosedSetStatement
import Definitions.hex_0f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionUnitaryGroupHermitianStatement
import Definitions.hex_fa.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralEqOfNorms
import Theorems.hex_0a.hex_fe.Thm_GlobalTheory_OrientedHeis_compAt_mt_mul_inv
import Theorems.hex_96.hex_34.Thm_GlobalTheory_RealWeil_mM_apply
import Theorems.hex_17.hex_ff.Thm_GlobalTheory_WeilVacMove_compAt_mt_inv_mul
import Theorems.hex_12.hex_b6.Thm_GlobalTheory_WeilVacMove_compAt_mt_mul_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ContDiff ComplexOrder BoundedContinuousFunction
open GlobalTheory GlobalTheory.RealWeil
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
open Classical
namespace GlobalTheory.RealWeil
theorem _root_.solution {sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ}
    {sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ} {g : GA D S} {k : GA D T}
    (cS : ∀ τ, sS τ * compAt θ τ (Formalism.L2.Theta.mt S g) = compAt θ τ (Formalism.L2.Theta.mt S g) * sS τ)
    (cT : ∀ τ, sT τ * compAt θ τ (Formalism.L2.Theta.mt T k) = compAt θ τ (Formalism.L2.Theta.mt T k) * sT τ) :
    blk sT sS * mM θ S T (g, k) = mM θ S T (g, k) * blk sT sS := by
  rw [mM_apply, blk_mul, blk_mul]
  congr 1 <;> funext τ
  · exact cT τ
  · have h1 := GlobalTheory.WeilVacMove.compAt_mt_mul_inv θ τ S g
    have h2 := GlobalTheory.WeilVacMove.compAt_mt_inv_mul θ τ S g
    calc _ = compAt θ τ (Formalism.L2.Theta.mt S g⁻¹) * (sS τ * compAt θ τ (Formalism.L2.Theta.mt S g)) *
          compAt θ τ (Formalism.L2.Theta.mt S g⁻¹) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = _ := by rw [cS τ, ← Matrix.mul_assoc, h2, Matrix.one_mul]
end GlobalTheory.RealWeil
