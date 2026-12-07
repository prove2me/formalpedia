-- Prove2me | solution 2 for GlobalTheory.TwU.KerMove.tPull_embH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:12:47.228425+00:00
-- url     : https://prove2.me/submissions/0cacc175-a033-4431-ab86-e5eb7c28216a

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_b1.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepComb
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_ac.hex_e3.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_FinalEq
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_9c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsLast
import Definitions.hex_5f.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLattices
import Theorems.hex_8d.hex_37.Thm_GlobalTheory_TwU_KerMove_matH_RR
import Theorems.hex_e2.hex_3d.Thm_Formalism_L2_KerInert_PullbackComparison_map_star
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.KerMove
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison Formalism.L2.KerInert.RepComb
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {a b : ℕ}
namespace GlobalTheory.TwU.KerMove
theorem _root_.solution (e : Matrix (Fin a) (Fin a) D.host.E) (e' : Matrix (Fin b) (Fin b) D.host.E) (x : Formalism.L2.Col.HomE D.host.E a b) :
    tPull D (TaylorLogMetric.tor0 D cc δ) e e' (embH (ι := D.what₂.Tau) (fun τ => TaylorLogMetric.embT D τ) δ x) =
      embH (ι := D.what₂.Tau) (fun τ => TaylorLogMetric.embT D τ) δ (RR e e' x) := by
  funext τ i j
  have h1 : (Matrix.of (fun i j => δ * TaylorLogMetric.embT D τ (RepComb.matH x i j)) : Matrix (Fin b) (Fin a) ℂ) =
      δ • (RepComb.matH x).map (TaylorLogMetric.embT D τ) := by
    ext i j; rfl
  show (Matrix.conjTranspose (e'.map (TaylorLogMetric.embT D τ)) * Matrix.of (fun i j => δ * TaylorLogMetric.embT D τ (RepComb.matH x i j)) *
    e.map (TaylorLogMetric.embT D τ) : Matrix _ _ ℂ) i j = δ * TaylorLogMetric.embT D τ (RepComb.matH (RR e e' x) i j)
  rw [h1, matH_RR, ← Matrix.star_eq_conjTranspose, PullbackComparison.map_star, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul,
    ← Matrix.map_mul]
  rfl
end GlobalTheory.TwU.KerMove
