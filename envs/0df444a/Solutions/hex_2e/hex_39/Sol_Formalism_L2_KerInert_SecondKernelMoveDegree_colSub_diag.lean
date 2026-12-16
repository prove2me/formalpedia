-- Prove2me | solution 1 for Formalism.L2.KerInert.SecondKernelMoveDegree.colSub_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:22:38.161476+00:00
-- url     : https://prove2.me/submissions/83d5a063-857f-49f0-a5b4-b60e0a065966

import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_1a.hex_3d.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_K2Hermitian
import Definitions.hex_9a.hex_b8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceIffAdditiveMapsExist
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_01.hex_9d.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelMoveDegree
import Theorems.hex_aa.hex_f4.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_aeval
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SecondKernelMoveDegree
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.KerInert.K2 Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelSeries
  Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelHermitian
open MvPolynomial
variable {D : D7}
namespace Formalism.L2.KerInert.SecondKernelMoveDegree
theorem _root_.solution {N : ℕ} (d : D.what₂.Tau → ℂ) :
    colSub (fun τ' => Matrix.diagonal fun _ : Fin N => d τ') =
      aeval (fun k : GL3Theta.FrV D N => C (d k.1) * X k) := by
  apply MvPolynomial.algHom_ext
  intro k
  rw [colSub, aeval_X, aeval_X, Finset.sum_eq_single k.2.2]
  · rw [Matrix.diagonal_apply_eq]
  · intro r _ hr
    rw [Matrix.diagonal_apply_ne _ hr, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
end Formalism.L2.KerInert.SecondKernelMoveDegree
