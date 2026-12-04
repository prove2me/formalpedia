-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLB.ddp_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:41:44.527443+00:00
-- url     : https://prove2.me/submissions/2892a5e9-0007-46d7-a1d1-651e9b7026cb

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_5a.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactSupportFacts
import Definitions.hex_d9.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseCutoffIsTruncation
import Definitions.hex_e5.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComposeDifferentialOperators
import Definitions.hex_a6.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFVpic
import Definitions.hex_0c.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumPairAtStarMul
import Definitions.hex_b7.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftClosedUnderOperations
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_ea.hex_69.Thm_NFOne_nf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLB
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.TLB
theorem _root_.solution (D : B.RealPlaceData k r Wp Wq) {nf : ℕ} {fib : Fin nf → B.Mat k r → C6.EndH Wp Wq}
    {L : Finset (Fin (r + 2))} {o κ o' κ' : ℕ} {Θ : B.DiffOp k r Wp Wq} (h : C6.InDDPlus D fib L o κ Θ)
    (ho : o ≤ o') (hκ : κ ≤ κ') : C6.InDDPlus D fib L o' κ' Θ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun T hT => ?_⟩
  obtain ⟨P, a, b, c, es, ⟨q, hq, hPq⟩, hab, hlen, hlie, hcoef⟩ := h3 T hT
  exact ⟨P, a, b, c, es, ⟨q, hq.trans hκ, hPq⟩, hab, hlen.trans ho, hlie, hcoef⟩
end Formalism.FourierDecayAlt.P.TLB
