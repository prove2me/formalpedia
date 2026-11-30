-- Prove2me | Definitions.hex_30.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCBlk
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCBlk
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T09:11:38.098571+00:00
-- url     : https://prove2.me/theorems/306edbec-3a1c-59a5-bb14-c77facf5931b
-- title:
--   PBCBlk
-- statement:
--   Definitions and structural lemmas for PBCBlk, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCBlk.lean

import Definitions.hex_af.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCStmt
import Definitions.hex_b3.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstNormRealNonneg
import Definitions.hex_54.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairingTriangular
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_e2.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsdFormConjRewrite
import Definitions.hex_7b.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelSizesJointMean
import Definitions.hex_97.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualCovolumeChangeOfVariables
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_88.hex_0e.Def_Formalism_LatticeRigidity_HeightMinimum_SqrtAbsNormLeProd
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.PBC.GlobalTheory
open Formalism.FourierDecayAlt Finset Filter Topology NumberField MeasureTheory
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {Wp Wq : InfinitePlace E → Type} [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
def Qe (S : C.HidaSetting E Wp Wq) : J.CV E ≃ₗ[ℝ] crystallineComparison.V S.f :=
  (WithLp.linearEquiv 2 ℝ (InfinitePlace E → ℂ)).trans (LinearEquiv.piCongrLeft' ℝ (fun _ => ℂ) S.pl.symm)
def QL (S : C.HidaSetting E Wp Wq) : J.CV E ≃L[ℝ] crystallineComparison.V S.f := (Qe S).toContinuousLinearEquiv
def eT (S : C.HidaSetting E Wp Wq) : crystallineComparison.V S.f ≃L[ℝ] J.CV E :=
  (QL S).symm.trans (Cx2.cj S).toContinuousLinearEquiv
end
end Formalism.FourierDecayAlt.P.PBC.GlobalTheory
namespace Formalism.FourierDecayAlt.P.PBC.GlobalTheory
open Formalism.FourierDecayAlt Finset Filter Topology NumberField MeasureTheory
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
end
end Formalism.FourierDecayAlt.P.PBC.GlobalTheory
namespace Formalism.FourierDecayAlt.P.PBC.GlobalTheory
open Formalism.FourierDecayAlt Finset Filter Topology NumberField MeasureTheory
open scoped ComplexConjugate nonZeroDivisors
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
end
end Formalism.FourierDecayAlt.P.PBC.GlobalTheory
namespace Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset NumberField
end Formalism.FourierDecayAlt.P.PBC


