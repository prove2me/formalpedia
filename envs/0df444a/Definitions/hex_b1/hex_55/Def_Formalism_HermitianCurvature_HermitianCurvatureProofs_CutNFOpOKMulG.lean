-- Prove2me | Definitions.hex_b1.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFOpOKMulG
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFOpOKMulG
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T15:23:40.507979+00:00
-- url     : https://prove2.me/theorems/b155b3e5-12eb-5f95-988f-ac9afbaa7fb4
-- title:
--   Cut NFOp OKMul G
-- statement:
--   Definitions and structural lemmas for Cut NFOp OKMul G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFOpOKMulG.lean

import Definitions.hex_1b.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDom
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants
noncomputable section
def NFOpOKMulG : Prop :=
  ∀ C : ℝ, ∃ C' : ℝ, ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq)
    (N : ℕ) (Th : B.DiffOp P.k P.r Wp Wq), NFOpOK C p N Th →
      ∃ Th' : B.DiffOp P.k P.r Wp Wq, NFOpOK C' p N Th' ∧
        ∀ (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (g : B.Mat P.k P.r),
          B.opApply Th' F g = ((Gf P.k P.r p.T.base.z p.T.base.z' g ^ N : ℝ) : ℂ) • B.opApply Th F g
end
end Formalism.FourierDecayAlt.P.CutBP


