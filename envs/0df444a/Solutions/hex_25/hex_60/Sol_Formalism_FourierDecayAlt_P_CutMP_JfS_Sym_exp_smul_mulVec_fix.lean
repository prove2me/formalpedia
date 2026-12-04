-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.exp_smul_mulVec_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:19:56.829812+00:00
-- url     : https://prove2.me/submissions/f46fb6ad-cd07-4bdd-9c86-43d079f9d2bd

import Definitions.hex_9a.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymDefs
import Definitions.hex_e0.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymExp
import Theorems.hex_8b.hex_e2.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_exp_smul_mulVec_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JfS Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
theorem _root_.solution {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℂ) (h : X *ᵥ y = 0)
    (c : ℂ) : NormedSpace.exp (c • X) *ᵥ y = y := by
  have h2 : X *ᵥ (X *ᵥ y) = 0 := by rw [h, Matrix.mulVec_zero]
  rw [exp_smul_mulVec_sq X y h2 c, h, smul_zero, add_zero]
end Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
