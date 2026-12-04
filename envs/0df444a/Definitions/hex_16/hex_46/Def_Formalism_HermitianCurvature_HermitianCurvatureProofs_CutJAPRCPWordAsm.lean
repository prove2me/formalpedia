-- Prove2me | Definitions.hex_16.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPWordAsm
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPWordAsm
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T11:56:24.992505+00:00
-- url     : https://prove2.me/theorems/1646e186-c91b-532f-8971-d57077e9c56a
-- title:
--   Cut JAPRCPWord Asm
-- statement:
--   Definitions and structural lemmas for Cut JAPRCPWord Asm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRCPWordAsm.lean

import Definitions.hex_a1.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCoreCut
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_d6.hex_44.Thm_Formalism_FourierDecayAlt_P_Qx5_VecRel_cov

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q NumberField
open scoped ComplexConjugate Matrix
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace WA
variable {k r : ℕ}
def Kl (Z : Q.Mx k r) : Prop :=
  ∀ a : Fin r, Z *ᵥ bvec (eI k r a) = 0 ∧ Z *ᵥ bvec (esI k r a) = 0 ∧
    Zᴴ *ᵥ bvec (eI k r a) = 0 ∧ Zᴴ *ᵥ bvec (esI k r a) = 0
end WA
namespace WA
variable {k r : ℕ}
end WA
namespace WA
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end WA
namespace WA
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
section cov
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
end cov
end WA
namespace WA
section psv
variable {TT : ℝ}
variable (hPS : PSCalc) (hT : 0 < TT) {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
include hPS hT
end psv
end WA
end
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP


