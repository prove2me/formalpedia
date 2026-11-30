-- Prove2me | Definitions.hex_31.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsMeasurableSection
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsMeasurableSection
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:02:02.70206+00:00
-- url     : https://prove2.me/theorems/316079db-3b20-5920-a198-02327e744695
-- title:
--   Exists Measurable Section
-- statement:
--   Definitions and structural lemmas for Exists Measurable Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExistsMeasurableSection.lean

import Definitions.hex_fb.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SqrtDivMulEqSqrtMul
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_01.hex_de.Thm_PI_QmSandwichWork_main
import Theorems.hex_19.hex_3e.Thm_PI_QnWCellW_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.PBI
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
section coef
variable {r : ℕ} (T T' : ℝ) (Zm : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
end coef
section vecs
variable {k r : ℕ} {z' ν' : Fin (2 * r + k + 1) → ℂ}
end vecs
section main
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
end main
end
end Formalism.FourierDecayAlt.P.PBI
namespace Formalism.FourierDecayAlt.P
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt
end Formalism.FourierDecayAlt.P


