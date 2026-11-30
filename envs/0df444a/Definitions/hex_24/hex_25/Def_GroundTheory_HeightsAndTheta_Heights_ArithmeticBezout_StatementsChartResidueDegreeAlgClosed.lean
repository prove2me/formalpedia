-- Prove2me | Definitions.hex_24.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChartResidueDegreeAlgClosed
-- name    : GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChartResidueDegreeAlgClosed
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:26:24.388584+00:00
-- url     : https://prove2.me/theorems/2425c775-3ba5-54f2-b063-9c8d11b90e12
-- title:
--   Statements Chart Residue Degree Alg Closed
-- statement:
--   Definitions and structural lemmas for Statements Chart Residue Degree Alg Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/StatementsChartResidueDegreeAlgClosed.lean

import Mathlib
import Definitions.hex_bb.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_SectionLineAnyField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
def ChartResidueDegreeAlgClosed.Statement : Prop :=
  ∀ (F : Type) [Field F] [IsAlgClosed F] (n e : ℕ) (I W : Ideal (MvPolynomial (Fin n) F))
    (f : MvPolynomial (Fin (e + 1) × Fin n) F) (t u : Fin n → F)
    (q : MvPolynomial (Fin e × Fin n) F) (p : Ideal (MvPolynomial (Fin e × Fin n) F)) [p.IsPrime],
    IsProjPrime I → IsChowForm I (e + 1) f → linForm u ∉ I → Prime q → p = Ideal.span {q} →
      ¬ q ∣ specFirst f t → W ∈ relComps (I ⊔ Ideal.span {linForm u}) → q ∈ incIdeal W e →
        linForm t ∉ W →
          Module.length (Localization.AtPrime p) (ChartLoc I t e p ⧸ chartIdeal I t e p W) = 1
end
end GroundTheory.Heights₂.Heights


