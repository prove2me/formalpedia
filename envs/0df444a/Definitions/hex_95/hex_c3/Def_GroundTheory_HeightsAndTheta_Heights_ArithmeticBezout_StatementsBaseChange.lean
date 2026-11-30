-- Prove2me | Definitions.hex_95.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsBaseChange
-- name    : GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsBaseChange
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:31:28.608634+00:00
-- url     : https://prove2.me/theorems/95c36947-ba07-4d81-82f2-e54b0b1d022d
-- title:
--   Statements Base Change
-- statement:
--   Definitions and structural lemmas for Statements Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/StatementsBaseChange.lean

import Mathlib
import Definitions.hex_f0.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_Statements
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
def RadicalBaseChange.Statement : Prop :=
  ∀ (K L : Type) [Field K] [PerfectField K] [Field L] (σ : K →+* L) (ι : Type)
    (I : Ideal (MvPolynomial ι K)), I.IsRadical → (I.map (MvPolynomial.map σ)).IsRadical
def ChowFormExtend.Statement : Prop :=
  ∀ (K L : Type) [Field K] [PerfectField K] [Field L] (σ : K →+* L) (n k : ℕ)
    (I : Ideal (MvPolynomial (Fin n) K)) (f : MvPolynomial (Fin k × Fin n) K),
    IsChowForm I k f → IsChowForm (I.map (MvPolynomial.map σ)) k (MvPolynomial.map σ f)
def ChowFormReduced.Statement : Prop :=
  ∀ (F : Type) [Field F] (n k : ℕ) (J : Ideal (MvPolynomial (Fin n) F))
    (h : MvPolynomial (Fin k × Fin n) F),
    IsHomogIdeal J → J.IsRadical → IsChowForm J k h → IsChowFormCycle (fundCycle J) k h
end
end GroundTheory.Heights₂.Heights


