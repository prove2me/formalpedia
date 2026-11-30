-- Prove2me | Definitions.hex_6b.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsClaimSeq
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsClaimSeq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-25T06:14:33.435275+00:00
-- url     : https://prove2.me/theorems/6bf94d96-611a-421d-ac8c-cf130c7551f9
-- title:
--   Statements Claim Seq
-- statement:
--   Definitions and structural lemmas for Statements Claim Seq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/StatementsClaimSeq.lean

import Mathlib
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
def ClaimSeq.Statement : Prop :=
  ∀ (k : Type u) [Field k] (Ω : Type w) [Field Ω] [Algebra k Ω] (N : ℕ) (x : Fin (N + 1) → Ω)
    (T : StepData k x),
    ∃ Jg : FinGradedSub (S := k) (x := x) Ω,
      (∀ c : ℤ, Jg.piece c = Submodule.span k {z | ∃ (f : Poly k N) (e : ℕ), f ∈ T.J ∧
        f.IsHomogeneous e ∧ (e : ℤ) = c ∧ z = aeval x f}) ∧
      ∀ (b : ℕ) (c : ℤ) (I : Chart x) (z : Ω),
        z ∈ ((Jg.tildeSys 0).twist ((T.L.pow (b + 1)).twist (twistSys k x c))).sub I ↔
          ∃ y ∈ ((T.L.pow b).twist (twistSys k x (c + T.c₁))).sub I, z = T.si * y
end
end GroundTheory.Heights₂.Heights.Kleiman


