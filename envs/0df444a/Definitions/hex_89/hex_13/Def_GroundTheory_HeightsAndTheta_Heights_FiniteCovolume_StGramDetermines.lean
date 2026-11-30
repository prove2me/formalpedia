-- Prove2me | Definitions.hex_89.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StGramDetermines
-- name    : GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StGramDetermines
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-25T02:40:19.889195+00:00
-- url     : https://prove2.me/theorems/8913c965-fa51-4a27-a7e6-ff8591965310
-- title:
--   St Gram Determines
-- statement:
--   Definitions and structural lemmas for St Gram Determines, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/StGramDetermines.lean

import Mathlib
import Definitions.hex_21.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_SecondCountableTopologyArchUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
open NumberField GroundTheory.Automorphic Module Matrix Topology MeasureTheory
open scoped Pointwise ComplexOrder ENNReal
noncomputable section
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
def GramDetermines.Statement (h : HermitianForm F E W) : Prop :=
  ∀ (n : ℕ) (e e' : Fin n → W), IsLattice E (AddSubgroup.closure (Set.range e)) →
    IsLattice E (AddSubgroup.closure (Set.range e')) →
    (∀ a b, h.toSesq (e a) (e b) = h.toSesq (e' a) (e' b)) →
    ∃ γ : h.unitaryGroup, ∀ a, (γ : W ≃ₗ[E] W) (e a) = e' a
end
end GroundTheory.Heights₂.Heights.FiniteCovolume


