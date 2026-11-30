-- Prove2me | Definitions.hex_84.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualExistence_Development
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualExistence_Development
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T03:24:01.537804+00:00
-- url     : https://prove2.me/theorems/8417e1e1-6ab6-4571-82ed-70e6652145a0
-- title:
--   Development
-- statement:
--   Definitions and structural lemmas for Development, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeightDualExistence/Development.lean

import Definitions.hex_8f.hex_39.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.UnitaryGroupMassFormula.AlgWtDualEx
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP
def IrrDual : Prop :=
  ∀ (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V), ρ.IsIrreducible → ρ.dual.IsIrreducible
section
variable (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ)
def Match (γ : GQ L n) (γ₀ : GL (Fin n) L) : Prop :=
  (((γ : GAf L n) : GL (Fin n) (AL L)) : Matrix (Fin n) (Fin n) (AL L)) =
    (γ₀ : Matrix (Fin n) (Fin n) L).map (Algebra.TensorProduct.includeLeftRingHom)
def UnitaryOfMatch : Prop := ∀ (γ : GQ L n) (γ₀ : GL (Fin n) L), Match L n γ γ₀ → γ₀ ∈ GQ0 L n
def ConjEmb : Prop := ∀ (τ : L →+* ℂ) (x : L),
  τ ((IsCMField.complexConj L : L →+* L) x) = ComplexEmbedding.conjugate τ x
def AlgDual : Prop := ∀ a : AlgWt L n, IsAlgWeight L n a.ρ.dual
def AlgDualCore : Prop := UnitaryOfMatch L n → ConjEmb L → AlgDual L n
variable {L n}
theorem finDim (a : AlgWt L n) : FiniteDimensional ℂ a.W := by
  first
    | exact a.alg.1
    | (have h := a.alg; unfold Formalism.AUTREP.IsAlgWeight at h; exact h.1)
def dualWt (a : AlgWt L n) (h2 : AlgDual L n) (h3 : IrrDual) : AlgWt L n where
  W := Module.Dual ℂ a.W
  ρ := a.ρ.dual
  alg := h2 a
  irr := by
    have := finDim a
    exact h3 _ _ a.ρ a.irr
end
end PI.UnitaryGroupMassFormula.AlgWtDualEx


