-- Prove2me | Definitions.hex_ae.hex_39.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_RightKTypes_CoefFam
-- name    : CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_RightKTypes_CoefFam
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-30T15:58:13.650516+00:00
-- url     : https://prove2.me/theorems/ae39098b-4048-5614-be5e-29fd3da608cd
-- title:
--   Coef Fam
-- statement:
--   Definitions and structural lemmas for Coef Fam, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/RightKTypes/CoefFam.lean

import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_7f.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_IsInLieAlgebraISmulAddConjTranspose
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
namespace CompanionTheory.RgExh.Dec.L.WyKR
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
abbrev CoefFam (X : GMod n) (I : Type) : Type := I → (X.V →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ))
def LeftExp (ε : Fin n → Bool) {X : GMod n} {I : Type} (c : CoefFam X I) : Prop :=
  ∀ i, ∃ (r : ℕ) (is : Fin r → I) (β : Fin r → S7.KG ε → ℂ) (B : ℝ), (∀ l k, ‖β l k‖ ≤ B) ∧
    ∀ (v : X.V) (g : S7.UJ ε) (k : S7.KG ε), c i v (S7.toMK k * S7.toM g) = ∑ l, β l k * c (is l) v (S7.toM g)
def ContFam (ε : Fin n → Bool) {X : GMod n} {I : Type} (c : CoefFam X I) : Prop :=
  ∀ i v, Continuous fun g : S7.UJ ε => c i v (S7.toM g)
structure KAct (ε : Fin n → Bool) (X : GMod n) : Type 1 where
  N : Type
  [ng : NormedAddCommGroup N]
  [ns : NormedSpace ℂ N]
  emb : X.V →ₗ[ℂ] N
  inj : Function.Injective emb
  ρ : S7.KG ε → Module.End ℂ X.V
  compat : ∀ k a b x, ρ k (X.E a b x) = ∑ c, ∑ d, (S7.toMK k c a * (S7.toMK k)ᴴ b d) • X.E c d (ρ k x)
  bdd : ∃ C : ℝ, ∀ k x, ‖emb (ρ k x)‖ ≤ C * ‖emb x‖
  fin : ∀ x, ∃ W : Submodule ℂ X.V, FiniteDimensional ℂ W ∧ ∀ k, ρ k x ∈ W
attribute [instance] KAct.ng KAct.ns
def RightEq {ε : Fin n → Bool} {X : GMod n} (A : KAct ε X) {I : Type} (c : CoefFam X I) : Prop :=
  ∀ i v (g : S7.UJ ε) (k : S7.KG ε), c i v (S7.toM g * S7.toMK k) = c i (A.ρ k v) (S7.toM g)
end CompanionTheory.RgExh.Dec.L.WyKR


