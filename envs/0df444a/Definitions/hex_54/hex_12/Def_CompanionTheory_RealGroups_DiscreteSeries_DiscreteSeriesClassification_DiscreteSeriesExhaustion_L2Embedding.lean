-- Prove2me | Definitions.hex_54.hex_12.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_L2Embedding
-- name    : CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_L2Embedding
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-30T15:50:18.323438+00:00
-- url     : https://prove2.me/theorems/54123894-7146-54c8-8474-eccaaea01353
-- title:
--   L2 Embedding
-- statement:
--   Definitions and structural lemmas for L2 Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/L2Embedding.lean

import Definitions.hex_86.hex_c6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_IsSimpleTriv
import Definitions.hex_f7.hex_db.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKMultOneP
import Definitions.hex_3f.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EqZeroOfDatumEmbeddingEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace CompanionTheory.RgExh
open Formalism.REAL (GlRel IsUnitary KHighest IsWeight)
open CompanionTheory.D.LK (IsKMod LocFin IsMin)
variable {n : ℕ}
def L2Embedding (ε : Fin n → Bool) (X : GMod n) : Prop :=
  ∀ u : X.V, u ≠ 0 → ∃ c : X.V →ₗ[ℂ] ReciprocityTheory.ChartRestriction.DS.smD ε (ReciprocityTheory.ChartRestriction.DS.rreg ε),
    (∀ a b x, c (X.E a b x) = ReciprocityTheory.ChartRestriction.DS.smE ε (ReciprocityTheory.ChartRestriction.DS.rreg ε) a b (c x)) ∧ c u ≠ 0
def FarLabels (χ χ' : Fin n → ℂ) (B : ℝ) : Prop :=
  ∀ I I' : Finset (Fin n), Disjoint I I' → I.card = I'.card → (∑ i ∈ I, χ i - ∑ i ∈ I', χ i).re < 0 →
    (∑ i ∈ I, χ' i - ∑ i ∈ I', χ' i).re < -B
def Decay : Prop :=
  ∀ n : ℕ, ∃ B : ℝ, ∀ (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (D : Submodule ℂ H) (E : Fin n → Fin n → Module.End ℂ D)
    (hK : IsKMod ε σ D E) (χ : Fin n → ℂ) (ss : List (Fin n)),
    Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ → Formalism.MainNotions.S.IsIrredOn (Formalism.MainNotions.S.UJset ε) σ → Formalism.MainNotions.S.IsSqIntOn ε σ →
    HasChar ⟨D, E, hK.gl⟩ χ → GoodPath χ ss → FarLabels χ (pathEnd χ ss) B → L2Embedding ε (path ⟨D, E, hK.gl⟩ χ ss)
def IntWt (X : GMod n) : Prop := ∀ (μ : Fin n → ℝ) (x : X.V), x ≠ 0 → IsWeight X.E μ x → ∀ a, ∃ m : ℤ, μ a = m
def AlgDS (ε : Fin n → Bool) (X : GMod n) (s : Equiv.Perm (Fin n)) (mu : Fin n → ℝ) : Prop :=
  Formalism.QuantumDeterminants.IsHCParam mu ∧ (∀ a b, a < b → ε (s a) = ε (s b) → s a < s b) ∧
    IsMin (ε ∘ s) (fun a b => X.E (s a) (s b)) mu ∧
    ∃ v : X.V, v ≠ 0 ∧ KHighest (ε ∘ s) (fun a b => X.E (s a) (s b)) (PI.UpqRep.lowK (ε ∘ s) mu) v
def FarReg : Prop :=
  ∀ (n : ℕ) (C δ : ℝ), 0 < δ → ∃ N₀ : ℝ, ∀ (ε : Fin n → Bool) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (E : Fin n → Fin n → Module.End ℂ V) (hE : GlRel E) (χ : Fin n → ℂ) (N : ℝ), Nontrivial V → IsUnitary ε E →
    LocFin ε E → IntWt ⟨V, E, hE⟩ → ScalChar ⟨V, E, hE⟩ χ → N₀ ≤ N → (∀ a b, a ≠ b → δ * N ≤ |(χ a).re - (χ b).re|) →
    (∀ a, |(χ a).re| ≤ C * N ∧ |(χ a).im| ≤ C) → ∃ s mu, AlgDS ε ⟨V, E, hE⟩ s mu
end CompanionTheory.RgExh


