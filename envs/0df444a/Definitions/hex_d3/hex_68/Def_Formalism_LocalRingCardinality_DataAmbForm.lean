-- Prove2me | Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
-- name    : Formalism_LocalRingCardinality_DataAmbForm
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T13:38:40.649165+00:00
-- url     : https://prove2.me/theorems/d368ca63-4672-5714-a55f-db2b77f7d112
-- title:
--   Data Amb Form
-- statement:
--   Definitions and structural lemmas for Data Amb Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataAmbForm.lean

import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions
open NumberField
def DV.Used (D : D7) (μ : D.what₂.Tup) : Prop :=
  μ = D.what₂.mu0 ∨ μ = D.what₂.muStar ∨ μ = D.what₂.muStar' ∨ ∃ w, μ = D.what₂.muAt w
structure AmbForm (D : D7) {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
    [FiniteDimensional ℂ EE] (S : RowSide D EE) where

  MtH : D.what₂.Tup → HLat D.what₂.LL

  jAmb : ∀ μ, (MtH μ).V →ₛₗ[D.what₂.embLL] S.Amb μ
  MtH_good : ∀ μ, DV.Used D μ → (MtH μ).Good
  jAmb_basis : ∀ μ, DV.Used D μ → LinearIndependent ℂ (fun i => jAmb μ ((MtH μ).b i)) ∧
    Submodule.span ℂ (Set.range (fun i => jAmb μ ((MtH μ).b i))) = ⊤

  jAmb_lat : ∀ μ, DV.Used D μ → ∀ x, x ∈ (MtH μ).L ↔ ∃ c : S.Amb μ → 𝓞 D.what₂.LL,
    jAmb μ x = ∑ v ∈ (S.Mtilde μ).gen, D.what₂.embLL ((c v : 𝓞 D.what₂.LL) : D.what₂.LL) • v

  jAmb_gen : ∀ μ, DV.Used D μ → ∀ v ∈ (S.Mtilde μ).gen, v ∈ Set.range (jAmb μ)

  jAmb_norm : ∀ μ, DV.Used D μ → ∀ x,
    Formalism.HermitianLatticesTheory.normAt (MtH μ).b (MtH μ).X (InfinitePlace.mk D.what₂.embLL) x = ‖jAmb μ x‖
end Formalism.BasicNotions
end


