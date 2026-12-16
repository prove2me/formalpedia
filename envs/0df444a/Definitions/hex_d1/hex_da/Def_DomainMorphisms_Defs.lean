-- Prove2me | Definitions.hex_d1.hex_da.Def_DomainMorphisms_Defs
-- name    : DomainMorphisms_Defs
-- status  : Definition
-- author  : @LG
-- created : 2026-12-16T18:08:46.903078+00:00
-- url     : https://prove2.me/theorems/d1da5215-96a5-5302-a6c4-609d3b4df1e7
-- title:
--   Experimental domains and the narrowest-broader property
-- statement:
--   Models statements as a CompleteBooleanAlgebra; an ExperimentalDomain as a carrier closed under finite inf and countable sup, containing top/bot, with a countable basis (campaign-seed simplification of the paper's Def. III.5); the NarrowestBroader property of a map m (m(sX) in DY, sX <= m(sX), and m(sX) <= sY for every sY in DY with sX <= sY); and the candidateMap as the infimum of DY-statements broader than sX.
-- source:
--   https://assumptionsofphysics.org/problems/013-DomainMorphisms ; https://arxiv.org/abs/1807.07896

import Mathlib

namespace DomainMorphisms

variable (S : Type) [CompleteBooleanAlgebra S]

/-- An experimental domain: a set of statements closed under finite conjunction and
countable disjunction, containing tautology and contradiction, with a countable basis
(campaign-seed simplification of Carcassi-Aidala Def. III.5). -/
structure ExperimentalDomain where
  carrier : Set S
  top_mem : ⊤ ∈ carrier
  bot_mem : ⊥ ∈ carrier
  inf_mem : ∀ {a b}, a ∈ carrier → b ∈ carrier → a ⊓ b ∈ carrier
  iSup_mem : ∀ (f : ℕ → S), (∀ n, f n ∈ carrier) → (⨆ n, f n) ∈ carrier
  countable_basis : ∃ B : Set S, B.Countable ∧ B ⊆ carrier

/-- The narrowest-broader property: m(sX) is the narrowest statement of DY broader than sX. -/
def NarrowestBroader (DX DY : ExperimentalDomain S) (m : S → S) : Prop :=
  ∀ sX ∈ DX.carrier, m sX ∈ DY.carrier ∧ sX ≤ m sX ∧
    ∀ sY ∈ DY.carrier, sX ≤ sY → m sX ≤ sY

/-- The candidate morphism: the infimum of the DY-statements broader than sX. -/
noncomputable def candidateMap (DX DY : ExperimentalDomain S) (sX : S) : S :=
  sInf {sY | sY ∈ DY.carrier ∧ sX ≤ sY}

end DomainMorphisms


