-- Prove2me | Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CMTypeEmbeddings
-- name    : Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CMTypeEmbeddings
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:12:18.560273+00:00
-- url     : https://prove2.me/theorems/335f11b5-b429-52b0-8f4b-bbd006fe2e64
-- title:
--   CMType Embeddings
-- statement:
--   Definitions and structural lemmas for CMType Embeddings, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/CMTypeEmbeddings.lean

import Mathlib
import Definitions.hex_8f.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WdOfMono0L
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.L2.Host NumberField IsDedekindDomain
def hcSigma {R : Ranks} (P : HCParam R) : Multiset ℂ :=
  (Finset.univ : Finset (Fin (R.k - 1))).val.map (fun i => ((P.v i : ℚ) : ℂ)) +
    (Finset.univ : Finset (Fin R.m)).val.map (fun j => -((P.b j : ℚ) : ℂ))
def embTau (D : D7) (τ : D.what₂.Tau) : D.host.E →+* ℂ := embPsi D.host (D.eTau τ)
def embTauBar (D : D7) (τ : D.what₂.Tau) : D.host.E →+* ℂ := (starRingEnd ℂ).comp (embTau D τ)
def IsCuspParam (D : D7) (S : GlobalTheory.HeightCounting.RowSide D) (σ : D.what₂.FT) (π : D.naut.CG D.R.r) : Prop :=
  D.naut.csd π ∧
  D.naut.ralg π ∧
  (∀ w : PlE D.host, IsSplitPl D.host w → D.naut.locG π w = S.locR σ w) ∧
  (∀ w : PlE D.host, ¬ IsSplitPl D.host w → D.naut.unr (D.naut.locG π w)) ∧
  (∀ w : PlE D.host, IsSplitPl D.host w → (∀ k : Fin 2, w ∉ placesOver D.host.E (D.host.g k)) →
    D.naut.unr (D.naut.locG π w)) ∧
  (∀ τ : D.what₂.Tau, D.naut.infG π (embTau D τ) = hcSigma (D.hc τ) ∧
    D.naut.infG π (embTauBar D τ) = (hcSigma (D.hc τ)).map (fun z => -z))
def GoodRowCuspParam (D : D7) (S : GlobalTheory.HeightCounting.RowSide D) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ D.R.m → ∀ σ : D.what₂.FT, D.what₂.isot j σ ≠ ⊥ → D.nd.goodRow σ →
    ∃ π : D.naut.CG D.R.r, IsCuspParam D S σ π
end GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings
end


