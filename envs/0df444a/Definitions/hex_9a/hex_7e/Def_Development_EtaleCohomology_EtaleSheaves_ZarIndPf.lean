-- Prove2me | Definitions.hex_9a.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_ZarIndPf
-- name    : Development_EtaleCohomology_EtaleSheaves_ZarIndPf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:48:24.761132+00:00
-- url     : https://prove2.me/theorems/9a7e8c82-6f14-5892-a659-fc2a7ae43ad3
-- title:
--   Zar Ind Pf
-- statement:
--   Definitions and structural lemmas for Zar Ind Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZarIndPf.lean

import Definitions.hex_20.hex_86.Def_Development_EtaleCohomology_EtaleSheaves_StalkGerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf
namespace LateralTheory.E.ZarIndPf
def Bij (q : ℕ) (i n : ℤ) {Y X S : Scheme.{0}} (f : Y ⟶ X) (p : X ⟶ S) (U : S.Opens) : Prop :=
  Function.Bijective (pull _ (sch.map (fO f p U)) (tw q i) n)
def InjStep : Prop := MV → Hyp → ∀ (q : ℕ) {Y X S : Scheme.{0}} (f : Y ⟶ X) (p : X ⟶ S) [CompactSpace S]
  [QuasiSeparatedSpace S] [QuasiCompact p] [QuasiSeparated p] [QuasiCompact f] [QuasiSeparated f],
  IsUnit (q : Γ(S, ⊤)) → ∀ i n : ℤ, (∀ s : S, Germ q i n f p s) →
  (∀ U : S.Opens, IsCompact (U : Set S) → Bij q i (n - 1) f p U) →
  ∀ U : S.Opens, IsCompact (U : Set S) → Function.Injective (pull _ (sch.map (fO f p U)) (tw q i) n)
def SurjStep : Prop := MV → Hyp → ∀ (q : ℕ) {Y X S : Scheme.{0}} (f : Y ⟶ X) (p : X ⟶ S) [CompactSpace S]
  [QuasiSeparatedSpace S] [QuasiCompact p] [QuasiSeparated p] [QuasiCompact f] [QuasiSeparated f],
  IsUnit (q : Γ(S, ⊤)) → ∀ i n : ℤ, (∀ s : S, Germ q i n f p s) →
  (∀ U : S.Opens, IsCompact (U : Set S) → Bij q i (n - 1) f p U) →
  (∀ U : S.Opens, IsCompact (U : Set S) → Function.Injective (pull _ (sch.map (fO f p U)) (tw q i) n)) →
  ∀ U : S.Opens, IsCompact (U : Set S) → Function.Surjective (pull _ (sch.map (fO f p U)) (tw q i) n)
def Step : Prop := MV → Hyp → ∀ (q : ℕ) {Y X S : Scheme.{0}} (f : Y ⟶ X) (p : X ⟶ S) [CompactSpace S]
  [QuasiSeparatedSpace S] [QuasiCompact p] [QuasiSeparated p] [QuasiCompact f] [QuasiSeparated f],
  IsUnit (q : Γ(S, ⊤)) → ∀ i n : ℤ, (∀ s : S, Germ q i n f p s) →
  (∀ U : S.Opens, IsCompact (U : Set S) → Bij q i (n - 1) f p U) →
  ∀ U : S.Opens, IsCompact (U : Set S) → Bij q i n f p U
end LateralTheory.E.ZarIndPf


