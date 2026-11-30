-- Prove2me | Definitions.hex_53.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemChartSecOverOfMem
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemChartSecOverOfMem
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T23:20:07.800364+00:00
-- url     : https://prove2.me/theorems/53c56451-ecdc-518d-a7aa-24c9959a43e9
-- title:
--   Mem Chart Sec Over Of Mem
-- statement:
--   Definitions and structural lemmas for Mem Chart Sec Over Of Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MemChartSecOverOfMem.lean

import Mathlib
import Definitions.hex_bf.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsGraphGenTwistBundleZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver)
variable (S : Type) [CommRing S] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
  [Algebra S Ω]
def chartSecOver (y : (Σ k, ι k) → Ω) (k₀ : K) {N : ℕ} (e : ι k₀ ≃ Fin (N + 1)) (δ : K → ℤ)
    (I : Kleiman.Chart (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm)) : Set Ω :=
  {t | ∃ n : ℕ, Kleiman.xProd I ^ n * t ∈
    secOver S y (δ + ((n * I.1.card : ℕ) : ℤ) • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀)}
def ChartSecMul.Statement : Prop :=
  ∀ (S : Type) [CommRing S] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (Ω : Type) [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω) (k₀ : K) (N : ℕ) (e : ι k₀ ≃ Fin (N + 1)),
    IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase S y k₀ → ∀ (γ β : K → ℤ)
      (I : Kleiman.Chart (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm)),
      (Submodule.span (Kleiman.chartRing S (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm) I)
          (chartSecOver S y k₀ e γ I * chartSecOver S y k₀ e β I) : Set Ω) =
        chartSecOver S y k₀ e (γ + β) I
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


