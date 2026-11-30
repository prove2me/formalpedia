-- Prove2me | Definitions.hex_21.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisLast
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisLast
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T23:20:17.840079+00:00
-- url     : https://prove2.me/theorems/21a3aa07-2b33-511c-9346-6c4c007c28a5
-- title:
--   Imports Bis Last
-- statement:
--   Definitions and structural lemmas for Imports Bis Last, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsBisLast.lean

import Mathlib
import Definitions.hex_bf.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsGraphGenTwistBundleZero
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow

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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver GeneratesOver)
def BundlePair.Statement : Prop :=
  ∀ (S : Type) [CommRing S] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (Ω : Type) [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω) (k₀ : K) (N : ℕ) (e : ι k₀ ≃ Fin (N + 1)),
    IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase S y k₀ → ∀ γ β : K → ℤ,
      ∃ G B : Kleiman.LineBundle S (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm),
        (∀ b : ℕ, (G.twist (B.pow b)).secs = secOver S y (γ + b • β)) ∧
        ∀ (n : ℕ) (η : Fin n → Ω),
          ((∀ j, η j ∈ secOver S y β) ∧ GeneratesOver S y β η) ↔
            ((∀ j, η j ∈ B.secs) ∧
              ∀ I, Submodule.span (Kleiman.chartRing S (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm) I) (Set.range η) =
                B.sub I)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


