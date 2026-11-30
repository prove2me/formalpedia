-- Prove2me | Definitions.hex_34.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_RayGenVanishSt
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_RayGenVanishSt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T11:46:50.71065+00:00
-- url     : https://prove2.me/theorems/3469aa64-a026-5f6f-9d96-13d46c6acdc8
-- title:
--   Ray Gen Vanish St
-- statement:
--   Definitions and structural lemmas for Ray Gen Vanish St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/RayGenVanishSt.lean

import Mathlib
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (cechHc quotPart mIdealOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (IsModelWithBase IsGenerated baseDeg pnPt isModelWithBase_pnPt
  veryAmple_pnPt)
def RayGenVanish.Statement : Prop :=
  ∀ (F : Type) [Field F] (K : Type) [Fintype K] [LinearOrder K] (ι : K → Type) [∀ k, Fintype (ι k)]
    [∀ k, LinearOrder (ι k)] (Ω : Type) [Field Ω] [Algebra F Ω] (y : (Σ k, ι k) → Ω) (k₀ : K),
    IsModelWithBase F y k₀ → ∀ β : K → ℤ, IsGenerated F y β → ∀ e : K → ℤ,
      ∃ c₀ : ℕ, ∀ n c : ℕ, c₀ ≤ c →
        Subsingleton (cechHc ι (fun δ => quotPart F (mIdealOver F y) (δ + e)) (n • β + c • baseDeg k₀) 1)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


