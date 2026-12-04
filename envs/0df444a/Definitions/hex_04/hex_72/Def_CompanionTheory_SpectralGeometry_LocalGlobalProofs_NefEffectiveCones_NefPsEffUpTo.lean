-- Prove2me | Definitions.hex_04.hex_72.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_NefEffectiveCones_NefPsEffUpTo
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_NefEffectiveCones_NefPsEffUpTo
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T06:17:12.856011+00:00
-- url     : https://prove2.me/theorems/047267ea-37e1-5baf-86a9-7df525b74ea1
-- title:
--   Nef Ps Eff Up To
-- statement:
--   Definitions and structural lemmas for Nef Ps Eff Up To, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/NefEffectiveCones/NefPsEffUpTo.lean

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Twist
namespace GlobalTheory.CompanionTheory.NefKleiman
def NefPsEffUpTo (k : Type) [Field k] (d : ℕ) : Prop :=
  ∀ (V : Scheme.{0}) [IsIntegral V] [Algebra k Γ(V, ⊤)], IsProjOver (strHom k V) →
    topologicalKrullDim V ≤ (d : WithBot ℕ∞) → ∀ N : LB V, IsNef k N → IsPsEff N
end GlobalTheory.CompanionTheory.NefKleiman


