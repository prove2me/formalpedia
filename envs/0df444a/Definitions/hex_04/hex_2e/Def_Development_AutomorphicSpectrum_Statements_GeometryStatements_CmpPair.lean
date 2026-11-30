-- Prove2me | Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
-- name    : Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:50:00.525243+00:00
-- url     : https://prove2.me/theorems/042ef8b4-057d-53c3-9314-49a1c66eb525
-- title:
--   Cmp Pair
-- statement:
--   Definitions and structural lemmas for Cmp Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/CmpPair.lean

import Mathlib
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_RootOnFund
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Cmp
open AlgebraicGeometry CategoryTheory NumberField Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
def CmpPair : Prop :=
  ∀ (II : IntersectionSystem), IsFullIntersectionSystem II →
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l)
    (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (g : HostAut H) (Φ : Xo.X ≅ Xo.X)
    (_ : SABMap (twistSAB Xo.univ.t g) Xo.univ.t Φ.hom) (π : CMType H ≃ CMType H) (S : Finset ℕ) (n : ℕ)
    (M M' : Top.RootModel (CMType H) (D.p + D.q)) (T : HodgeTie Y S n M) (T' : HodgeTie Y S n M'),
    Mono (spMap β) → Φ.hom ≫ Xo.s = Xo.s → (∀ τ, (π τ).1 = τ.1.comp g.σ.toRingHom) →
    IsImageCpt Φ T.A T'.A → (∀ p ∈ S, T'.A.R p = T.A.R p) →
    ∀ w : Fin (Top.dimFl (CMType H) (D.p + D.q) + 1) → CMType H × Fin (D.p + D.q),
      Tendsto (fun t => II _ _ M.P _ (fun j => M.x t (w j)) / M.δ -
        II _ _ M'.P _ (fun j => M'.x t (π (w j).1, (w j).2)) / M'.δ) (𝓝[>] 0) (𝓝 0)
end GlobalTheory.CompanionTheory.Ar.Cmp


