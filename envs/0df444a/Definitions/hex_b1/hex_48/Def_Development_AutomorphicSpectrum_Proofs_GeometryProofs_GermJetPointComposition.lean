-- Prove2me | Definitions.hex_b1.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermJetPointComposition
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermJetPointComposition
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T10:07:14.279722+00:00
-- url     : https://prove2.me/theorems/b1481028-2727-540e-8f82-de1545ee101e
-- title:
--   Germ Jet Point Composition
-- statement:
--   Definitions and structural lemmas for Germ Jet Point Composition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GermJetPointComposition.lean

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Coc.JetPts
section
variable {X0 : Scheme.{0}} {k : Type} [Field k] (x : Sp k ⟶ X0)
def trJ (κ : Type) {n M : ℕ} (h : n ≤ M) : Jet k κ M →ₐ[k] Jet k κ n :=
  Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right (by omega))
end
section
variable {k : Type} [Field k] {d : ℕ}
end
end GlobalTheory.CompanionTheory.Ar.Coc.JetPts


