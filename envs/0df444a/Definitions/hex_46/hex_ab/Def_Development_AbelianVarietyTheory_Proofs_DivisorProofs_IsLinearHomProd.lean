-- Prove2me | Definitions.hex_46.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLinearHomProd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLinearHomProd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:49:24.852849+00:00
-- url     : https://prove2.me/theorems/46abe187-cf79-5a44-b75f-8ec0674f9d13
-- title:
--   Is Linear Hom Prod
-- statement:
--   Definitions and structural lemmas for Is Linear Hom Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLinearHomProd.lean

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CM
noncomputable section
namespace GlobalTheory.FlatCM.HomLat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {K : Type} [Field K] [NumberField K]
  {ρ : 𝓞 K} {σ₁ : K →+* ℂ} {p q : ℕ} (X : CMObj H K ρ σ₁ p q)
def coords : Set (Fin p → E) :=
  {c | ∃ n : ℕ, 0 < n ∧ ∃ x : Fin p → 𝓞 E, (∀ a, (x a : E) = n * c a) ∧
    ∃ f : (X.A true).t.G ⟶ X.B.t.G, Serre.IsLinearHom (X.A true).t.act X.B.t.act f ∧
      f ^ n = ∏ a, ((X.A true).t.act.act (x a) ≫ phiP X a)}
def lat : Submodule (𝓞 E) (Fin p → E) := Submodule.span (𝓞 E) (coords X)
end GlobalTheory.FlatCM.HomLat
end


