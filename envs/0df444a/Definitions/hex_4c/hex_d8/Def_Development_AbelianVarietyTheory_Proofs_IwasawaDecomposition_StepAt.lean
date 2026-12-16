-- Prove2me | Definitions.hex_4c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepAt
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepAt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:44:00.499479+00:00
-- url     : https://prove2.me/theorems/4cd8d06c-61b5-5b27-a31b-4e8842a97f3b
-- title:
--   Step At
-- statement:
--   Definitions and structural lemmas for Step At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepAt.lean

import Mathlib
import Definitions.hex_51.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsPrincipalMapDifferent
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
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
namespace GlobalTheory.LocM.LatCover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
def StepAt (Z B : Mdl Y i₀) (g : Z.X ⟶ B.X) (L : Lat B) (σ : E →+* ℂ) (r : ℕ) {U : Z.X.Opens} (hU : IsAffineOpen U)
    {V : B.X.Opens} {n : ℕ} (m : Fin n → Γ(L.N.toMod, V)) (a : GL (Fin n) Γ(Z.X, U)) : Prop :=
  ∀ (k : Type) [Field k] (φ : Γ(Z.X, U) →+* k) (v : Sp (DualNumber k) ⟶ B.t.G.left)
    (hv : IsTanAtG B.t ((spMap φ ≫ hU.fromSpec) ≫ g) v) (h : ⊤ ≤ ((spMap φ ≫ hU.fromSpec) ≫ g) ⁻¹ᵁ V),
    InStep Z B σ r (spMap φ ≫ hU.fromSpec) v →
    ∀ j : Fin n, r ≤ (j : ℕ) → ∑ l, φ (a j l) * tanEv B.t hv h (L.N.incl.app V (m l)) = 0
end GlobalTheory.LocM.LatCover


