-- Prove2me | Definitions.hex_37.hex_94.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_DoubleTransferAlt
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_DoubleTransferAlt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:10:44.986719+00:00
-- url     : https://prove2.me/theorems/3794abdf-04e1-5427-949c-99acc0abe9e5
-- title:
--   Double Transfer Alt
-- statement:
--   Definitions and structural lemmas for Double Transfer Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/ClosedOrbitPieces/DoubleTransferAlt.lean

import Definitions.hex_46.hex_1b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_PieceTop
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial PositivityTheory.PfBern.Frob
namespace PositivityTheory.RgUd.TP.Desc.Piece.Tr
def DoubleTransfer : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (H₁ H₂ : Subgroup G) [LocallyCompactSpace H₁] [LocallyCompactSpace H₂], IsClosed (H₁ : Set G) →
    IsClosed (H₂ : Set G) → IsUnimod G → IsUnimod H₁ → IsUnimod H₂ →
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
      [MulAction G X] [ContinuousSMul G X] (p₁ : X → G ⧸ H₁) (p₂ : X → G ⧸ H₂), Continuous p₁ → Continuous p₂ →
      ∀ (hp₁ : ∀ (g : G) (x : X), p₁ (g • x) = g • p₁ x) (hp₂ : ∀ (g : G) (x : X), p₂ (g • x) = g • p₂ x)
        (C : Set X), IsClosed C → (∀ g : G, ∀ x ∈ C, g • x ∈ C) →
        (∀ E ∈ eqvF hp₂ ((1 : G →* ℂˣ).comp H₂.subtype), SupportedIn E (Subtype.val ⁻¹' C)) →
        ∀ E ∈ eqvF hp₁ ((1 : G →* ℂˣ).comp H₁.subtype), SupportedIn E (Subtype.val ⁻¹' C)
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def OrbHom : Prop :=
  ∀ (N : ℕ) (A : Type) [CommRing A] [Algebra k A] [FiniteDimensional k A], IsReduced A →
    ∀ ρ ρ' : A →ₐ[k] Matrix (Fin N) (Fin N) k, (∀ e : A, IsIdempotentElem e → (ρ e).rank = (ρ' e).rank) →
      ∃ g : GL (Fin N) k, ∀ a, ρ' a = g.val * ρ a * g⁻¹.val
def OrbClosed : Prop :=
  ∀ (N r : ℕ) (A : Type) [CommRing A] [Algebra k A] [FiniteDimensional k A], IsReduced A →
    ∀ (b : Fin r → A), Submodule.span k (Set.range b) = ⊤ → ∀ ρ₀ : A →ₐ[k] Matrix (Fin N) (Fin N) k,
      IsClosed {w : Fin r → Matrix (Fin N) (Fin N) k | ∃ g : GL (Fin N) k, ∀ i, w i = g.val * ρ₀ (b i) * g⁻¹.val}
end PositivityTheory.RgUd.TP.Desc.Piece.Tr


