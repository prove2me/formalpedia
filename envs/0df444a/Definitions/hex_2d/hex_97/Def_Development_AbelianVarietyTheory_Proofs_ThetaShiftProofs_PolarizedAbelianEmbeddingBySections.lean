-- Prove2me | Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T08:04:58.012869+00:00
-- url     : https://prove2.me/theorems/2d9745e7-f130-5064-abc6-b24667bbfb5b
-- title:
--   Polarized Abelian Embedding By Sections
-- statement:
--   Definitions and structural lemmas for Polarized Abelian Embedding By Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PolarizedAbelianEmbeddingBySections.lean

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AmpleSpan
open ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
variable {X X' Y Y' Z : Scheme.{0}}
def IsRatio {H : LB X} (s t : LB.Sec H) (r : Γ(X, nonzeroLocus t)) : Prop :=
  ∀ k, resG X (inf_le_right : nonzeroLocus t ⊓ H.U k ≤ H.U k) (s.f k) =
    resG X (inf_le_left : nonzeroLocus t ⊓ H.U k ≤ nonzeroLocus t) r *
      resG X (inf_le_right : nonzeroLocus t ⊓ H.U k ≤ H.U k) (t.f k)
theorem IsRatio.gs {H : LB X} {s t : LB.Sec H} {r : Γ(X, nonzeroLocus t)} (h : IsRatio s t r)
    (ρ : Z ⟶ X) (z : Z) {k : H.ι} (ht : ρ z ∈ nonzeroLocus t) (hk : ρ z ∈ H.U k) :
    gs ρ z _ (s.f k) = gs ρ z _ r * gs ρ z _ (t.f k) := by
  have hm : ρ z ∈ nonzeroLocus t ⊓ H.U k := ⟨ht, hk⟩
  have e := congrArg (Geo.Tor.gs ρ z _) (h k)
  rwa [gs_res _ z _ hm, gs_mul _ z _ hm, gs_res _ z _ hm, gs_res _ z _ hm] at e
def EmbedsBy (f : X ⟶ Y) {H : LB X} {ι : Type} (s : ι → LB.Sec H) : Prop :=
  (⨆ i, nonzeroLocus (s i) = ⊤) ∧ ∀ i, IsAffineOpen (nonzeroLocus (s i)) ∧
    ∃ r : ι → Γ(X, nonzeroLocus (s i)), (∀ j, IsRatio (s j) (s i) (r j)) ∧
      Function.Surjective (MvPolynomial.eval₂Hom (f.appLE ⊤ (nonzeroLocus (s i)) le_top).hom r)
def InSpan (f : X ⟶ Y) {H : LB X} {ι : Type} [Fintype ι] (t : ι → LB.Sec H) (s : LB.Sec H) : Prop :=
  ∃ c : ι → Γ(Y, ⊤), ∀ k, s.f k = ∑ l, (f.appLE ⊤ (H.U k) le_top).hom (c l) * (t l).f k
section Translate
variable {L : LB X} {K K' : Type} [Fintype K] [Fintype K'] {φ : K → (Y ⟶ X)} {ε : K → ℤ}
  {φ' : K' → (Y' ⟶ X)} {ε' : K' → ℤ} {h : Y' ⟶ Y}
end Translate
section Group
variable {S : Scheme.{0}} (A : Over S) [GrpObj A] {L : LB A.left} {N : ℕ}
end Group
end GlobalTheory.AmpleSpan


