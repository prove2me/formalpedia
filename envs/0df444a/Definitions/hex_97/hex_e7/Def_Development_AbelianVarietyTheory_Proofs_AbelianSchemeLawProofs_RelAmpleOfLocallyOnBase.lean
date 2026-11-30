-- Prove2me | Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
-- name    : Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T08:10:21.265272+00:00
-- url     : https://prove2.me/theorems/97e74812-d2be-473a-b287-f2ad57cc8a5f
-- title:
--   Rel Ample Of Locally On Base
-- statement:
--   Definitions and structural lemmas for Rel Ample Of Locally On Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/RelAmpleOfLocallyOnBase.lean

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.AmpleLocal
variable {X Y Z : Scheme.{0}}
def Pack {ι : Type} (U : ι → Z.Opens) (G : ι → Fn Z) (W : Z.Opens) (S : Set (Fn Z)) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ ∃ M : ℕ, ∃ s : Fin (M + 1) → Fn Z, ∃ D : Fin (M + 1) → Z.Opens, (∀ j, Sc U G W N (s j)) ∧
    (∀ j, IsLoc (D j) W (s j)) ∧ (∀ z ∈ W, ∃ j, z ∈ D j) ∧ (∀ j, IsAffineOpen (D j)) ∧
    ∀ j, Gen (D j) (S ∪ Set.range fun m => s m * inv (s j))
def pb (h : Y ⟶ Z) : Fn Z →+* Fn Y :=
  Pi.ringHom fun y => (h.stalkMap y).hom.comp (Pi.evalRingHom _ (h y))
def cst (p : Z ⟶ X) : Γ(X, ⊤) →+* Fn Z :=
  Pi.ringHom fun z => (Z.presheaf.germ (p ⁻¹ᵁ ⊤) z trivial).hom.comp (p.app ⊤).hom
section Open
variable (h : Y ⟶ Z) [IsOpenImmersion h]
end Open
section Link
variable {P : LB Y}
def sv (γ : Y → P.ι) (s : LB.Sec P) : Fn Y := fun y => gs (𝟙 Y) y (P.U (γ y)) (s.f (γ y))
variable {γ : Y → P.ι} (hγ : ∀ y, y ∈ P.U (γ y))
include hγ
omit hγ
variable {ι : Type} {U : ι → Y.Opens} {G : ι → Fn Y} {N : ℕ} {κ : ι → P.ι} {c : Y → ι}
  (hκ : ∀ i, U i ≤ P.U (κ i)) (hc : ∀ y, y ∈ U (c y))
  (hg : ∀ i y, y ∈ U i → (gm (𝟙 Y) y _ (P.g (κ i) (κ (c y)))).val = G i y ^ N)
include hκ hc hg
end Link
end GlobalTheory.AmpleLocal


