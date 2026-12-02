-- Prove2me | Definitions.hex_9b.hex_f2.Def_HodgeComputerFormal_CechDeRham_KunnethInduction
-- name    : HodgeComputerFormal_CechDeRham_KunnethInduction
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:26:26.740305+00:00
-- url     : https://prove2.me/theorems/9bf2aa5c-730d-5fb8-a27b-b0617f7b0cab
-- title:
--   KunnethInduction: Restriction Morphisms of Product Data & Induction Bundles
-- statement:
--   Defines `KProdHom.ofRestrictLeft`, `KProdHom.ofRestrictLeftLE`, `KProdHom.ofRestrictRight`,
--   `KProdHom.ofRestrictRightLE`, and the bundled Künneth quasi-isomorphism statements.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/KunnethInduction.lean

import Definitions.hex_82.hex_c6.Def_HodgeComputerFormal_CechDeRham_KunnethSchemeAPI
import Definitions.hex_84.hex_cd.Def_HodgeComputerFormal_CechDeRham_KunnethPullback

/-!
# KunnethInduction: Restriction Morphisms of Product Data & Induction Bundles

Defines `KProdHom.ofRestrictLeft`, `KProdHom.ofRestrictLeftLE`, `KProdHom.ofRestrictRight`,
`KProdHom.ofRestrictRightLE`, and the bundled Künneth quasi-isomorphism statements.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits TensorProduct

namespace HodgeComputer.CechDeRham

universe u

section RestrictHoms

variable {K : Type u} [Field K]
variable {X Y P : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
  {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
  {sP : P ⟶ Spec (CommRingCat.of K)}

def KProdHom.ofRestrictLeft (D : KProdData sX sY sP) (W : X.Opens) :
    KProdHom (D.restrictLeft W) D where
  fX := W.ι
  fY := 𝟙 Y
  fP := (D.π₁ ⁻¹ᵁ W).ι
  hX := rfl
  hY := Category.id_comp sY
  hP := rfl
  h₁ := (D.restrictLeft_π₁_ι W).symm
  h₂ := by rw [D.restrictLeft_π₂, Category.comp_id]

/-- Product morphism `D.restrictLeft W₁ → D.restrictLeft W₂` for `W₁ ≤ W₂`. -/
def KProdHom.ofRestrictLeftLE (D : KProdData sX sY sP) {W₁ W₂ : X.Opens} (hW : W₁ ≤ W₂) :
    KProdHom (D.restrictLeft W₁) (D.restrictLeft W₂) where
  fX := X.homOfLE hW
  fY := 𝟙 Y
  fP := P.homOfLE (show D.π₁ ⁻¹ᵁ W₁ ≤ D.π₁ ⁻¹ᵁ W₂ from fun _ hx => hW hx)
  hX := by rw [← Category.assoc, Scheme.homOfLE_ι]
  hY := Category.id_comp sY
  hP := by rw [← Category.assoc, Scheme.homOfLE_ι]
  h₁ := by
    rw [← cancel_mono W₂.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
      D.restrictLeft_π₁_ι W₂, D.restrictLeft_π₁_ι W₁, ← Category.assoc, Scheme.homOfLE_ι]
  h₂ := by
    rw [D.restrictLeft_π₂, D.restrictLeft_π₂, Category.comp_id, ← Category.assoc,
      Scheme.homOfLE_ι]

def KProdHom.ofRestrictRight (D : KProdData sX sY sP) (W : Y.Opens) :
    KProdHom (D.restrictRight W) D where
  fX := 𝟙 X
  fY := W.ι
  fP := (D.π₂ ⁻¹ᵁ W).ι
  hX := Category.id_comp sX
  hY := rfl
  hP := rfl
  h₁ := by rw [D.restrictRight_π₁, Category.comp_id]
  h₂ := (D.restrictRight_π₂_ι W).symm

/-- Product morphism `D.restrictRight W₁ → D.restrictRight W₂` for `W₁ ≤ W₂`. -/
def KProdHom.ofRestrictRightLE (D : KProdData sX sY sP) {W₁ W₂ : Y.Opens} (hW : W₁ ≤ W₂) :
    KProdHom (D.restrictRight W₁) (D.restrictRight W₂) where
  fX := 𝟙 X
  fY := Y.homOfLE hW
  fP := P.homOfLE (show D.π₂ ⁻¹ᵁ W₁ ≤ D.π₂ ⁻¹ᵁ W₂ from fun _ hx => hW hx)
  hX := Category.id_comp sX
  hY := by rw [← Category.assoc, Scheme.homOfLE_ι]
  hP := by rw [← Category.assoc, Scheme.homOfLE_ι]
  h₁ := by
    rw [D.restrictRight_π₁, D.restrictRight_π₁, Category.comp_id, ← Category.assoc,
      Scheme.homOfLE_ι]
  h₂ := by
    rw [← cancel_mono W₂.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
      D.restrictRight_π₂_ι W₂, D.restrictRight_π₂_ι W₁, ← Category.assoc, Scheme.homOfLE_ι]

end RestrictHoms

/-- Bundled cover-invariance, small-cover affineness, and right-factor induction (for affine `X`). -/
structure KunnethInductionRightBundle : Prop where
  kunnethChainMap_isQuasiIso_iff : ∀ {K : Type u} [Field K]
    {X Y P : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)}
    (D : KProdData sX sY sP) (U₁ U₂ : FinAffineCover X) (V₁ V₂ : FinAffineCover Y),
    (kunnethChainMap D U₁ V₁).IsQuasiIso ↔ (kunnethChainMap D U₂ V₂).IsQuasiIso
  isAffine_of_cover_zero : ∀ {X : Scheme.{u}} (U : FinAffineCover X), U.m = 0 → IsAffine X
  isAffine_of_cover_one : ∀ {X : Scheme.{u}} (U : FinAffineCover X), U.m = 1 → IsAffine X
  kunnethChainMap_isQuasiIso_affine_left : ∀ {K : Type u} [Field K]
    {X : Scheme.{u}} [X.IsSeparated] [IsAffine X] {sX : X ⟶ Spec (CommRingCat.of K)}
    (U : FinAffineCover X) (n : ℕ) {Y P : Scheme.{u}} [Y.IsSeparated] [P.IsSeparated]
    {sY : Y ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}
    (D : KProdData sX sY sP) (V : FinAffineCover Y),
    V.m = n → (kunnethChainMap D U V).IsQuasiIso

end HodgeComputer.CechDeRham


