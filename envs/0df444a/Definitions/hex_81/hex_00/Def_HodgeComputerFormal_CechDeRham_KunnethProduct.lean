-- Prove2me | Definitions.hex_81.hex_00.Def_HodgeComputerFormal_CechDeRham_KunnethProduct
-- name    : HodgeComputerFormal_CechDeRham_KunnethProduct
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:11:43.622145+00:00
-- url     : https://prove2.me/theorems/81008f36-4959-51d7-8d7e-3c66ea385c1c
-- title:
--   KunnethProduct: Abstract Product Data for the Algebraic de Rham Künneth Theorem
-- statement:
--   Over an arbitrary commutative base ring `K`, this module isolates the geometric input needed by
--   the Čech-level Künneth theorem (`KunnethScheme`):
--
--   * `prodRect π₁ π₂ U V := π₁ ⁻¹ᵁ U ⊓ π₂ ⁻¹ᵁ V`, the open "rectangle" in `P`.
--   * `KProdData sX sY sP`: two `K`-morphisms `π₁ : P ⟶ X`, `π₂ : P ⟶ Y` such that every rectangle
--   over affine opens `U ⊆ X`, `V ⊆ Y` is affine and
--   `Γ(U) ⊗_K Γ(V) → Γ(π₁ ⁻¹ U ∩ π₂ ⁻¹ V)` is bijective.
--   (The fibre product `X ×_K Y` is the prototypical example; open subschemes of the form
--   `π₁ ⁻¹ W` with the restricted projections are again product data.)
--   * `KProdData.cover D U V`: the product finite affine cover of `P` by rectangles
--   `π₁ ⁻¹ U_i ∩ π₂ ⁻¹ V_j`, indexed via `finProdFinEquiv`, with projections `coverFst`, `coverSnd`.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/KunnethProduct.lean

import Definitions.hex_dd.hex_f7.Def_HodgeComputerFormal_CechDeRham_Core
import Definitions.hex_61.hex_ec.Def_HodgeComputerFormal_CechDeRham_BicomplexAPI
import Definitions.hex_8e.hex_cf.Def_HodgeComputerFormal_CechDeRham_LocalAPI
import Definitions.hex_ff.hex_6c.Def_HodgeComputerFormal_CechDeRham_ComplexAPI

/-!
# KunnethProduct: Abstract Product Data for the Algebraic de Rham Künneth Theorem

Over an arbitrary commutative base ring `K`, this module isolates the geometric input needed by
the Čech-level Künneth theorem (`KunnethScheme`):

* `prodRect π₁ π₂ U V := π₁ ⁻¹ᵁ U ⊓ π₂ ⁻¹ᵁ V`, the open "rectangle" in `P`.
* `KProdData sX sY sP`: two `K`-morphisms `π₁ : P ⟶ X`, `π₂ : P ⟶ Y` such that every rectangle
  over affine opens `U ⊆ X`, `V ⊆ Y` is affine and
  `Γ(U) ⊗_K Γ(V) → Γ(π₁ ⁻¹ U ∩ π₂ ⁻¹ V)` is bijective.
  (The fibre product `X ×_K Y` is the prototypical example; open subschemes of the form
  `π₁ ⁻¹ W` with the restricted projections are again product data.)
* `KProdData.cover D U V`: the product finite affine cover of `P` by rectangles
  `π₁ ⁻¹ U_i ∩ π₂ ⁻¹ V_j`, indexed via `finProdFinEquiv`, with projections `coverFst`, `coverSnd`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits TensorProduct

namespace HodgeComputer.CechDeRham

universe u

variable {K : Type u} [CommRing K]

/-- The open rectangle `π₁ ⁻¹ U ∩ π₂ ⁻¹ V` in `P`. -/
def prodRect {X Y P : Scheme.{u}} (π₁ : P ⟶ X) (π₂ : P ⟶ Y) (U : X.Opens) (V : Y.Opens) :
    P.Opens :=
  π₁ ⁻¹ᵁ U ⊓ π₂ ⁻¹ᵁ V

lemma prodRect_le_fst {X Y P : Scheme.{u}} (π₁ : P ⟶ X) (π₂ : P ⟶ Y) (U : X.Opens)
    (V : Y.Opens) : prodRect π₁ π₂ U V ≤ π₁ ⁻¹ᵁ U :=
  inf_le_left

lemma prodRect_le_snd {X Y P : Scheme.{u}} (π₁ : P ⟶ X) (π₂ : P ⟶ Y) (U : X.Opens)
    (V : Y.Opens) : prodRect π₁ π₂ U V ≤ π₂ ⁻¹ᵁ V :=
  inf_le_right

/-- **Abstract `K`-product data** `P ≈ X ×_K Y`: projections `π₁, π₂` over `Spec K` such that
rectangles over affine opens are affine with `Γ(U) ⊗_K Γ(V) ≃ Γ(π₁ ⁻¹ U ∩ π₂ ⁻¹ V)`. -/
structure KProdData {X Y P : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (sY : Y ⟶ Spec (CommRingCat.of K)) (sP : P ⟶ Spec (CommRingCat.of K)) where
  π₁ : P ⟶ X
  π₂ : P ⟶ Y
  h₁ : π₁ ≫ sX = sP
  h₂ : π₂ ≫ sY = sP
  rect_affine : ∀ {U : X.Opens} {V : Y.Opens}, IsAffineOpen U → IsAffineOpen V →
    IsAffineOpen (prodRect π₁ π₂ U V)
  rect_bij : ∀ {U : X.Opens} {V : Y.Opens}, IsAffineOpen U → IsAffineOpen V →
    Function.Bijective (Algebra.TensorProduct.lift
      (secPullback h₁ (prodRect_le_fst π₁ π₂ U V))
      (secPullback h₂ (prodRect_le_snd π₁ π₂ U V))
      (fun _ _ => Commute.all _ _))

namespace KProdData

variable {X Y P : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {sY : Y ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}

/-- First index projection of the product cover. -/
def coverFst {mU mV : ℕ} (k : Fin (mU * mV)) : Fin mU := (finProdFinEquiv.symm k).1

/-- Second index projection of the product cover. -/
def coverSnd {mU mV : ℕ} (k : Fin (mU * mV)) : Fin mV := (finProdFinEquiv.symm k).2

/-- The product finite affine cover of `P` by rectangles `π₁ ⁻¹ U_i ∩ π₂ ⁻¹ V_j`. -/
abbrev cover (D : KProdData sX sY sP) (U : FinAffineCover X) (V : FinAffineCover Y) :
    FinAffineCover P where
  m := U.m * V.m
  open_ k := prodRect D.π₁ D.π₂ (U.open_ (coverFst k)) (V.open_ (coverSnd k))
  isAffine k := D.rect_affine (U.isAffine _) (V.isAffine _)
  covers := by
    refine le_antisymm le_top ?_
    intro x _
    have hxU : D.π₁ x ∈ ⨆ i : Fin U.m, U.open_ i := by rw [U.covers]; trivial
    have hxV : D.π₂ x ∈ ⨆ j : Fin V.m, V.open_ j := by rw [V.covers]; trivial
    rw [Opens.mem_iSup] at hxU hxV ⊢
    obtain ⟨i, hi⟩ := hxU
    obtain ⟨j, hj⟩ := hxV
    refine ⟨finProdFinEquiv (i, j), ?_⟩
    change x ∈ prodRect D.π₁ D.π₂ (U.open_ (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1)
      (V.open_ (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2)
    rw [Equiv.symm_apply_apply]
    exact ⟨hi, hj⟩

lemma cover_m (D : KProdData sX sY sP) (U : FinAffineCover X) (V : FinAffineCover Y) :
    (D.cover U V).m = U.m * V.m := rfl

lemma cover_le_fst (D : KProdData sX sY sP) (U : FinAffineCover X) (V : FinAffineCover Y)
    (k : Fin (D.cover U V).m) :
    (D.cover U V).open_ k ≤ D.π₁ ⁻¹ᵁ U.open_ (coverFst k) :=
  inf_le_left

lemma cover_le_snd (D : KProdData sX sY sP) (U : FinAffineCover X) (V : FinAffineCover Y)
    (k : Fin (D.cover U V).m) :
    (D.cover U V).open_ k ≤ D.π₂ ⁻¹ᵁ V.open_ (coverSnd k) :=
  inf_le_right

end KProdData

end HodgeComputer.CechDeRham


