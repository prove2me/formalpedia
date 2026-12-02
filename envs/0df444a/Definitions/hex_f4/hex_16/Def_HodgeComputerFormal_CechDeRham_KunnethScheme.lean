-- Prove2me | Definitions.hex_f4.hex_16.Def_HodgeComputerFormal_CechDeRham_KunnethScheme
-- name    : HodgeComputerFormal_CechDeRham_KunnethScheme
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:20:00.868965+00:00
-- url     : https://prove2.me/theorems/f41685a7-344a-5db2-b8b6-9cd5461e1898
-- title:
--   KunnethScheme: Scheme-Level External Cross Product & Product Morphisms
-- statement:
--   Defines `KProdData.pr₁`, `KProdData.pr₂`, `kunnethChainMap`, `KProdHom`, `prodIdx`,
--   and the bundled naturality + affine-base-case statement `KunnethSchemeBundle`.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/KunnethScheme.lean

import Definitions.hex_81.hex_00.Def_HodgeComputerFormal_CechDeRham_KunnethProduct
import Definitions.hex_95.hex_5f.Def_HodgeComputerFormal_CechDeRham_KunnethCupAPI

/-!
# KunnethScheme: Scheme-Level External Cross Product & Product Morphisms

Defines `KProdData.pr₁`, `KProdData.pr₂`, `kunnethChainMap`, `KProdHom`, `prodIdx`,
and the bundled naturality + affine-base-case statement `KunnethSchemeBundle`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits TensorProduct

namespace HodgeComputer.CechDeRham

universe u

section CrossProduct

variable {K : Type u} [CommRing K]

lemma pullbackChainMap_congr {X Y : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f g : X ⟶ Y} (hfg : f = g)
    (hf : f ≫ sY = sX) (hg : g ≫ sY = sX) (U : FinAffineCover X) (V : FinAffineCover Y)
    {ρ ρ' : Fin U.m → Fin V.m} (hρρ' : ρ = ρ')
    (hρ : ∀ i, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i)) (hρ' : ∀ i, U.open_ i ≤ g ⁻¹ᵁ V.open_ (ρ' i)) :
    pullbackChainMap hf U V ρ hρ = pullbackChainMap hg U V ρ' hρ' := by
  subst hfg; subst hρρ'; rfl

lemma cechDeRhamComplex_isNatSupported {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : FinAffineCover X) : (cechDeRhamComplex sX U).IsNatSupported :=
  KComplex.ofNat_isNatSupported _ _ (cechDeRhamBicomplex sX U).totD_comp_totD

lemma deRhamComplex_isNatSupported (A : Type u) [CommRing A] [Algebra K A] :
    (deRhamComplex K A).IsNatSupported :=
  KComplex.ofNat_isNatSupported _ _ (fun p => deRhamDiff_comp_eq_zero K A p)

variable {X Y P : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {sY : Y ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}

/-- Pullback of Čech–de Rham cochains along `π₁` onto the product cover. -/
def KProdData.pr₁ (D : KProdData sX sY sP) (U : FinAffineCover X) (V : FinAffineCover Y) :
    KChainMap (cechDeRhamComplex sX U) (cechDeRhamComplex sP (D.cover U V)) :=
  pullbackChainMap D.h₁ (D.cover U V) U KProdData.coverFst (D.cover_le_fst U V)

/-- Pullback of Čech–de Rham cochains along `π₂` onto the product cover. -/
def KProdData.pr₂ (D : KProdData sX sY sP) (U : FinAffineCover X) (V : FinAffineCover Y) :
    KChainMap (cechDeRhamComplex sY V) (cechDeRhamComplex sP (D.cover U V)) :=
  pullbackChainMap D.h₂ (D.cover U V) V KProdData.coverSnd (D.cover_le_snd U V)

/-- **External cross product** `x ⊗ y ↦ π₁^* x ⌣ π₂^* y` on Čech–de Rham cochains. -/
def kunnethChainMap (D : KProdData sX sY sP) (U : FinAffineCover X) (V : FinAffineCover Y) :
    KChainMap (tensorComplex (cechDeRhamComplex sX U) (cechDeRhamComplex sY V))
      (cechDeRhamComplex sP (D.cover U V)) :=
  (cechCupChainMap sP (D.cover U V)).comp (tensorChainMap (D.pr₁ U V) (D.pr₂ U V))

/-- Morphism of product data `D' → D` over `fX × fY`. -/
structure KProdHom {X' Y' P' : Scheme.{u}} {sX' : X' ⟶ Spec (CommRingCat.of K)}
    {sY' : Y' ⟶ Spec (CommRingCat.of K)} {sP' : P' ⟶ Spec (CommRingCat.of K)}
    (D' : KProdData sX' sY' sP') (D : KProdData sX sY sP) where
  fX : X' ⟶ X
  fY : Y' ⟶ Y
  fP : P' ⟶ P
  hX : fX ≫ sX = sX'
  hY : fY ≫ sY = sY'
  hP : fP ≫ sP = sP'
  h₁ : fP ≫ D.π₁ = D'.π₁ ≫ fX
  h₂ : fP ≫ D.π₂ = D'.π₂ ≫ fY

/-- Product refinement index `(i, j) ↦ (ρU i, ρV j)`. -/
def prodIdx {mU mV mU' mV' : ℕ} (ρU : Fin mU' → Fin mU) (ρV : Fin mV' → Fin mV)
    (k : Fin (mU' * mV')) : Fin (mU * mV) :=
  finProdFinEquiv (ρU (KProdData.coverFst k), ρV (KProdData.coverSnd k))

lemma coverFst_prodIdx {mU mV mU' mV' : ℕ} (ρU : Fin mU' → Fin mU) (ρV : Fin mV' → Fin mV)
    (k : Fin (mU' * mV')) :
    KProdData.coverFst (prodIdx ρU ρV k) = ρU (KProdData.coverFst k) := by
  simp only [prodIdx, KProdData.coverFst, Equiv.symm_apply_apply]

lemma coverSnd_prodIdx {mU mV mU' mV' : ℕ} (ρU : Fin mU' → Fin mU) (ρV : Fin mV' → Fin mV)
    (k : Fin (mU' * mV')) :
    KProdData.coverSnd (prodIdx ρU ρV k) = ρV (KProdData.coverSnd k) := by
  simp only [prodIdx, KProdData.coverSnd, Equiv.symm_apply_apply]

section Hom

variable {X' Y' P' : Scheme.{u}} {sX' : X' ⟶ Spec (CommRingCat.of K)}
  {sY' : Y' ⟶ Spec (CommRingCat.of K)} {sP' : P' ⟶ Spec (CommRingCat.of K)}
  {D' : KProdData sX' sY' sP'} {D : KProdData sX sY sP}

lemma KProdHom.cover_le (F : KProdHom D' D) (U' : FinAffineCover X') (U : FinAffineCover X)
    (V' : FinAffineCover Y') (V : FinAffineCover Y)
    (ρU : Fin U'.m → Fin U.m) (hρU : ∀ i, U'.open_ i ≤ F.fX ⁻¹ᵁ U.open_ (ρU i))
    (ρV : Fin V'.m → Fin V.m) (hρV : ∀ i, V'.open_ i ≤ F.fY ⁻¹ᵁ V.open_ (ρV i))
    (k : Fin (D'.cover U' V').m) :
    (D'.cover U' V').open_ k ≤ F.fP ⁻¹ᵁ (D.cover U V).open_ (prodIdx ρU ρV k) := by
  intro x hx
  obtain ⟨h1, h2⟩ := hx
  change F.fP x ∈ prodRect D.π₁ D.π₂ (U.open_ (KProdData.coverFst (prodIdx ρU ρV k)))
    (V.open_ (KProdData.coverSnd (prodIdx ρU ρV k)))
  rw [coverFst_prodIdx, coverSnd_prodIdx]
  refine ⟨?_, ?_⟩
  · change D.π₁ (F.fP x) ∈ U.open_ (ρU (KProdData.coverFst k))
    rw [← Scheme.Hom.comp_apply, F.h₁, Scheme.Hom.comp_apply]
    exact hρU _ h1
  · change D.π₂ (F.fP x) ∈ V.open_ (ρV (KProdData.coverSnd k))
    rw [← Scheme.Hom.comp_apply, F.h₂, Scheme.Hom.comp_apply]
    exact hρV _ h2

def KProdHom.id (D : KProdData sX sY sP) : KProdHom D D where
  fX := 𝟙 X
  fY := 𝟙 Y
  fP := 𝟙 P
  hX := Category.id_comp sX
  hY := Category.id_comp sY
  hP := Category.id_comp sP
  h₁ := by rw [Category.id_comp, Category.comp_id]
  h₂ := by rw [Category.id_comp, Category.comp_id]

end Hom

end CrossProduct

/-- Bundled naturality and affine base case for `kunnethChainMap`. -/
structure KunnethSchemeBundle : Prop where
  kunnethChainMap_natural : ∀ {K : Type u} [CommRing K]
    {X Y P X' Y' P' : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)} {sX' : X' ⟶ Spec (CommRingCat.of K)}
    {sY' : Y' ⟶ Spec (CommRingCat.of K)} {sP' : P' ⟶ Spec (CommRingCat.of K)}
    {D' : KProdData sX' sY' sP'} {D : KProdData sX sY sP} (F : KProdHom D' D)
    (U' : FinAffineCover X') (U : FinAffineCover X)
    (V' : FinAffineCover Y') (V : FinAffineCover Y)
    (ρU : Fin U'.m → Fin U.m) (hρU : ∀ i, U'.open_ i ≤ F.fX ⁻¹ᵁ U.open_ (ρU i))
    (ρV : Fin V'.m → Fin V.m) (hρV : ∀ i, V'.open_ i ≤ F.fY ⁻¹ᵁ V.open_ (ρV i)),
    (pullbackChainMap F.hP (D'.cover U' V') (D.cover U V) (prodIdx ρU ρV)
        (F.cover_le U' U V' V ρU hρU ρV hρV)).comp (kunnethChainMap D U V) =
      (kunnethChainMap D' U' V').comp
        (tensorChainMap (pullbackChainMap F.hX U' U ρU hρU) (pullbackChainMap F.hY V' V ρV hρV))
  kunnethChainMap_isQuasiIso_affine : ∀ {K : Type u} [Field K]
    {X Y P : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}
    [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    (D : KProdData sX sY sP) [IsAffine X] [IsAffine Y]
    (U : FinAffineCover X) (V : FinAffineCover Y),
    (kunnethChainMap D U V).IsQuasiIso

end HodgeComputer.CechDeRham


