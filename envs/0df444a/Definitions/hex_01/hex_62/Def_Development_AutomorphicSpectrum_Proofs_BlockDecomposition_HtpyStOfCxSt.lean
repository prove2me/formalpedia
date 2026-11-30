-- Prove2me | Definitions.hex_01.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HtpyStOfCxSt
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HtpyStOfCxSt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T07:42:51.43521+00:00
-- url     : https://prove2.me/theorems/0162e920-04c0-5689-8a91-c045b010cdb0
-- title:
--   Htpy St Of Cx St
-- statement:
--   Definitions and structural lemmas for Htpy St Of Cx St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HtpyStOfCxSt.lean

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Theorems.hex_b1.hex_b1.Thm_GlobalTheory_CechDR_IsPull1_smul
import Theorems.hex_5a.hex_c2.Thm_GlobalTheory_CechDR_IsPull2_smul
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open Simplicial
namespace GlobalTheory.CompanionTheory.Hodge.Prism
section Ops
variable {R : Type} [CommRing R] {D : Type} [Category.{0} D] (G : D ⥤ CommAlgCat.{0} R)
abbrev Cyl : D × Bool ⥤ CommAlgCat.{0} R := CategoryTheory.Prod.fst D Bool ⋙ G
def P {k n : ℕ} (a : ⦋k⦌ ⟶ ⦋n⦌) (l : Fin (k + 1) →o Bool) : Cn (Cyl G) k →ₗ[R] Cn G n where
  toFun f c := mp G (c.map (homOfLE (Fin.le_last (a.toOrderHom (Fin.last k)))))
    (f ((a.toOrderHom.monotone.functor ⋙ c).prod' l.monotone.functor))
  map_add' f g := funext fun c ↦ map_add _ _ _
  map_smul' r f := funext fun c ↦ map_smul _ _ _
end Ops
section Ops2
variable {R : Type} [CommRing R] {D : Type} [Category.{0} D] (G : D ⥤ CommAlgCat.{0} R)
def lab (m k : ℕ) : Fin m →o Bool where
  toFun x := decide (k ≤ x.val)
  monotone' x y h := by
    have h' : x.val ≤ y.val := h
    by_cases a : k ≤ x.val
    · have b : k ≤ y.val := a.trans h'
      simp [a, b]
    · simp [a]
def hop (n : ℕ) : Cn (Cyl G) (n + 1) →ₗ[R] Cn G n :=
  ∑ j : Fin (n + 1), ((-1 : R) ^ (j : ℕ)) • P G (SimplexCategory.σ j) (lab (n + 2) (j + 1))
end Ops2
section Deg0
variable {R : Type} [CommRing R] {D : Type} [Category.{0} D] (G : D ⥤ CommAlgCat.{0} R)
end Deg0
section Cylinder
variable {C D : Type} [Category.{0} C] [Category.{0} D] {A B : D ⥤ C} (θ : A ⟶ B)
theorem no_back {T T' : D} (φ : ((T, true) : D × Bool) ⟶ (T', false)) : False := by
  have h : true ≤ false := leOfHom φ.2
  exact absurd h (by decide)
def cylObj (A B : D ⥤ C) (p : D × Bool) : C :=
  match p with
  | (T, false) => A.obj T
  | (T, true) => B.obj T
def cylMap {p q : D × Bool} (φ : p ⟶ q) : cylObj A B p ⟶ cylObj A B q :=
  match p, q, φ with
  | (_, false), (_, false), φ => A.map φ.1
  | (_, false), (T', true), φ => A.map φ.1 ≫ θ.app T'
  | (_, true), (_, false), φ => (no_back φ).elim
  | (_, true), (_, true), φ => B.map φ.1
def cyl : D × Bool ⥤ C where
  obj := cylObj A B
  map := cylMap θ
  map_id := by
    rintro ⟨T, _ | _⟩ <;> simp [cylMap, cylObj]
  map_comp := by
    rintro ⟨T, _ | _⟩ ⟨T', _ | _⟩ ⟨T'', _ | _⟩ φ ψ <;>
      first
      | exact (no_back φ).elim
      | exact (no_back ψ).elim
      | simp [cylMap, cylObj]
end Cylinder
section Coef
variable {R : Type} [CommRing R] {C D : Type} [Category.{0} C] [Category.{0} D]
  {F : C ⥤ CommAlgCat.{0} R} {G : D ⥤ CommAlgCat.{0} R} (m m' : CoefMap (RingHom.id R) F G) (θ : m.G ⟶ m'.G)
def cylAl (p : D × Bool) : F.obj ((cyl θ).obj p) →+* (Cyl G).obj p :=
  match p with
  | (T, false) => m.α T
  | (T, true) => m'.α T
def cylCoef (hθ : ∀ T b, m'.α T (mp F (θ.app T) b) = m.α T b) : CoefMap (RingHom.id R) F (Cyl G) where
  G := cyl θ
  α := cylAl m m' θ
  naturality := by
    rintro ⟨T, _ | _⟩ ⟨T', _ | _⟩ φ b
    · exact m.naturality φ.1 b
    · refine Eq.trans ?_ (m.naturality φ.1 b)
      refine Eq.trans ?_ (hθ T' _)
      exact congrArg (m'.α T') (mp_comp F _ _ _)
    · exact (no_back φ).elim
    · exact m'.naturality φ.1 b
  smul := by
    rintro ⟨T, _ | _⟩ r b
    · exact m.smul T r b
    · exact m'.smul T r b
variable (hθ : ∀ T b, m'.α T (mp F (θ.app T) b) = m.α T b)
end Coef
end GlobalTheory.CompanionTheory.Hodge.Prism
namespace GlobalTheory.CompanionTheory.Hodge
end GlobalTheory.CompanionTheory.Hodge


