-- Prove2me | Definitions.hex_c2.hex_74.Def_WeilConjectures_CurveTrace_PerfectComponentsFrame
-- name    : WeilConjectures_CurveTrace_PerfectComponentsFrame
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:09:25.228717+00:00
-- url     : https://prove2.me/theorems/c274e93a-356b-544c-bb33-f4df32faba60
-- title:
--   The geometric frame cover with deck transformations and Frobenius
-- statement:
--   For $c:X\to\operatorname{Spec}k$ and a finite frame cover $R$: `frameStructure` $=P\to\operatorname{Spec}k$; `frameDeckOver`, `geometricFrameDeck`: deck transformations over $k$ and on $P_{\bar k}$ over $\bar k$; $P_{\bar k}$ is noetherian; `geometricFrameFrobenius`: its Frobenius automorphism ($k$ finite); `geometricFrameMixedPoints a r`: the permutation of $\bar k$-points of $P_{\bar k}$ by deck transformation of $a$ composed with $r$ Frobenius powers.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 3 to 7: Galois covering trivializing a finite locally constant sheaf, modules over $\Lambda[G]$ and perfect complexes, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e3.hex_33.Def_WeilConjectures_CurveTrace_PerfectComponentsGeometry
import Definitions.hex_0a.hex_05.Def_WeilConjectures_CurveTrace_PerfectFinitePointDescendedFrobenius
import Definitions.hex_f9.hex_2f.Def_WeilConjectures_CurveTrace_PerfectFinitePointMixedPermutation
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The geometric frame cover with deck transformations and Frobenius -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ParallelComponents

variable {k : Type} [Field k] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k)) {L : SmallEtaleAbelianSheaf X}
  {M : Type} [AddCommGroup M] (R : FiniteFrameCover L M)

/-- The structure map of the frame cover to the base field. -/
abbrev frameStructure := R.P.hom ≫ c

/-- A deck transformation as an automorphism over the base field. -/
def frameDeckOver (a : AddAut M) : Aut (Over.mk (frameStructure c R)) :=
  Over.isoMk (FrameCover.deckSchemeIso R.toRelRepr a) (by
    change (FrameCover.deck R.toRelRepr a).left ≫ R.P.hom ≫ c = R.P.hom ≫ c
    rw [← Category.assoc, MorphismProperty.Over.w])

/-- A deck transformation of the geometric frame cover. -/
def geometricFrameDeck (a : AddAut M) : Aut (geom (frameStructure c R)) :=
  ((Over.pullback (toBase k)) ⋙ Over.forget _).mapIso (frameDeckOver c R a)

theorem geometricFrameDeck_base (a : AddAut M) :
    (geometricFrameDeck c R a).hom ≫ geomToSpec (frameStructure c R) =
      geomToSpec (frameStructure c R) :=
  Over.w ((Over.pullback (toBase k)).map (frameDeckOver c R a).hom)

variable [LocallyOfFiniteType c] [QuasiCompact c]

theorem geometricFrameNoetherian : IsNoetherian (geom (frameStructure c R)) := by
  have : IsFinite R.P.hom := R.finite_projection
  have : LocallyOfFiniteType (frameStructure c R) := inferInstance
  have : QuasiCompact (frameStructure c R) := inferInstance
  have : IsLocallyNoetherian (geom (frameStructure c R)) := inferInstance
  have : CompactSpace (geom (frameStructure c R)) :=
    QuasiCompact.compactSpace_of_compactSpace (geomToSpec (frameStructure c R))
  exact ⟨⟩

local instance perfectParallelComponentsFrameIsNoetherian : IsNoetherian (geom (frameStructure c R)) := geometricFrameNoetherian c R

variable [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  (e : ℕ) (he : Nat.card k = p ^ e)

/-- The Frobenius automorphism of the geometric frame cover. -/
def geometricFrameFrobenius : Aut (geom (frameStructure c R)) :=
  asIso (inv (tauSigma p (frameStructure c R)))

/-- The permutation of geometric points by a deck transformation and Frobenius powers. -/
def geometricFrameMixedPoints (a : AddAut M) (r : ℕ) :
    Equiv.Perm (FibPt (geomToSpec (frameStructure c R)) (𝟙 (Spec (.of (AlgebraicClosure k))))) := by
  let f : Aut (geom (frameStructure c R)) := geometricFrameFrobenius c R p
  let d : Aut (geom (frameStructure c R)) := geometricFrameDeck c R a
  let β : Aut (Spec (.of (AlgebraicClosure k))) := descendedPointFieldIso (k := k) p e
  let γ : Aut (Spec (.of (AlgebraicClosure k))) := 1
  have hf : f.hom ≫ geomToSpec (frameStructure c R) = geomToSpec (frameStructure c R) ≫ β.hom :=
    descendedPointFrobenius_base p (frameStructure c R) e he
  have hd : d.hom ≫ geomToSpec (frameStructure c R) = geomToSpec (frameStructure c R) ≫ γ.hom := by
    change (geometricFrameDeck c R a).hom ≫ geomToSpec (frameStructure c R) =
      geomToSpec (frameStructure c R) ≫ 𝟙 _
    rw [Category.comp_id]
    exact geometricFrameDeck_base c R a
  exact finitePointPermutation (geomToSpec (frameStructure c R)) (d * f ^ r) (γ * β ^ r)
    (semilinear_mul_base _ _ _ _ _ (semilinear_power_base _ _ _ hf r) hd)

end WeilConjectures.CurveTrace.ParallelComponents


