-- Prove2me | Definitions.hex_29.hex_04.Def_WeilConjectures_CurveTrace_PerfectGaloisPushAction
-- name    : WeilConjectures_CurveTrace_PerfectGaloisPushAction
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:00:32.893312+00:00
-- url     : https://prove2.me/theorems/290428f8-eab8-5a66-a4cb-30d4860d9972
-- title:
--   Automorphisms of an étale cover act on its regular sheaf
-- statement:
--   For an étale $P$ over $X$: `deckBaseChange P g V`: the automorphism of $V\times_XP$ induced by $g\in\operatorname{Aut}P$, functorial and natural in $V$; `regularSheaf P A` $=\pi_*$ of locally constant $A$-valued functions, with `regularSheafIso` to $\pi_*\underline A$; `action`, `actionHom`: the action of $\operatorname{Aut}(P)^{\mathrm{op}}$ by pulling back functions.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 3 to 7: Galois covering trivializing a finite locally constant sheaf, modules over $\Lambda[G]$ and perfect complexes, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b0.hex_9d.Def_WeilConjectures_CurveTrace_LccGaloisComponent
import Definitions.hex_f0.hex_bd.Def_WeilConjectures_CurveTrace_PerfectConstructibleOpen
import Definitions.hex_6b.hex_9a.Def_WeilConjectures_CurveTrace_PerfectGodementFamilyAcyclic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Automorphisms of an étale cover act on its regular sheaf -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.LocConstU

namespace WeilConjectures.CurveTrace.GaloisPush

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}} (P : X.Etale)

/-- The automorphism of a base change induced by an automorphism of the cover. -/
def deckBaseChange (g : Aut P) (V : X.Etale) :
    pullback V.hom P.hom ⟶ pullback V.hom P.hom :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g.hom.left) (by
    rw [Category.assoc, MorphismProperty.Over.w]
    exact pullback.condition)

@[reassoc (attr := simp)] theorem deckBaseChange_fst (g : Aut P) (V : X.Etale) :
    deckBaseChange P g V ≫ pullback.fst V.hom P.hom = pullback.fst _ _ := by
  simp [deckBaseChange]

@[reassoc (attr := simp)] theorem deckBaseChange_snd (g : Aut P) (V : X.Etale) :
    deckBaseChange P g V ≫ pullback.snd V.hom P.hom = pullback.snd _ _ ≫ g.hom.left := by
  simp [deckBaseChange]

@[simp] theorem deckBaseChange_one (V : X.Etale) : deckBaseChange P 1 V = 𝟙 _ := by
  apply pullback.hom_ext
  · simp
  · simp only [deckBaseChange_snd, Category.id_comp]
    change pullback.snd V.hom P.hom ≫ 𝟙 _ = pullback.snd _ _
    simp

theorem deckBaseChange_mul (g h : Aut P) (V : X.Etale) :
    deckBaseChange P (g * h) V = deckBaseChange P h V ≫ deckBaseChange P g V := by
  apply pullback.hom_ext
  · simp
  · simp only [Category.assoc, deckBaseChange_snd, deckBaseChange_snd_assoc]
    rfl

theorem deckBaseChange_naturality (g : Aut P) {V W : X.Etale} (f : V ⟶ W) :
    ((smallEtaleBaseChange P.hom).map f).left ≫ deckBaseChange P g W =
      deckBaseChange P g V ≫ ((smallEtaleBaseChange P.hom).map f).left := by
  apply pullback.hom_ext <;>
    simp [smallEtaleBaseChange, MorphismProperty.Over.pullback_map_left, Category.assoc]

variable (A : Ab.{1})

/-- The pushforward of locally constant functions from an étale cover. -/
abbrev regularSheaf : SmallEtaleAbelianSheaf X :=
  (smallEtalePushforward P.hom).obj (LC (X := P.left) A)

/-- The regular sheaf identified with the pushforward of the constant sheaf. -/
def regularSheafIso : (smallEtalePushforward P.hom).obj (const P.left A) ≅ regularSheaf P A :=
  (smallEtalePushforward P.hom).mapIso (constIsoLC A)

/-- The action of an automorphism of the cover on the regular sheaf. -/
def action (g : (Aut P)ᵐᵒᵖ) : regularSheaf P A ⟶ regularSheaf P A :=
  ObjectProperty.homMk
    { app V := AddCommGrpCat.ofHom
        (LocallyConstant.comapAddMonoidHom (deckBaseChange P g.unop V.unop).base.hom)
      naturality V W f := by
        ext s
        change LocallyConstant (pullback V.unop.hom P.hom : Scheme) A at s
        apply LocallyConstant.ext
        intro x
        change s ((((smallEtaleBaseChange P.hom).map f.unop).left)
            (deckBaseChange P g.unop W.unop x)) =
          s ((deckBaseChange P g.unop V.unop)
            (((smallEtaleBaseChange P.hom).map f.unop).left x))
        exact congrArg s (congrArg (fun k : pullback W.unop.hom P.hom ⟶
          pullback V.unop.hom P.hom => k x) (deckBaseChange_naturality P g.unop f.unop).symm) }

@[simp] theorem action_one : action P A 1 = 𝟙 _ := by
  apply Sheaf.hom_ext
  ext V s
  change LocallyConstant (pullback V.unop.hom P.hom : Scheme) A at s
  apply LocallyConstant.ext
  intro x
  change s (deckBaseChange P 1 V.unop x) = s x
  rw [deckBaseChange_one]
  rfl

theorem action_mul (g h : (Aut P)ᵐᵒᵖ) : action P A (g * h) = action P A h ≫ action P A g := by
  apply Sheaf.hom_ext
  ext V s
  change LocallyConstant (pullback V.unop.hom P.hom : Scheme) A at s
  apply LocallyConstant.ext
  intro x
  change s (deckBaseChange P (h.unop * g.unop) V.unop x) =
    s (deckBaseChange P h.unop V.unop (deckBaseChange P g.unop V.unop x))
  rw [deckBaseChange_mul]
  rfl

/-- The action of the automorphism group on the regular sheaf as a monoid homomorphism. -/
def actionHom : (Aut P)ᵐᵒᵖ →* End (regularSheaf P A) where
  toFun := action P A
  map_one' := action_one P A
  map_mul' := action_mul P A

end WeilConjectures.CurveTrace.GaloisPush


