-- Prove2me | solution 1 for WeilConjectures.Etale.RSts.germ_relHBaseChange_diagSec
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:46:39.148354+00:00
-- url     : https://prove2.me/submissions/4d525082-50e3-4522-bacb-e96b0ffe3e76

import Mathlib
import Definitions.hex_66.hex_ae.Def_WeilConjectures_Etale_StalkBaseChangeThm
import Definitions.hex_96.hex_93.Def_WeilConjectures_HigherDirectImage_SpConst
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RSts.germ_relHBaseChange_diagSec`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option Elab.async false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale


namespace WeilConjectures.Etale.RSts

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open WeilConjectures.Etale WeilConjectures.HigherDirectImage.Sp

set_option backward.isDefEq.respectTransparency.types false in

/-- The germ of a base-changed class at an étale neighbourhood -/
theorem _root_.solution {X Y Y' : Scheme.{0}} {f : Y ⟶ X} (W : X.Etale) {f' : Y' ⟶ W.left} {g' : Y' ⟶ Y}
    (h : IsPullback g' f' f W.hom) [QuasiCompact f] [QuasiSeparated f] (hqc : QuasiCompact f')
    (hqs : QuasiSeparated f')
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ W.left) (q : ℕ) (G : SmallEtaleAbelianSheaf Y)
    (x : Abelian.Ext (freeSheaf (smallEtaleSiteTopology Y) ((smallEtaleBaseChange f).obj W)) G q) :
    (Scheme.pointSmallEtale p).sheafFiber.map (higherDirectImageBaseChange h q G)
      ((sheafFiberPullbackIso W.hom p).hom.app ((higherDirectImage f q).obj G)
        ((Scheme.pointSmallEtale (p ≫ W.hom)).toPresheafFiber W (Over.homMk p rfl)
          ((higherDirectImage f q).obj G).obj ((toHigherDirectImage f q G).app (op W) x))) =
    (Scheme.pointSmallEtale p).toPresheafFiber (topEtale W.left) (tP p)
      ((higherDirectImage f' q).obj ((smallEtalePullback g').obj G)).obj
      ((toHigherDirectImage f' q ((smallEtalePullback g').obj G)).app (op (topEtale W.left))
        ((relHPre f' q ((smallEtalePullback g').obj G)).map (diagSec W : topEtale W.left ⟶ _).op
          (relHBaseChange h q G W x))) := by
  haveI := hqc
  haveI := hqs
  let Φ := Scheme.pointSmallEtale p
  let R := (higherDirectImage f q).obj G
  let R' := (higherDirectImage f' q).obj ((smallEtalePullback g').obj G)
  let w : (Scheme.pointSmallEtale (p ≫ W.hom)).fiber.obj W := Over.homMk p rfl
  let z := (toHigherDirectImage f q G).app (op W) x
  let y := ((smallEtalePullbackPushforwardAdjunction W.hom).unit.app R).hom.app (op W) z
  let V := (smallEtaleBaseChange W.hom).obj W
  let v := fiberCompEquiv W.hom p W w
  have h₁ := ConcreteCategory.congr_hom (toPresheafFiber_sheafFiberPullbackIso_hom W.hom p R W w) z
  have h₂ := Φ.toPresheafFiber_naturality_apply (higherDirectImageBaseChange h q G).hom V v y
  have h₃ := ShStalk.baseChange_unit h q G W z
  have h₄ := ShStalk.toPush_toHigherDirectImage h q G W x
  have hfib : Φ.fiber.map (diagSec W) (tP p) = v := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change (p ≫ pullback.lift (𝟙 W.left) (𝟙 W.left) rfl) ≫ pullback.fst W.hom W.hom =
        pullback.lift p p _ ≫ pullback.fst W.hom W.hom
      rw [Category.assoc, pullback.lift_fst, Category.comp_id, pullback.lift_fst]
    · change (p ≫ pullback.lift (𝟙 W.left) (𝟙 W.left) rfl) ≫ pullback.snd W.hom W.hom =
        pullback.lift p p _ ≫ pullback.snd W.hom W.hom
      rw [Category.assoc, pullback.lift_snd, Category.comp_id, pullback.lift_snd]
  have h₅ := Φ.toPresheafFiber_w_apply (diagSec W) (tP p) R'.obj
    ((toHigherDirectImage f' q ((smallEtalePullback g').obj G)).app (op V) (relHBaseChange h q G W x))
  have hn := ConcreteCategory.congr_hom
    ((toHigherDirectImage f' q ((smallEtalePullback g').obj G)).naturality (diagSec W).op)
    (relHBaseChange h q G W x)
  rw [hfib] at h₅
  have h₁' : (sheafFiberPullbackIso W.hom p).hom.app R
      ((Scheme.pointSmallEtale (p ≫ W.hom)).toPresheafFiber W w R.obj z) =
        Φ.toPresheafFiber V v ((smallEtalePullback W.hom).obj R).obj y :=
    h₁.trans (ConcreteCategory.comp_apply _ _ _)
  have h₃' := congrArg (fun u ↦ Φ.toPresheafFiber V v R'.obj u) (h₃.trans h₄)
  rw [ConcreteCategory.comp_apply] at hn
  exact (congrArg (fun u ↦ Φ.sheafFiber.map (higherDirectImageBaseChange h q G) u) h₁').trans
    (h₂.trans (h₃'.trans (h₅.symm.trans (congrArg (fun u ↦ Φ.toPresheafFiber (termObj W.left) (tP p)
      R'.obj u) hn.symm))))

end WeilConjectures.Etale.RSts
end

end
