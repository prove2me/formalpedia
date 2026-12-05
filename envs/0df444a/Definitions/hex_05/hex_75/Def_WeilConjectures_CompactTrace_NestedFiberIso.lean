-- Prove2me | Definitions.hex_05.hex_75.Def_WeilConjectures_CompactTrace_NestedFiberIso
-- name    : WeilConjectures_CompactTrace_NestedFiberIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:19:18.026152+00:00
-- url     : https://prove2.me/theorems/0575f0d0-8103-512a-8e3a-09c7a46fd70b
-- title:
--   Pullback of an iterated extension by zero to a base change
-- statement:
--   For étale $a:W\to P$, $J:V\to W$, $j_2:U\to V$, a morphism $g:Y\to P$ and an abelian group $\Lambda$, `nestedFiberIso` is the isomorphism $g^*a_!J_!j_{2!}\Lambda\cong a_{Y!}J_{Y!}j_{2,Y!}\Lambda$, where $a_Y$, $J_Y$, $j_{2,Y}$ are the successive base changes along $g$. It is the composite of the base change isomorphisms for $a_!$, $J_!$ and $j_{2!}$ with the pullback of the constant sheaf.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Lemma 8.2 (3): compatibility of $f_!$ with base change, p. 82 (PDF p. 98). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e1.hex_24.Def_WeilConjectures_Etale_HigherDirectImageLocal
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-! # Definition of `WeilConjectures.CompactTrace.nestedFiberIso` (published as a definition, D328) -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open FiniteFields.Etale Opposite
open WeilConjectures.Etale

def WeilConjectures.CompactTrace.nestedFiberIso {U V W P Y : Scheme.{0}} (a : W ⟶ P) [Etale a]
    (J : V ⟶ W) [Etale J] (j₂ : U ⟶ V) [Etale j₂] (g : Y ⟶ P) (Lambda : Ab.{1}) :
    (smallEtalePullback g).obj ((shriek a).obj ((shriek J).obj ((shriek j₂).obj (const U Lambda)))) ≅
      (shriek (pullback.snd a g)).obj ((shriek (pullback.snd J (pullback.fst a g))).obj
        ((shriek (pullback.snd j₂ (pullback.fst J (pullback.fst a g)))).obj
          (const (pullback j₂ (pullback.fst J (pullback.fst a g))) Lambda))) :=
  (shriekBaseChangeIso a g).app _ ≪≫ (shriek (pullback.snd a g)).mapIso
    ((shriekBaseChangeIso J (pullback.fst a g)).app _ ≪≫
      (shriek (pullback.snd J (pullback.fst a g))).mapIso
        ((shriekBaseChangeIso j₂ (pullback.fst J (pullback.fst a g))).app _ ≪≫
          (shriek (pullback.snd j₂ (pullback.fst J (pullback.fst a g)))).mapIso
            (constIso (pullback.fst j₂ (pullback.fst J (pullback.fst a g))) Lambda)))
end

end


