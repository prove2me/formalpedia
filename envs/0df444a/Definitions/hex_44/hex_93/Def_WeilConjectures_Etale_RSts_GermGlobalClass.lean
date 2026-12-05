-- Prove2me | Definitions.hex_44.hex_93.Def_WeilConjectures_Etale_RSts_GermGlobalClass
-- name    : WeilConjectures_Etale_RSts_GermGlobalClass
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T22:04:25.636534+00:00
-- url     : https://prove2.me/theorems/44931562-67fe-5369-b5cc-8b5d09fd18dd
-- title:
--   A class on an étale neighbourhood, read as a global class on the base-changed model
-- statement:
--   Let $\sigma:S'\to S$ be étale, $j:X\to P$ an open immersion over $S$, and $j':X'\to P'$ its base change along $\sigma$, given by two cartesian squares ($X'=X\times_PP'$, $P'=P\times_SS'$). For $\nu$ and a class $x\in H^2(P\times_SS',j_!\Lambda_\nu)$ on the étale neighbourhood $(S',\sigma)$, `tsZ` is the class of $H^2(P',j'_!\Lambda_\nu)$ obtained by base change of $x$ along $\sigma$, restriction to the diagonal section, and the identification $v_P^*j_!\Lambda_\nu\cong j'_!\Lambda_\nu$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214 (base change for extension by zero); SGA 4, tome 2, Exp. VIII, 3.2 (stalks as colimits over étale neighbourhoods); E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 6.1, pp. 61–63. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_45.hex_9d.Def_WeilConjectures_PoincareDuality_CurveTraceAux

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A class on an étale neighbourhood, read as a global class on the base-changed model -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

namespace WeilConjectures.Etale.RSts

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open WeilConjectures.Etale WeilConjectures.HigherDirectImage.Sp

/-- The class on the étale neighbourhood `(S', σ)`, as a global class of `H²(P', j'_! Λ_ν)`. -/
noncomputable def tsZ (ℓ : ℕ) [Fact ℓ.Prime] {S S' : Scheme.{0}} (σ : S' ⟶ S) [AlgebraicGeometry.Etale σ]
    {X X' P P' : Scheme.{0}} {cj : X ⟶ P} {cp : P ⟶ S} {cj' : X' ⟶ P'} {cp' : P' ⟶ S'}
    [IsOpenImmersion cj] [IsOpenImmersion cj'] {vX : X' ⟶ X} {vP : P' ⟶ P}
    (hJf : IsPullback vX cj' cj vP) (hPf : IsPullback vP cp' cp σ) (ν : ℕ)
    (x : ToType ((relHPre cp 2 ((shriek cj).obj ((CurveTr.Dsh ℓ X).obj ν))).obj
      (op (Scheme.Etale.mk σ)))) :
    ((shriek cj').obj ((CurveTr.Dsh ℓ X').obj ν)).H 2 :=
  WeilConjectures.P1Proper.ElemFib.extTopEquiv _ 2
    (((Abelian.Ext.mk₀ ((freeSheafFunctor (smallEtaleSiteTopology P')).map (GabberAffine.tZ cp'))).comp
      ((relHPre cp' 2 ((smallEtalePullback vP).obj ((shriek cj).obj ((CurveTr.Dsh ℓ X).obj ν)))).map
        (diagSec (Scheme.Etale.mk σ) : topEtale S' ⟶ _).op
        (relHBaseChange hPf 2 ((shriek cj).obj ((CurveTr.Dsh ℓ X).obj ν))
          (Scheme.Etale.mk σ) x)) (zero_add 2)).comp
      (Abelian.Ext.mk₀ ((shriekCartesianIso cj vP vX cj' hJf).hom.app ((CurveTr.Dsh ℓ X).obj ν) ≫
        (shriek cj').map ((smallEtalePullbackConstantIso vX).hom.app ((CurveTr.Lseq ℓ).obj ν)))) (add_zero 2))

end WeilConjectures.Etale.RSts


