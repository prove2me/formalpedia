-- Prove2me | Definitions.hex_89.hex_44.Def_WeilConjectures_TraceFormula_CorollaryRqMainHeavy3
-- name    : WeilConjectures_TraceFormula_CorollaryRqMainHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:46:40.206008+00:00
-- url     : https://prove2.me/theorems/89445bdd-502a-5154-a973-30b3d326b45a
-- title:
--   Geometric stalks of high direct images along a relative projective line vanish
-- statement:
--   In the setting of `CorollaryRqMain`, for an étale chart $g:\operatorname{Spec}A\to T$ ($A$ of finite type over $K$, $n$ invertible in $A$) and a separably closed geometric point $s$ of $\operatorname{Spec}A$, the stalk of $R^{q+3}f_*F$ at $g\circ s$ is zero (`isZero_fiber_chart`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.13 (tag 0DDF), p. 187 (stalks of $R^nf_*$ for proper $f$). Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 83.10 (tag 03SC), p. 156 ($H^q(X,F)=0$ for $q>2$, a curve over an algebraically closed field, $F$ torsion). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_e7.hex_99.Thm_FiniteFields_Etale_isConstructibleTorsion_pullback
import Theorems.hex_53.hex_41.Thm_WeilConjectures_CurveTrace_lcc_constructible_field
import Theorems.hex_17.hex_20.Thm_WeilConjectures_TraceFormula_Finiteness_subsingleton_H_of_properCurve_sepClosed
import Definitions.hex_05.hex_ec.Def_WeilConjectures_P1Proper_StalkClosedHeavy2
import Definitions.hex_a1.hex_cc.Def_WeilConjectures_TraceFormula_CorollaryRqChartHeavy
import Definitions.hex_a2.hex_0e.Def_WeilConjectures_TraceFormula_CorollaryRqMain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Geometric stalks of high direct images along a relative projective line vanish -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Rq

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.TraceFormula.Proj
open WeilConjectures.TraceFormula.Finiteness WeilConjectures.Etale.ProperBaseChangeP1

set_option backward.isDefEq.respectTransparency.types false

section General

variable (K : Type) [Field K] [PerfectField K] {T : Scheme.{0}} (t : T ⟶ Spec (.of K))
  [LocallyOfFiniteType t] {Y : Scheme.{0}} {f : Y ⟶ T} (e : Y ≅ P1W T)
  (he : e.hom ≫ P1W.π T = f) {F : SmallEtaleAbelianSheaf Y} (hF : IsConstructibleTorsion F)
  (n : ℕ) (hn : (n : K) ≠ 0) (hnF : n • 𝟙 F = 0)

include hF hn hnF he in

lemma isZero_fiber_chart {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (hnA : IsUnit (n : A)) (g : Spec (.of A) ⟶ T) [Etale g] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of A)) (q : ℕ) :
    IsZero ((Scheme.pointSmallEtale (s ≫ g)).sheafFiber (A := Ab.{1}).obj
      ((higherDirectImage f (q + 3)).obj F)) := by
  let G := (smallEtalePullback (chartLift g ≫ e.inv)).obj F
  have hG : IsConstructibleTorsion G := FiniteFields.Etale.isConstructibleTorsion_pullback _ hF
  have hnG : n • 𝟙 G = 0 := P1Vanish.nsmul_id_pullback _ hnF
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hn Nat.cast_zero)
  have hGt := LambdaInj.isTorsionSheaf_of_nsmul_id hn0 hnG

  let κ := IsLocalRing.ResidueField (OSh s)
  let Fκ : SmallEtaleAbelianSheaf (P1 κ) :=
    (smallEtalePullback (iP1 (IsLocalRing.maximalIdeal (OSh s)))).obj
      ((smallEtalePullback (P1.bcMap A (OSh s))).obj G)
  have hFκ : IsConstructibleTorsion Fκ :=
    FiniteFields.Etale.isConstructibleTorsion_pullback _ (FiniteFields.Etale.isConstructibleTorsion_pullback _ hG)
  have hnFκ : n • 𝟙 Fκ = 0 := P1Vanish.nsmul_id_pullback _ (P1Vanish.nsmul_id_pullback _ hnG)
  have hnκ : (n : κ) ≠ 0 := by
    have := hnA.map ((IsLocalRing.residue (OSh s)).comp (algebraMap A (OSh s)))
    rw [map_natCast] at this
    exact this.ne_zero
  have hgen := WeilConjectures.CurveTrace.lcc_constructible_field (FiniteFields.Etale.isConstructibleTorsion_pullback (genericMap (P1 κ)) hFκ)
  have := WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_properCurve_sepClosed (P1.π κ) n hnκ Fκ hgen hnFκ q
  have hE : Subsingleton (Abelian.Ext (freeSheaf (smallEtaleSiteTopology (P1 κ)) (topEtale _)) Fκ
      (q + 3)) := subsingleton_ext_top_of_H Fκ (q + 3)
  have : Subsingleton (ToType ((Scheme.pointSmallEtale s).sheafFiber.obj
      ((higherDirectImage (P1.π A) (q + 3)).obj G))) :=
    @Equiv.subsingleton _ _ (P1Proper.Assembly.stalkEquivP1_all K s (q + 3) G hGt).toEquiv hE
  refine IsZero.of_iso ?_ ((sheafFiberPullbackIso g s).app _)
  refine IsZero.of_iso ?_ ((Scheme.pointSmallEtale s).sheafFiber.mapIso (chartBC g e he (q + 3) F))
  exact AddCommGrpCat.isZero_of_subsingleton _

end General

open ModEll

end WeilConjectures.TraceFormula.Rq


