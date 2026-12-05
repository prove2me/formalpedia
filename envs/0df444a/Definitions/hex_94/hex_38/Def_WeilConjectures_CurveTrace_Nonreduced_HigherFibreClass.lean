-- Prove2me | Definitions.hex_94.hex_38.Def_WeilConjectures_CurveTrace_Nonreduced_HigherFibreClass
-- name    : WeilConjectures_CurveTrace_Nonreduced_HigherFibreClass
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:30:05.117202+00:00
-- url     : https://prove2.me/theorems/94388917-cce1-5165-a2bc-65161444eccd
-- title:
--   The class of a cohomology element in a geometric stalk of $R^rq_*$, and chart coefficient maps
-- statement:
--   * For $q:Z\to S$, a geometric point $s:\operatorname{Spec}\Omega\to S$ ($\Omega$ algebraically closed), $r$ and $z\in H^r(Z,F)$, `higherFibreClass` is the image of the global section of $R^rq_*F$ defined by $z$ in the stalk at $s$.\n* For $u:X\to A$, an open $\iota:A\to P$ and $j:X\to\Gamma$, $p:\Gamma\to P$ with $pj=\iota u$, `chartCoeff` is $M_X\cong u^*M_A\to u^*\iota^*\iota_!M_A\cong(pj)^*\iota_!M_A$ (unit of $\iota_!\dashv\iota^*$).
-- source:
--   Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), I §6, p. 61; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 59.29.5 (tag 03PR), p. 35. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bb.hex_a2.Def_WeilConjectures_CurveTrace_Nonreduced_CompactTransfer
import Definitions.hex_7f.hex_eb.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineTraceMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The class of a cohomology element in a geometric stalk of $R^rq_*$, and chart coefficient maps -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.HigherDirectImage.Sp (tP)
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.CurveTrace.Nonreduced

/-- The image of the global section of `R^r q_* F` defined by `z` in the stalk at the geometric point `s`. -/
def higherFibreClass {Z S : Scheme.{0}} (q : Z ⟶ S) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ S) (r : ℕ) (F : SmallEtaleAbelianSheaf Z) (z : F.H r) :
    ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage q r).obj F)) :=
  (Scheme.pointSmallEtale s).toPresheafFiber (topEtale S) (tP s) ((higherDirectImage q r).obj F).obj
    (higherGlobalSection q r
      ((WeilConjectures.P1Proper.ElemFib.extTopEquiv F r).symm z))

/-- The map `M_X ⟶ (j ≫ p)^* ι_! M_A`, through `u^*` of the unit of `ι_! ⊣ ι^*`. -/
def chartCoeff {X Γ A P : Scheme.{0}} (u : X ⟶ A) (ι : A ⟶ P) [IsOpenImmersion ι] (j : X ⟶ Γ) (p : Γ ⟶ P)
    (h : j ≫ p = u ≫ ι) (M : Ab.{1}) :
    (constantSheaf (smallEtaleSiteTopology X) Ab.{1}).obj M ⟶
      (smallEtalePullback (j ≫ p)).obj
        ((shriek ι).obj ((constantSheaf (smallEtaleSiteTopology A) Ab.{1}).obj M)) :=
  (smallEtalePullbackConstantIso u).inv.app M ≫
    (smallEtalePullback u).map ((shriekAdj ι).unit.app _ ≫ (restrIsoPullback ι).hom.app _) ≫
    (smallEtalePullbackComp u ι).inv.app _ ≫
    eqToHom (congrArg (fun f ↦ (smallEtalePullback f).obj
      ((shriek ι).obj ((constantSheaf (smallEtaleSiteTopology A) Ab.{1}).obj M))) h.symm)

end WeilConjectures.CurveTrace.Nonreduced


