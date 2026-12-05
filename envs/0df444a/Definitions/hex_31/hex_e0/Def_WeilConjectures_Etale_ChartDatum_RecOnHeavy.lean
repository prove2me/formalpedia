-- Prove2me | Definitions.hex_31.hex_e0.Def_WeilConjectures_Etale_ChartDatum_RecOnHeavy
-- name    : WeilConjectures_Etale_ChartDatum_RecOnHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-04T01:11:59.080713+00:00
-- url     : https://prove2.me/theorems/31e0df93-eb7e-519f-ba15-20e1310a5ccc
-- title:
--   Model traces and the base trace of a chart datum
-- statement:
--   * `modelTraceLevels` is the chart trace, at levels $\nu$, of a chart $u:W\to\mathbb A^d_K$ with finite model $a$, read in a model $c$ of $W\to\operatorname{Spec}K$ as a map $H^{2d}(c.P,c.j_!\Lambda_\nu)\to\Lambda_\nu$.\n* `chartBaseLevels` is `modelTraceLevels` for the canonical model $(P,\iota j,p)$ of a chart datum.\n* `chartBaseTrace` is the base trace $H^{2d}(P,j_!\iota_!\Lambda_\nu)\to\Lambda_\nu$ obtained through $(\iota j)_!\cong j_!\iota_!$.\n\n**Formalization Note.** This bundle holds only these traces; its body is expensive to elaborate, so it is kept apart and the statements that use it import it from here.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 b), p. 359; Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), II 1.6–1.11, pp. 139–143. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_56.hex_f5.Def_WeilConjectures_Etale_RelativeChartAtHeavy
import Definitions.hex_29.hex_6f.Def_WeilConjectures_Etale_ChartDatum_RecOn

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Model traces and the base trace of a chart datum -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

attribute [instance] ChartDatum.flat ChartDatum.lofp ChartDatum.lqf ChartDatum.fin

set_option backward.isDefEq.respectTransparency.types false in

/-- The chart trace at levels `ν`, read in the model `c` as a map from `H^{2d}(c.P, c.j_! Λ_ν)` to `Λ_ν`. -/
def modelTraceLevels (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0) (d : ℕ)
    {W : Scheme.{0}} {f : W ⟶ Spec (.of K)} (c : Model f) (hc : LocallyProjective K c.p)
    (u : W ⟶ Spec (.of (MvPolynomial (Fin d) K))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [TopologicalSpace.NoetherianSpace W]
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = f)
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p) :
    CurveTr.Dsh ℓ W ⋙ shriek c.j ⋙ Sheaf.functorH.{1, 1} (smallEtaleSiteTopology c.P) (2 * d) ⟶ CurveTr.Lseq ℓ :=
  let S := Spec (.of K)
  let E := terminalEvaluation S
  let e : shriek c.j ⋙ Sheaf.functorH.{1, 1} (smallEtaleSiteTopology c.P) (2 * d) ≅ higher c (2 * d) ⋙ E :=
    Functor.isoWhiskerLeft (shriek c.j) (cohomologyAsHigherSectionsNatIso c.p (2 * d)) ≪≫
      (Functor.associator _ _ E).symm
  (Functor.isoWhiskerLeft (CurveTr.Dsh ℓ W) e).hom ≫
    (Functor.associator _ _ E).inv ≫
    Functor.whiskerRight (relativeChartAt ℓ hℓ K d u a ha (relativePolynomialModel K K d)
      (relativePolynomialModel_locallyProjective K K d) hu c hc) E ≫
    (Functor.associator (CurveTr.Lseq ℓ) (Const S) E).hom ≫
    (Functor.isoWhiskerLeft (CurveTr.Lseq ℓ) (pointConstantSectionsNatIso K)).hom ≫
    (Functor.rightUnitor (CurveTr.Lseq ℓ)).hom

set_option backward.isDefEq.respectTransparency.types false in

/-- `modelTraceLevels` in the canonical model of a chart datum. -/
def chartBaseLevels (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0) (d : ℕ)
    {U P W : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p]
    (hp : LocallyProjective K p) (ι : W ⟶ U) [IsOpenImmersion ι] (D : ChartDatum K d j p ι) :
    CurveTr.Dsh ℓ W ⋙ compactH (ι ≫ j) (2 * d) ⟶ CurveTr.Lseq ℓ :=
  haveI : TopologicalSpace.NoetherianSpace W := D.noeth
  modelTraceLevels ℓ hℓ d (canonicalModel j p ι) hp D.u D.hu D.a D.ha

/-- The base trace `H^{2d}(P, j_! ι_! Λ_ν) ⟶ Λ_ν` of a chart datum. -/
def chartBaseTrace (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0) (d : ℕ)
    {U P W : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p]
    (hp : LocallyProjective K p) (ι : W ⟶ U) [IsOpenImmersion ι] (D : ChartDatum K d j p ι) (ν : ℕ) :
    (compactH j (2 * d)).obj ((shriek ι).obj (const W (Lam.{0} ℓ ν))) ⟶ Lam.{0} ℓ ν :=
  (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology P) (2 * d)).map
      ((shriekCompIso ι j).inv.app (const W (Lam.{0} ℓ ν))) ≫
    (chartBaseLevels ℓ hℓ d j p hp ι D).app ν

end WeilConjectures.Etale


