-- Prove2me | Definitions.hex_17.hex_5d.Def_WeilConjectures_TraceFormula_CorollaryPNHcReduceHeavy2
-- name    : WeilConjectures_TraceFormula_CorollaryPNHcReduceHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T10:52:57.96717+00:00
-- url     : https://prove2.me/theorems/175d59eb-e174-5b8d-96c1-d15083ba97ed
-- title:
--   Cohomology of an extension by zero computed upstairs
-- statement:
--   In the setting of `CorollaryPNHcReduce` with $\Omega$ algebraically closed and $p$ locally projective over $\Omega$: for every sheaf $F$ on $V$ killed by some $N>0$ and every $i$, $H^i(X',a_!F)$ is in bijection with $H^i(X,j_!b_*F)$, where $a:V\to X'$ and $j$ is the open complement of $T$ (`H_shriek_equiv_of_isPullback`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.13 (tag 0DDF), p. 187 (stalks of $R^nf_*$ for proper $f$). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3f.hex_71.Def_WeilConjectures_TraceFormula_AdditivityLongProjHeavy
import Definitions.hex_2e.hex_62.Def_WeilConjectures_TraceFormula_CorollaryPNHcReduceHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomology of an extension by zero computed upstairs -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.ModEll.PNHc

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Finiteness WeilConjectures.TraceFormula.ModEll WeilConjectures.TraceFormula.Additivity WeilConjectures.CurveTrace WeilConjectures.TraceFormula.ModEll.PNCd

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

section Compare

variable (Ω : Type) [Field Ω] [IsAlgClosed Ω] {X X' V T : Scheme.{0}} (p : X' ⟶ X)
  (hp : LocallyProjective Ω p) (k : T ⟶ X) [IsClosedImmersion k] (a : V ⟶ X')
  [IsOpenImmersion a] (b : V ⟶ (openCompl k).toScheme) [IsIso b]
  (hab : IsPullback a b p (jCompl k))

include hp hab in

theorem H_shriek_equiv_of_isPullback (F : SmallEtaleAbelianSheaf V) {N : ℕ} (hN : 0 < N)
    (hF : N • 𝟙 F = 0) (i : ℕ) :
    Nonempty (((shriek a).obj F).H i ≃
      ((shriek (jCompl k)).obj ((smallEtalePushforward b).obj F)).H i) := by
  have := isIso_bcW p k a b hab
  let L := LocClosed.ofOpen k
  let φ := hab.isoIsPullback _ _ (isPullback_bc p k)
  have hφ₁ : φ.hom ≫ pullback.snd (jCompl k) (bcZ L p) ≫ pullback.snd (𝟙 X) p = a :=
    hab.isoIsPullback_hom_fst _ _ _
  have hφ₂ : φ.hom ≫ bcW L p = b := hab.isoIsPullback_hom_snd _ _ _
  let G' := (shriek φ.hom).obj F
  have hG' : N • 𝟙 G' = 0 := nsmul_id_map (shriek φ.hom) hF

  let e₂ := asIso (pullback.snd (𝟙 X) p)
  let eE : extZeroPull' p L G' ≅ (shriek a).obj F :=
    (pushforwardIsoShriek e₂).app _ ≪≫
      ((shriekCompIso (pullback.snd (jCompl k) (bcZ L p)) e₂.hom).app _).symm ≪≫
      ((shriekCompIso φ.hom _).app F).symm ≪≫ (shriekEqIso hφ₁).app F

  let eW : (smallEtalePushforward (bcW L p)).obj G' ≅ (smallEtalePushforward b).obj F :=
    (smallEtalePushforward (bcW L p)).mapIso ((pushforwardIsoShriek φ).app F).symm ≪≫
      ((smallEtalePushforwardComp φ.hom (bcW L p)).app F) ≪≫
      (pushforwardEqIso hφ₂).app F
  let eZ : L.extZero.obj ((smallEtalePushforward (bcW L p)).obj G') ≅
      (shriek (jCompl k)).obj ((smallEtalePushforward b).obj F) :=
    (smallEtalePushforwardId X).app _ ≪≫ (shriek (jCompl k)).mapIso eW
  let c := HcCompactIso_locallyProjective' Ω p hp L G' hN hG' (i : ℤ)
  refine ⟨(HIsoEquiv eE.symm i).trans ((HEquivHH _ i).trans
    ((c.addCommGroupIsoToAddEquiv.toEquiv).trans ?_))⟩
  exact ((DerivedCategory.Plus.homologyFunctor Ab.{1} (i : ℤ)).mapIso
    ((CompactSupportModel.derivedGlobalSections (X := X)).mapIso
      (extPlusSingleIso L _))).addCommGroupIsoToAddEquiv.toEquiv.trans
    ((HEquivHH _ i).symm.trans (HIsoEquiv eZ i))

end Compare

variable (ℓ : ℕ)

end WeilConjectures.TraceFormula.ModEll.PNHc


