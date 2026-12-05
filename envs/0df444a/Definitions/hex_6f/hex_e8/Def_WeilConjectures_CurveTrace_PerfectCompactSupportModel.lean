-- Prove2me | Definitions.hex_6f.hex_e8.Def_WeilConjectures_CurveTrace_PerfectCompactSupportModel
-- name    : WeilConjectures_CurveTrace_PerfectCompactSupportModel
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:18:29.195855+00:00
-- url     : https://prove2.me/theorems/6fe87d42-04a2-5f9d-8608-e8f2e8fdadc3
-- title:
--   A complex computing compactly supported cohomology
-- statement:
--   - `resolution F`: a chosen injective resolution; `globalComplex F`: the Hom complex from $\mathbb Z$ to it, with `globalCohomologyEquiv`: its cohomology is $H^q(X,F)$; it is concentrated in degrees $\ge0$ (instance).
--   - For a closed $i:Z\to X$ with open complement $j$: `supportSheaf i F` $=j_!j^{*}F$, killed by $n$ when $F$ is; `complex i F`: the global complex of `supportSheaf i F`, in degrees $\ge0$ (instance).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.8 (tag 095L): the exact sequence $0\to j_!j^{-1}F\to F\to i_*i^{-1}F\to 0$, p. 116. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3b.hex_7f.Def_WeilConjectures_CurveTrace_HcBasic
import Definitions.hex_db.hex_08.Def_WeilConjectures_CurveTrace_LccPush

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A complex computing compactly supported cohomology -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.CompactSupportModel

variable {X : Scheme.{0}}

/-- A chosen injective resolution of an étale sheaf. -/
abbrev resolution (F : SmallEtaleAbelianSheaf X) : InjectiveResolution F :=
  injectiveResolution F

/-- The global sections complex of the chosen injective resolution. -/
def globalComplex (F : SmallEtaleAbelianSheaf X) : CochainComplex Ab.{1} ℤ :=
  CochainComplex.HomComplex
    ((CochainComplex.singleFunctor (SmallEtaleAbelianSheaf X) 0).obj
      ((constantSheaf (smallEtaleSiteTopology X) Ab.{1}).obj (AddCommGrpCat.of (ULift ℤ))))
    (resolution F).cochainComplex

/-- The cohomology of the global complex is the étale cohomology. -/
def globalCohomologyEquiv (F : SmallEtaleAbelianSheaf X) (q : ℕ) :
    (globalComplex F).homology (q : ℤ) ≃+ F.H q :=
  (CochainComplex.HomComplex.homologyAddEquiv _ _ (q : ℤ)).trans
    (resolution F).extAddEquivCohomologyClass.symm

/-- The global complex is concentrated in nonnegative degrees. Registered as an instance. -/
instance globalComplex_strictlyGE (F : SmallEtaleAbelianSheaf X) :
    (globalComplex F).IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro q hq
  have hz := (resolution F).cochainComplex.isZero_of_isStrictlyGE 0 q hq
  let A := (constantSheaf (smallEtaleSiteTopology X) Ab.{1}).obj (AddCommGrpCat.of (ULift ℤ))
  have : Subsingleton (A ⟶ (resolution F).cochainComplex.X q) := ⟨hz.eq_of_tgt⟩
  have : Subsingleton ((globalComplex F).X q) :=
    (CochainComplex.HomComplex.Cochain.fromSingleEquiv (X := A)
      (K := (resolution F).cochainComplex) (zero_add q)).toEquiv.subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

variable {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- The extension by zero of the restriction to the open complement. -/
abbrev supportSheaf (F : SmallEtaleAbelianSheaf X) : SmallEtaleAbelianSheaf X :=
  (shriek (jCompl i)).obj ((restr (jCompl i)).obj F)

/-- The global complex of the compactly supported sheaf. -/
def complex (F : SmallEtaleAbelianSheaf X) : CochainComplex Ab.{1} ℤ :=
  globalComplex (supportSheaf i F)

/-- The compact support complex is concentrated in nonnegative degrees. Registered as an instance. -/
instance complex_strictlyGE (F : SmallEtaleAbelianSheaf X) : (complex i F).IsStrictlyGE 0 :=
  globalComplex_strictlyGE _

theorem supportSheaf_nsmul {F : SmallEtaleAbelianSheaf X} {n : ℕ} (hn : n • 𝟙 F = 0) :
    n • 𝟙 (supportSheaf i F) = 0 := by
  have hr : n • 𝟙 ((restr (jCompl i)).obj F) = 0 := by
    rw [← (restr (jCompl i)).map_id, ← Functor.map_nsmul, hn, Functor.map_zero]
  rw [← (shriek (jCompl i)).map_id, ← Functor.map_nsmul, hr, Functor.map_zero]

end WeilConjectures.CurveTrace.CompactSupportModel


