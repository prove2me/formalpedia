-- Prove2me | Definitions.hex_a7.hex_9f.Def_WeilConjectures_TraceFormula_ProjStalkHeavy
-- name    : WeilConjectures_TraceFormula_ProjStalkHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T09:58:45.983137+00:00
-- url     : https://prove2.me/theorems/a79fe327-9627-5130-b142-393a4efdd398
-- title:
--   Stalks of higher direct images along a projective morphism
-- statement:
--   For $f$ a closed subscheme of projective space and a torsion sheaf $F$, the stalk of $R^qf_*F$ at $s$ is the cohomology $H^q$ of the closed fibre `Yκ f s` with coefficients in $F$ (`stalkEquiv_projective`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.13 (tag 0DDF), p. 187 (stalks of higher direct images along a proper morphism). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_dc.hex_29.Thm_WeilConjectures_TraceFormula_Proj_good_Ysh
import Definitions.hex_79.hex_05.Def_WeilConjectures_Etale_ProLimitStalkHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of higher direct images along a projective morphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {Y : Scheme.{0}} (f : Y ⟶ Spec (.of A)) (N : ℕ)
  (j : Y ⟶ PS A N) [IsClosedImmersion j] (hj : j ≫ ProjSpace.π A N = f)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

include K hj in
set_option maxHeartbeats 600000 in

/-- The stalk of `R^q f_* F` at `s` is `H^q` of the closed fibre with coefficients in `F`. -/
noncomputable def stalkEquiv_projective (q : ℕ)
    (F : SmallEtaleAbelianSheaf Y) (hF : HenselPair.IsTorsionSheaf F) :
    have : QuasiCompact f := hj ▸ inferInstance
    have : QuasiSeparated f := hj ▸ inferInstance
    ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage f q).obj F)) ≃+
      Ext (freeSheaf (smallEtaleSiteTopology (Yκ f s)) (topEtale _))
        ((smallEtalePullback (gκ f s ≫ pullback.fst f (tc s))).obj F) q :=
  have : QuasiCompact f := hj ▸ inferInstance
  have : QuasiSeparated f := hj ▸ inferInstance
  let p := pullback.fst f (tc s)
  have : CompactSpace (Ysh s f) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd f (tc s))
  have : QuasiSeparatedSpace (Ysh s f) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd f (tc s))
  let φ₁ : (pstar p).obj F ≅ (smallEtalePullback p).obj F := (CohPb.pstarIso p).app F
  let φ₂ : (smallEtalePullback (gκ f s)).obj ((smallEtalePullback p).obj F) ≅
      (smallEtalePullback (gκ f s ≫ p)).obj F := ((smallEtalePullbackComp (gκ f s) p).app F).symm
  (ShStalk.stalkEquiv s f q F).trans <|
    (AddEquiv.ofBijective (CohColim.push φ₁.hom) (CohPb.ext_postcomp_bijective φ₁ q)).trans <|
    (AddEquiv.ofBijective (GabberAffine.res (gκ f s) ((smallEtalePullback p).obj F) q)
      (WeilConjectures.TraceFormula.Proj.good_Ysh K f N j hj s _ (P1BaseChange.isTorsionSheaf_pullback p hF) q)).trans <|
    AddEquiv.ofBijective (CohColim.push φ₂.hom) (CohPb.ext_postcomp_bijective φ₂ q)

end WeilConjectures.TraceFormula.Proj


