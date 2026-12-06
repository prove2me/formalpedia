-- Prove2me | Definitions.hex_b1.hex_7e.Def_WeilConjectures_TraceFormula_CorollaryLamExact
-- name    : WeilConjectures_TraceFormula_CorollaryLamExact
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-05T18:00:19.677108+00:00
-- url     : https://prove2.me/theorems/b17e3dd3-1243-521e-8f92-effc3300e39e
-- title:
--   Exactness properties of the Godement terms of the constant sheaves Z/l^(n+1)
-- statement:
--   Let $\ell$ be a prime and $X$ a scheme. The degree $q$ term of the complex of Godement sections of $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$ is $E_q(\Lambda_\nu)$ for an exact functor $E_q$ from abelian groups to abelian groups (constant sheaf, Godement term, global sections).
--
--   - `Eq`, `ψ`, `ψe`: the functor $E_q$ and the identification of the terms;
--   - `redLamG`, `GredMap`, `Gred`: the reduction $\Lambda_\nu\to\Lambda_j$ for $j\le\nu$, on the complexes and, semilinearly, on the terms.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, « Rapport sur la formule des traces », 4.12 (b) and (c): the cohomology complexes are computed by Godement resolutions with flat components, compatible with extension of scalars, pp. 97-98 (PDF pp. 102-103); SGA 4, tome 3 (reedition), Exposé XVII, 4.2.10. SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_2f.hex_a4.Def_WeilConjectures_CurveTrace_PerfectGodementNormalized
import Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_6b.hex_fd.Def_WeilConjectures_TraceFormula_CorollaryLamGodement
import Definitions.hex_14.hex_04.Def_WeilConjectures_TraceFormula_LevelSystem
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Exactness properties of the Godement terms of the constant sheaves Z/l^(n+1) -/

noncomputable section

namespace WeilConjectures.TraceFormula.Lam

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.TraceFormula.Model

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{0})

/-- The exact functor `E_q = Γ ∘ termFunctor q ∘ const`. -/
abbrev Eq (q : ℕ) : Ab.{1} ⥤ Ab.{1} :=
  constantSheaf (smallEtaleSiteTopology X) Ab.{1} ⋙ CurveTrace.Godement.Normalized.termFunctor X q ⋙
    CurveTrace.CompactSupportModel.sectionsFunctor

/-- `GK ν` in degree `q` is `E_q(Λ_ν)`. -/
def ψ (ν q : ℕ) : (GK ℓ X ν).X (q : ℤ) ≅ (Eq X q).obj (Lam.{0} ℓ ν) :=
  CurveTrace.CompactSupportModel.sectionsFunctor.mapIso
    ((CurveTrace.Godement.Normalized.complex X (const X (Lam.{0} ℓ ν))).extendXIso
      ComplexShape.embeddingUpNat (i := q) (i' := (q : ℤ)) rfl)

/-- `ψ`, as an additive equivalence on the terms of `GLz`. -/
def ψe (ν q : ℕ) : (GLz ℓ X ν).X q ≃+ (Eq X q).obj (Lam.{0} ℓ ν) :=
  (ψ ℓ X ν q).addCommGroupIsoToAddEquiv

/-- The general reduction `Λ_ν → Λ_j`. -/
abbrev redLamG {j ν : ℕ} (h : j ≤ ν) : Lam.{0} ℓ ν ⟶ Lam.{0} ℓ j :=
  AddCommGrpCat.uliftFunctor.{1, 0}.map (finiteEllAdicReduction ℓ h)

/-- The reduction `GK ν → GK j`. -/
abbrev GredMap {j ν : ℕ} (h : j ≤ ν) : GK ℓ X ν ⟶ GK ℓ X j :=
  (CurveTrace.CompactSupportModel.sectionsFunctor.mapCochainComplexPlus.map
    (CurveTrace.Godement.Normalized.plusCoefficientMap X
      ((constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map (redLamG ℓ h)))).hom

/-- The general reduction, semilinear. -/
def Gred {j ν : ℕ} (h : j ≤ ν) (i : ℕ) :
    (GLz ℓ X ν).X i →ₛₗ[ZMod.castHom (pow_dvd_pow ℓ (Nat.add_le_add_right h 1))
      (ZMod (ℓ ^ (j + 1)))] (GLz ℓ X j).X i where
  toFun := (GredMap ℓ X h).f (i : ℤ)
  map_add' := map_add _
  map_smul' := map_zmod_smul (M := (GLz ℓ X ν).X i) (N := (GLz ℓ X j).X i)
    (pow_dvd_pow ℓ (Nat.add_le_add_right h 1)) ((GredMap ℓ X h).f (i : ℤ)).hom

end WeilConjectures.TraceFormula.Lam


