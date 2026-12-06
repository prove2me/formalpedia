-- Prove2me | Definitions.hex_6b.hex_fd.Def_WeilConjectures_TraceFormula_CorollaryLamGodement
-- name    : WeilConjectures_TraceFormula_CorollaryLamGodement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-05T17:57:11.310485+00:00
-- url     : https://prove2.me/theorems/6bfd760f-bbc3-5555-8522-7a2cbf11f74d
-- title:
--   The Godement complex of the constant sheaf Z/l^(n+1), with reduction and Frobenius
-- statement:
--   Let $\ell$ be a prime, $X$ a scheme and $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$. The global sections of the normalized Godement resolution of the constant sheaf $\Lambda_\nu$ on the small étale site of $X$ form a complex of $\Lambda_\nu$-modules computing $H^\bullet(X,\Lambda_\nu)$, with the reduction maps from level $\nu+1$ to level $\nu$ and the action of an automorphism $f$ of $X$.
--
--   - `GK`, `GLz`: the complex of Godement sections, as a complex of abelian groups and as a complex of $\Lambda_\nu$-modules;
--   - `Ge`: the identification $H^i(X,\Lambda_\nu)\cong H^i(GLz_\nu)$;
--   - `redMap`, `Gρ`: the reduction from level $\nu+1$ to level $\nu$, semilinear along $\Lambda_{\nu+1}\to\Lambda_\nu$, and `Ge_red`: its compatibility with `Ge`;
--   - `frobMap`, `GF`: the strict action of $f$, and `Ge_frob`: its compatibility with the pullback on cohomology; `Gρ_F`: reduction and $f$ commute.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, « Rapport sur la formule des traces », 4.12 (b) and (c): the cohomology complexes are computed by Godement resolutions with flat components, compatible with extension of scalars, pp. 97-98 (PDF pp. 102-103); SGA 4, tome 3 (reedition), Exposé XVII, 4.2.10. SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c5.hex_e8.Def_WeilConjectures_CurveTrace_ActionModulesFunctors
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_e5.hex_a8.Def_WeilConjectures_CurveTrace_PerfectGodementExtComparisonMap
import Definitions.hex_2f.hex_a4.Def_WeilConjectures_CurveTrace_PerfectGodementNormalized
import Definitions.hex_a3.hex_0d.Def_WeilConjectures_CurveTrace_PerfectGodementStrictCoefficientSquare
import Definitions.hex_c9.hex_25.Def_WeilConjectures_CurveTrace_PerfectGodementStrictPullback
import Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_c8.hex_6d.Def_WeilConjectures_TraceFormula_CorollaryLamCx
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes
import Theorems.hex_3a.hex_e5.Thm_WeilConjectures_CurveTrace_Godement_Normalized_sectionsExtCohomologyEquiv_coefficient
import Theorems.hex_97.hex_b6.Thm_WeilConjectures_CurveTrace_Godement_sectionsExtCohomologyEquiv_constantPullback
import Theorems.hex_a3.hex_91.Thm_WeilConjectures_CurveTrace_Godement_strictPullbackCoefficient_naturality
import Theorems.hex_2b.hex_db.Thm_WeilConjectures_TraceFormula_Lam_abHomEquiv_naturality

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Godement complex of the constant sheaf Z/l^(n+1), with reduction and Frobenius -/

noncomputable section

namespace WeilConjectures.TraceFormula.Lam

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.TraceFormula.Model
open WeilConjectures.CurveTrace.Godement (strictPullbackCoefficient)

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{0})

lemma lam_killed (ν : ℕ) : (ℓ ^ (ν + 1)) • 𝟙 (Lam.{0} ℓ ν) = 0 := by
  ext ⟨a⟩
  simp only [AddCommGrpCat.hom_nsmul, AddCommGrpCat.hom_id, AddMonoidHom.nsmul_apply,
    AddMonoidHom.id_apply, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply]
  apply ULift.ext
  change (ℓ ^ (ν + 1)) • (a : ZMod (ℓ ^ (ν + 1))) = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

lemma const_killed (ν : ℕ) : (ℓ ^ (ν + 1)) • 𝟙 (const X (Lam.{0} ℓ ν)) = 0 :=
  CurveTrace.TorsionActions.mapKilled (constantSheaf (smallEtaleSiteTopology X) Ab.{1}) _ _
    (lam_killed ℓ ν)

/-- The complex of Godement sections of `Λ_ν`. -/
abbrev GK (ν : ℕ) : CochainComplex Ab.{1} ℤ :=
  CurveTrace.Godement.Normalized.sections X (const X (Lam.{0} ℓ ν))

lemma GK_killed (ν : ℕ) (q : ℕ) (x : (GK ℓ X ν).X (q : ℤ)) : (ℓ ^ (ν + 1)) • x = 0 := by
  have h1 := CurveTrace.Godement.Normalized.term_killed X _ (const X (Lam.{0} ℓ ν)) (const_killed ℓ X ν) q
  have h2 : (ℓ ^ (ν + 1)) • 𝟙 ((CurveTrace.Godement.Normalized.extended X (const X (Lam.{0} ℓ ν))).X
      (q : ℤ)) = 0 := by
    let e := (CurveTrace.Godement.Normalized.complex X (const X (Lam.{0} ℓ ν))).extendXIso
      ComplexShape.embeddingUpNat (i := q) (i' := (q : ℤ)) rfl
    calc (ℓ ^ (ν + 1)) • 𝟙 _ = e.hom ≫ ((ℓ ^ (ν + 1)) • 𝟙 _) ≫ e.inv := by
          rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, e.hom_inv_id]
      _ = 0 := by rw [h1, zero_comp, comp_zero]
  have h3 : (ℓ ^ (ν + 1)) • 𝟙 ((GK ℓ X ν).X (q : ℤ)) = 0 :=
    CurveTrace.TorsionActions.mapKilled (CurveTrace.CompactSupportModel.sectionsFunctor (X := X)) _ _ h2
  have := congrArg (fun φ ↦ φ.hom x) h3
  simpa using this

lemma GK_isZero (ν : ℕ) : IsZero ((GK ℓ X ν).X (-1)) :=
  (CurveTrace.CompactSupportModel.sectionsFunctor (X := X)).map_isZero
    ((CurveTrace.Godement.Normalized.complex X (const X (Lam.{0} ℓ ν))).isZero_extend_X
      ComplexShape.embeddingUpNat (-1) fun i ↦ by
        change ((i : ℕ) : ℤ) ≠ -1
        omega)

/-- **The concrete Godement complex** of level `ν`. -/
abbrev GLz (ν : ℕ) : Cx.{0, 1} (ZMod (ℓ ^ (ν + 1))) := abCx (GK ℓ X ν) _ (GK_killed ℓ X ν)

/-- **`Hⁱ(X, Λ_ν) ≅ Hⁱ(GLz ν)`.** -/
def Ge (ν i : ℕ) : Hfin ℓ X ν i ≃+ (GLz ℓ X ν).H i :=
  (CurveTrace.Godement.Normalized.sectionsExtCohomologyEquiv X (const X (Lam.{0} ℓ ν)) i).symm.trans
    (abHomEquiv _ _ (GK_isZero ℓ X ν) i)

lemma Ge_apply (ν i : ℕ) (y : Hfin ℓ X ν i) :
    Ge ℓ X ν i y = abHomEquiv _ _ (GK_isZero ℓ X ν) i
      ((CurveTrace.Godement.Normalized.sectionsExtCohomologyEquiv X (const X (Lam.{0} ℓ ν)) i).symm y) :=
  rfl

/-- The reduction `GK (ν+1) → GK ν`. -/
abbrev redMap (ν : ℕ) : GK ℓ X (ν + 1) ⟶ GK ℓ X ν :=
  (CurveTrace.CompactSupportModel.sectionsFunctor.mapCochainComplexPlus.map
    (CurveTrace.Godement.Normalized.plusCoefficientMap X
      ((constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map (redLam.{0} ℓ ν)))).hom

lemma map_smul_redZ {M N : Type*} [AddCommGroup M] [AddCommGroup N] {ν : ℕ}
    [Module (ZMod (ℓ ^ (ν + 1 + 1))) M] [Module (ZMod (ℓ ^ (ν + 1))) N] (f : M →+ N)
    (c : ZMod (ℓ ^ (ν + 1 + 1))) (y : M) : f (c • y) = redZ (ℓ := ℓ) ν c • f y :=
  map_zmod_smul (pow_dvd_pow ℓ (Nat.le_succ (ν + 1))) f c y

/-- **`ρ`**, semilinear along `redZ ν`. -/
def Gρ (ν i : ℕ) : (GLz ℓ X (ν + 1)).X i →ₛₗ[redZ (ℓ := ℓ) ν] (GLz ℓ X ν).X i where
  toFun := (redMap ℓ X ν).f (i : ℤ)
  map_add' := map_add _
  map_smul' := map_smul_redZ (M := (GLz ℓ X (ν + 1)).X i) (N := (GLz ℓ X ν).X i) ℓ
    ((redMap ℓ X ν).f (i : ℤ)).hom

lemma Gρ_chain (ν : ℕ) : Cx.IsChain (GLz ℓ X (ν + 1)) (GLz ℓ X ν) (Gρ ℓ X ν) := fun i x ↦
  (hom_comm_apply (redMap ℓ X ν) (i : ℤ) ((i + 1 : ℕ) : ℤ) x).symm

theorem Ge_red (ν i : ℕ) (x : Hfin ℓ X (ν + 1) i) :
    Ge ℓ X ν i (redH ℓ X ν i x) = Cx.Hmap (Gρ_chain ℓ X ν) i (Ge ℓ X (ν + 1) i x) := by
  obtain ⟨v, rfl⟩ := (CurveTrace.Godement.Normalized.sectionsExtCohomologyEquiv X
    (const X (Lam.{0} ℓ (ν + 1))) i).surjective x
  have h := CurveTrace.Godement.Normalized.sectionsExtCohomologyEquiv_coefficient X
    ((constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map (redLam.{0} ℓ ν)) i v
  rw [Ge_apply, Ge_apply, AddEquiv.symm_apply_apply]
  change abHomEquiv _ _ (GK_isZero ℓ X ν) i ((CurveTrace.Godement.Normalized.sectionsExtCohomologyEquiv X
    (const X (Lam.{0} ℓ ν)) i).symm (Sheaf.H.map _ i _)) = _
  rw [← h, AddEquiv.symm_apply_apply]
  exact abHomEquiv_naturality (redMap ℓ X ν) i (GK_isZero ℓ X (ν + 1)) (GK_isZero ℓ X ν)
    (Gρ ℓ X ν) (Gρ_chain ℓ X ν) (fun _ _ ↦ rfl) v

variable {X} (f : X ⟶ X) [IsIso f]

/-- The strict action of `f`. -/
abbrev frobMap (ν : ℕ) : GK ℓ X ν ⟶ GK ℓ X ν :=
  (strictPullbackCoefficient f (const X (Lam.{0} ℓ ν)) (constIso f (Lam.{0} ℓ ν)).hom).hom

/-- **`F`**, linear. -/
def GF (ν i : ℕ) : (GLz ℓ X ν).X i →ₗ[ZMod (ℓ ^ (ν + 1))] (GLz ℓ X ν).X i where
  toFun := (frobMap ℓ f ν).f (i : ℤ)
  map_add' := map_add _
  map_smul' c y := by
    have := map_zmod_smul (M := (GLz ℓ X ν).X i) (N := (GLz ℓ X ν).X i) (dvd_refl _)
      ((frobMap ℓ f ν).f (i : ℤ)).hom c y
    rw [ZMod.castHom_self] at this
    exact this

lemma GF_chain (ν : ℕ) : Cx.IsChain (GLz ℓ X ν) (GLz ℓ X ν) (GF ℓ f ν) := fun i x ↦
  (hom_comm_apply (frobMap ℓ f ν) (i : ℤ) ((i + 1 : ℕ) : ℤ) x).symm

theorem Ge_frob (ν i : ℕ) (x : Hfin ℓ X ν i) :
    Ge ℓ X ν i (pullbackFin ℓ f ν i x) = Cx.Hmap (GF_chain ℓ f ν) i (Ge ℓ X ν i x) := by
  obtain ⟨v, rfl⟩ := (CurveTrace.Godement.Normalized.sectionsExtCohomologyEquiv X
    (const X (Lam.{0} ℓ ν)) i).surjective x
  have h := CurveTrace.Godement.sectionsExtCohomologyEquiv_constantPullback f (Lam.{0} ℓ ν) i v
  rw [Ge_apply, Ge_apply, AddEquiv.symm_apply_apply]
  change abHomEquiv _ _ (GK_isZero ℓ X ν) i ((CurveTrace.Godement.Normalized.sectionsExtCohomologyEquiv X
    (const X (Lam.{0} ℓ ν)) i).symm (pullbackH f (Lam.{0} ℓ ν) i _)) = _
  rw [← h, AddEquiv.symm_apply_apply]
  exact abHomEquiv_naturality (frobMap ℓ f ν) i (GK_isZero ℓ X ν) (GK_isZero ℓ X ν)
    (GF ℓ f ν) (GF_chain ℓ f ν) (fun _ _ ↦ rfl) v

/-- **`ρ ∘ F = F ∘ ρ`**, strictly. -/
theorem Gρ_F (ν i : ℕ) (x : (GLz ℓ X (ν + 1)).X i) :
    Gρ ℓ X ν i (GF ℓ f (ν + 1) i x) = GF ℓ f ν i (Gρ ℓ X ν i x) := by
  have hsq : (smallEtalePullback f).map ((constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map
      (redLam.{0} ℓ ν)) ≫ (constIso f (Lam.{0} ℓ ν)).hom =
      (constIso f (Lam.{0} ℓ (ν + 1))).hom ≫
        (constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map (redLam.{0} ℓ ν) := by
    have hnat := (smallEtalePullbackConstantIso f).hom.naturality (redLam.{0} ℓ ν)
    simp only [Functor.comp_map] at hnat
    exact hnat
  have h := CurveTrace.Godement.strictPullbackCoefficient_naturality f
    ((constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map (redLam.{0} ℓ ν))
    ((constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map (redLam.{0} ℓ ν))
    (constIso f (Lam.{0} ℓ (ν + 1))).hom (constIso f (Lam.{0} ℓ ν)).hom hsq
  exact (congrArg (fun φ ↦ (φ.hom.f (i : ℤ)).hom x) h).symm

end WeilConjectures.TraceFormula.Lam


