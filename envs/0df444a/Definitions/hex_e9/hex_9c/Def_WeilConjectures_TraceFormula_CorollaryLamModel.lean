-- Prove2me | Definitions.hex_e9.hex_9c.Def_WeilConjectures_TraceFormula_CorollaryLamModel
-- name    : WeilConjectures_TraceFormula_CorollaryLamModel
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-05T18:10:23.282807+00:00
-- url     : https://prove2.me/theorems/e99cc0ae-c3a2-501d-8140-22bb1d635c54
-- title:
--   Compatible systems of flat level models of the cohomology of the constant sheaves Z/l^(n+1)
-- statement:
--   Let $\ell$ be a prime and $X$ a scheme with an endomorphism $g$.
--
--   - `LamModelU`: a compatible system of level models, that is, for every $\nu$ a bounded complex $L_\nu$ of flat $\mathbb Z/\ell^{\nu+1}$-modules (terms in an arbitrary universe) with $H^i(L_\nu)\cong H^i(X,\mathbb Z/\ell^{\nu+1})$, a surjective semilinear reduction $L_{\nu+1}\to L_\nu$ with kernel $\ell^{\nu+1}L_{\nu+1}$, and an action of $g$, all compatible;
--   - `TL`, `Tρ`, `Te`: the truncation $\tau_{\le N}$ of the complex of Godement sections, its reduction maps and the identification of its cohomology;
--   - `truncModel`: when $H^i(X,\mathbb Z/\ell)$ vanishes for $i>N$, the truncated Godement complexes form such a model;
--   - `geomModelU`: the model for the geometric Frobenius of a variety over a finite field.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, « Rapport sur la formule des traces », 4.9-4.12: the complexes $K_n$ computing $H^\bullet(X,\mathbb Z/\ell^{n+1})$, perfect, with $K_n\otimes\mathbb Z/\ell^n\cong K_{n-1}$, realized by flat (Godement) complexes truncated above the cohomological dimension and then by bounded complexes of finite free modules, pp. 95-98 (PDF pp. 100-103). SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_2f.hex_a4.Def_WeilConjectures_CurveTrace_PerfectGodementNormalized
import Definitions.hex_2b.hex_ac.Def_WeilConjectures_CurveTrace_PerfectGodementQuotient
import Definitions.hex_80.hex_57.Def_WeilConjectures_CurveTrace_PerfectGodementQuotientColimits
import Definitions.hex_69.hex_ac.Def_WeilConjectures_CurveTrace_PerfectGodementQuotientExact
import Definitions.hex_49.hex_d3.Def_WeilConjectures_CurveTrace_PerfectGodementSectionInjective
import Definitions.hex_5c.hex_f8.Def_WeilConjectures_CurveTrace_PerfectGodementSectionsColimits
import Definitions.hex_f7.hex_42.Def_WeilConjectures_CurveTrace_PerfectGodementStep
import Definitions.hex_8d.hex_ce.Def_WeilConjectures_CurveTrace_PerfectSectionsEvaluation
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_13.hex_e3.Def_WeilConjectures_Etale_GeometricFrobeniusFactorization
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_5d.hex_a0.Def_WeilConjectures_TraceFormula_CorollaryLamAlg
import Definitions.hex_c8.hex_6d.Def_WeilConjectures_TraceFormula_CorollaryLamCx
import Definitions.hex_b1.hex_7e.Def_WeilConjectures_TraceFormula_CorollaryLamExact
import Definitions.hex_6b.hex_fd.Def_WeilConjectures_TraceFormula_CorollaryLamGodement
import Definitions.hex_3b.hex_cb.Def_WeilConjectures_TraceFormula_LevelExactSequence
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes
import Definitions.hex_00.hex_e6.Def_WeilConjectures_TraceFormula_NoetherFixedFrob
import Theorems.hex_1c.hex_dd.Thm_WeilConjectures_TraceFormula_Lam_GL_powExact
import Theorems.hex_cd.hex_b0.Thm_WeilConjectures_TraceFormula_Lam_Gred_ker

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compatible systems of flat level models of the cohomology of the constant sheaves Z/l^(n+1) -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.Godement
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Scheme.{0})

variable (S : ShortComplex (SmallEtaleAbelianSheaf X))

variable (hS : S.ShortExact)

/-- All columns start with monomorphisms, so the snake boundary has zero source. -/
theorem quotientSnake_zero_kernel : IsZero (quotientSnakeInput X S hS).L₀.X₃ := by
  let T := quotientSnakeInput X S hS
  have : Mono T.v₁₂.τ₃ := inferInstanceAs (Mono ((unit X).app S.X₃))
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_mono T.v₀₁.τ₃).1
  simp only [Category.id_comp, zero_comp]
  apply (cancel_mono T.v₁₂.τ₃).1
  have hw := congrArg (fun a : T.L₀ ⟶ T.L₂ => a.τ₃) T.w₀₂
  simpa only [ShortComplex.comp_τ₃, ShortComplex.zero_τ₃, zero_comp] using hw

include hS in
/-- The actual quotient maps short exact coefficient sequences to short exact sequences. -/
theorem quotient_shortExact : (S.map (quotient X)).ShortExact := by
  let T := quotientSnakeInput X S hS
  have hδ : T.δ = 0 := (quotientSnake_zero_kernel X S hS).eq_of_src _ _
  have hm : Mono T.L₃.f := (T.L₂'.exact_iff_mono hδ).1 T.L₂'_exact
  have : Epi T.L₂.g := (hS.map_of_exact (step X)).epi_g
  have he : Epi T.L₃.g := inferInstance
  exact ShortComplex.ShortExact.mk' T.L₃_exact hm he

/-- The cokernel-normalized Godement quotient preserves finite limits. -/
instance quotient_preservesFiniteLimits : PreservesFiniteLimits (quotient X) := by
  apply (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono (quotient X)).2
  intro S hS
  exact ⟨(quotient_shortExact X S hS).exact, (quotient_shortExact X S hS).mono_f⟩

/-- The iterated Godement quotient preserves finite limits. -/
instance quotientIter_preservesFiniteLimits (q : ℕ) : PreservesFiniteLimits (quotientIter X q) := by
  induction q with
  | zero => change PreservesFiniteLimits (𝟭 _); infer_instance
  | succ q ih =>
    have := ih
    change PreservesFiniteLimits (quotientIter X q ⋙ quotient X)
    exact comp_preservesFiniteLimits _ _

end WeilConjectures.CurveTrace.Godement

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.Godement
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Scheme.{0})

/-- The global sections functor preserves finite limits. -/
instance globalSections_preservesFiniteLimits :
    PreservesFiniteLimits (CompactSupportModel.sectionsFunctor (X := X)) := by
  exact preservesFiniteLimits_of_natIso (sectionsEvaluationIso X).symm

/-- The global sections of each term of the normalized Godement resolution preserve finite limits. -/
instance normalizedTermSections_preservesFiniteLimits (q : ℕ) :
    PreservesFiniteLimits (Normalized.termFunctor X q ⋙ CompactSupportModel.sectionsFunctor) := by
  change PreservesFiniteLimits (quotientIter X q ⋙ (step X ⋙ CompactSupportModel.sectionsFunctor))
  exact comp_preservesFiniteLimits _ _

end WeilConjectures.CurveTrace.Godement

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula

open WeilConjectures.CurveTrace (finitePointPermutation semilinear_power_base descendedPointFrobenius_base)
open WeilConjectures.TraceFormula.Noether (frobAut frobBase)

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k))

/-- `F^* = (τ⁻¹)^*` at level `ν`. -/
theorem pullbackFin_geomFrob (ℓ : ℕ) [Fact ℓ.Prime] (ν i : ℕ) :
    pullbackFin ℓ (geomFrob p c) ν i = pullbackFin ℓ (frobAut p c).hom ν i :=
  AddMonoidHom.ext fun x ↦ pullbackH_geomFrob p c _ i x

variable (e : ℕ) (he : Nat.card k = p ^ e)

omit e he

end WeilConjectures.TraceFormula

noncomputable section

namespace WeilConjectures.TraceFormula.Lam

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.TraceFormula.Model

set_option backward.isDefEq.respectTransparency.types false

section ExactFunctor

variable (E : Ab.{1} ⥤ Ab.{1}) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]

lemma surjective_map {B C : Ab.{1}} (v : B ⟶ C) (hv : Function.Surjective v) :
    Function.Surjective (E.map v) := by
  have : Epi v := (AddCommGrpCat.epi_iff_surjective v).mpr hv
  exact (AddCommGrpCat.epi_iff_surjective (E.map v)).mp inferInstance

end ExactFunctor

variable (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{0})

/-- The functor `E_q` preserves finite limits. -/
instance instPreservesFiniteLimitsAbEq (q : ℕ) : PreservesFiniteLimits (Eq X q) := by
  dsimp only [Eq]
  infer_instance

/-- The functor `E_q` preserves finite colimits. -/
instance instPreservesFiniteColimitsAbEq (q : ℕ) : PreservesFiniteColimits (Eq X q) := by
  dsimp only [Eq]
  infer_instance

/-- The functor `E_q` is additive. -/
instance instAdditiveAbEq (q : ℕ) : (Eq X q).Additive := by
  dsimp only [Eq]
  infer_instance

lemma Gred_chain {j ν : ℕ} (h : j ≤ ν) : Cx.IsChain (GLz ℓ X ν) (GLz ℓ X j) (Gred ℓ X h) :=
  fun i x ↦ (hom_comm_apply (GredMap ℓ X h) (i : ℤ) ((i + 1 : ℕ) : ℤ) x).symm

lemma ψ_natural_hom {j ν : ℕ} (h : j ≤ ν) (q : ℕ) :
    (GredMap ℓ X h).f (q : ℤ) ≫ (ψ ℓ X j q).hom = (ψ ℓ X ν q).hom ≫ (Eq X q).map (redLamG ℓ h) := by
  change CurveTrace.CompactSupportModel.sectionsFunctor.map ((HomologicalComplex.extendMap
      ((CurveTrace.Godement.Normalized.complexFunctor X).map
        ((constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map (redLamG ℓ h)))
      ComplexShape.embeddingUpNat).f (q : ℤ)) ≫
    CurveTrace.CompactSupportModel.sectionsFunctor.map
      ((CurveTrace.Godement.Normalized.complex X (const X (Lam.{0} ℓ j))).extendXIso
        ComplexShape.embeddingUpNat (i := q) (i' := (q : ℤ)) rfl).hom = _
  rw [← Functor.map_comp, HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat
    (i := q) (i' := (q : ℤ)) rfl, Category.assoc, Category.assoc]
  erw [Iso.inv_hom_id, Category.comp_id, Functor.map_comp]
  rfl

lemma ψe_natural {j ν : ℕ} (h : j ≤ ν) (q : ℕ) (x : (GLz ℓ X ν).X q) :
    ψe ℓ X j q (Gred ℓ X h q x) = (Eq X q).map (redLamG ℓ h) (ψe ℓ X ν q x) :=
  congrArg (fun F ↦ F.hom x) (ψ_natural_hom ℓ X h q)

/-- **Surjectivity of the reduction.** -/
theorem Gred_surjective {j ν : ℕ} (h : j ≤ ν) (q : ℕ) :
    Function.Surjective (Gred ℓ X h q) := by
  intro z
  have hs := surjective_map (Eq X q) (redLamG ℓ h) (fun ⟨a⟩ ↦ by
    obtain ⟨b, hb⟩ := ZMod.ringHom_surjective
      (ZMod.castHom (pow_dvd_pow ℓ (Nat.add_le_add_right h 1)) (ZMod (ℓ ^ (j + 1)))) a
    exact ⟨⟨b⟩, ULift.ext _ _ hb⟩)
  obtain ⟨y, hy⟩ := hs (ψe ℓ X j q z)
  refine ⟨(ψe ℓ X ν q).symm y, (ψe ℓ X j q).injective ?_⟩
  rw [ψe_natural, AddEquiv.apply_symm_apply, hy]

theorem Gρ_surjective (ν i : ℕ) : Function.Surjective (Gρ ℓ X ν i) :=
  Gred_surjective ℓ X (Nat.le_succ ν) i

theorem Gρ_ker (ν i : ℕ) (x : (GLz ℓ X (ν + 1)).X i) (hx : Gρ ℓ X ν i x = 0) :
    ∃ y, x = ((ℓ : ZMod (ℓ ^ (ν + 1 + 1))) ^ (ν + 1)) • y :=
  Gred_ker ℓ X (Nat.le_succ ν) i x hx

end WeilConjectures.TraceFormula.Lam

noncomputable section

namespace WeilConjectures.TraceFormula.Lam

open CategoryTheory AlgebraicGeometry WeilConjectures.Etale WeilConjectures.TraceFormula.Model WeilConjectures.TraceFormula TensorProduct

set_option backward.isDefEq.respectTransparency.types false

universe u v

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- **`LamModel` with terms in an arbitrary universe**, with elementary base change. -/
structure LamModelU (X : Scheme.{u}) (g : X ⟶ X) where
  L : ∀ ν, Cx.{0, v} (ZMod (ℓ ^ (ν + 1)))
  flat : ∀ ν i, Module.Flat (ZMod (ℓ ^ (ν + 1))) ((L ν).X i)
  bound : ∀ ν, ∃ M, ∀ i, M < i → Subsingleton ((L ν).X i)
  F : ∀ ν i, (L ν).X i →ₗ[ZMod (ℓ ^ (ν + 1))] (L ν).X i
  F_chain : ∀ ν, Cx.IsChain (L ν) (L ν) (F ν)
  ρ : ∀ ν i, (L (ν + 1)).X i →ₛₗ[redZ (ℓ := ℓ) ν] (L ν).X i
  ρ_chain : ∀ ν, Cx.IsChain (L (ν + 1)) (L ν) (ρ ν)
  ρ_F : ∀ ν, Cx.Htp (L (ν + 1)) (L ν) (fun i ↦ (ρ ν i).comp (F (ν + 1) i))
    fun i ↦ (F ν i).comp (ρ ν i)
  ρ_surj : ∀ ν i, Function.Surjective (ρ ν i)
  ρ_ker : ∀ ν i (x : (L (ν + 1)).X i), ρ ν i x = 0 →
    ∃ y, x = ((ℓ : ZMod (ℓ ^ (ν + 1 + 1))) ^ (ν + 1)) • y
  e : ∀ ν i, Hfin ℓ X ν i ≃+ (L ν).H i
  e_red : ∀ ν i (x : Hfin ℓ X (ν + 1) i),
    e ν i (redH ℓ X ν i x) = Cx.Hmap (ρ_chain ν) i (e (ν + 1) i x)
  e_frob : ∀ ν i (x : Hfin ℓ X ν i),
    e ν i (pullbackFin ℓ g ν i x) = Cx.Hmap (F_chain ν) i (e ν i x)

section Trunc

variable {X : Scheme.{0}} (N : ℕ) (hvan : ∀ i, N < i → Subsingleton (Hfin ℓ X 0 i))
include hvan

/-- `Hⁱ(GLz ν) = 0` for `i > N`. -/
lemma GL_van (ν : ℕ) (i : ℕ) (hi : N < i + 1) (y : (GLz ℓ X ν).X (i + 1))
    (hy : (GLz ℓ X ν).d (i + 1) y = 0) : y ∈ LinearMap.range ((GLz ℓ X ν).d i) := by
  have := Assembly.subsingleton_Hfin ℓ X (i + 1) (hvan (i + 1) hi) ν
  have hs : Subsingleton ((GLz ℓ X ν).H (i + 1)) := (Ge ℓ X ν (i + 1)).symm.toEquiv.subsingleton
  have h0 : (GLz ℓ X ν).cls (⟨y, hy⟩ : (GLz ℓ X ν).cyc (i + 1)) = 0 := Subsingleton.elim _ _
  exact ((GLz ℓ X ν).cls_eq_zero_iff _).mp h0

/-- `Hᴺ⁺¹(GLz ν / ℓ^k) = 0`. -/
lemma GL_vanishMod (ν k : ℕ) (hk : k ≤ ν + 1) :
    VanishMod (GLz ℓ X ν) N ((ℓ : ZMod (ℓ ^ (ν + 1))) ^ k) := by
  rcases k with _ | j
  · rintro w -
    exact ⟨0, w, by rw [map_zero, zero_add, pow_zero, one_smul]⟩
  · have hj : j ≤ ν := by omega
    refine vanishMod_of_red (Gred_chain ℓ X hj) ?_ (Gred_surjective ℓ X hj N)
      (Gred_ker ℓ X hj (N + 1)) fun w' hw' ↦ ?_
    · rw [map_pow, map_natCast, natCast_pow_self]
    · obtain ⟨t, ht⟩ := GL_van ℓ N hvan j N (by omega) w' hw'
      exact ⟨t, ht.symm⟩

/-- **The cycles of degree `N` are `PowExact`.** -/
lemma cyc_powExact (ν j : ℕ) (hj : j ≤ ν + 1) (x : (GLz ℓ X ν).X N) (hx : (GLz ℓ X ν).d N x = 0)
    (hxj : ((ℓ : ZMod (ℓ ^ (ν + 1))) ^ j) • x = 0) :
    ∃ y, (GLz ℓ X ν).d N y = 0 ∧ x = ((ℓ : ZMod (ℓ ^ (ν + 1))) ^ (ν + 1 - j)) • y := by
  obtain ⟨y₀, rfl⟩ := GL_powExact ℓ X ν N j hj x hxj
  obtain ⟨y, hy, hyy⟩ := lemmaP (K := GLz ℓ X ν) (N := N) (a := (ℓ : ZMod (ℓ ^ (ν + 1))) ^ j)
    (b := (ℓ : ZMod (ℓ ^ (ν + 1))) ^ (ν + 1 - j))
    (by rw [← pow_add, Nat.add_sub_cancel' hj, natCast_pow_self])
    (fun v hv ↦ by
      obtain ⟨w, hw⟩ := GL_powExact ℓ X ν (N + 1) (ν + 1 - j) (by omega) v hv
      exact ⟨w, by rw [hw, Nat.sub_sub_self hj]⟩)
    (fun u hu ↦ GL_powExact ℓ X ν (N + 1 + 1) j hj u hu)
    (GL_vanishMod ℓ N hvan ν (ν + 1 - j) (by omega)) hx
  exact ⟨y, hy, hyy.symm⟩

/-- The level `ν` of the model: `τ_{≤N}(GLz ν)`. -/
abbrev TL (X : Scheme.{0}) (M ν : ℕ) : Cx.{0, 1} (ZMod (ℓ ^ (ν + 1))) := trunc (GLz ℓ X ν) M

lemma TL_powExact (ν i : ℕ) : PowExact ℓ (ν + 1) ((TL ℓ X N ν).X i) := by
  intro j hj ⟨x, hx⟩ hxj
  have hxj' : ((ℓ : ZMod (ℓ ^ (ν + 1))) ^ j) • x = 0 := congrArg Subtype.val hxj
  rcases lt_trichotomy i N with h | rfl | h
  · obtain ⟨y, hy⟩ := GL_powExact ℓ X ν i j hj x hxj'
    exact ⟨⟨y, by rw [truncSub_of_lt h]; exact Submodule.mem_top⟩, Subtype.ext hy⟩
  · rw [truncSub_self] at hx
    obtain ⟨y, hy, hyx⟩ := cyc_powExact ℓ i hvan ν j hj x hx hxj'
    exact ⟨⟨y, by rw [truncSub_self]; exact hy⟩, Subtype.ext hyx⟩
  · have : Subsingleton ((TL ℓ X N ν).X i) := subsingleton_trunc (L := GLz ℓ X _) h
    exact ⟨0, Subsingleton.elim _ _⟩

lemma TL_flat (ν i : ℕ) : Module.Flat (ZMod (ℓ ^ (ν + 1))) ((TL ℓ X N ν).X i) :=
  flat_of_powExact ℓ (ν + 1) (TL_powExact ℓ N hvan ν i)

omit hvan in
/-- The truncated `ρ`. -/
abbrev Tρ (ν i : ℕ) : (TL ℓ X N (ν + 1)).X i →ₛₗ[redZ (ℓ := ℓ) ν] (TL ℓ X N ν).X i :=
  truncMap (N := N) (Gρ_chain ℓ X ν) i

omit hvan in
lemma Tρ_chain (ν : ℕ) : Cx.IsChain (TL ℓ X N (ν + 1)) (TL ℓ X N ν) (Tρ ℓ (X := X) N ν) :=
  isChain_truncMap (Gρ_chain ℓ X ν)

/-- **Surjectivity of the truncated `ρ`.** -/
lemma Tρ_surj (ν i : ℕ) : Function.Surjective (Tρ ℓ (X := X) N ν i) := by
  rintro ⟨z, hz⟩
  rcases lt_trichotomy i N with h | rfl | h
  · obtain ⟨y, rfl⟩ := Gρ_surjective ℓ X ν i z
    exact ⟨⟨y, by rw [truncSub_of_lt h]; exact Submodule.mem_top⟩, rfl⟩
  · rw [truncSub_self] at hz
    obtain ⟨y, hy, hyz⟩ := lemmaS (K := GLz ℓ X (ν + 1)) (K' := GLz ℓ X ν) (Gρ_chain ℓ X ν)
      (N := i) (a := (ℓ : ZMod (ℓ ^ (ν + 1 + 1)))) (b := (ℓ : ZMod (ℓ ^ (ν + 1 + 1))) ^ (ν + 1))
      (by rw [← pow_succ, natCast_pow_self])
      (by rw [map_pow, map_natCast, natCast_pow_self])
      (Gρ_surjective ℓ X ν i) (Gρ_ker ℓ X ν (i + 1))
      (fun u hu ↦ by
        obtain ⟨u', hu'⟩ := GL_powExact ℓ X (ν + 1) (i + 1 + 1) (ν + 1) (by omega) u hu
        exact ⟨u', by rw [hu', show ν + 1 + 1 - (ν + 1) = 1 by omega, pow_one]⟩)
      (by simpa using GL_vanishMod ℓ i hvan (ν + 1) 1 (by omega)) hz
    exact ⟨⟨y, by rw [truncSub_self]; exact hy⟩, Subtype.ext hyz⟩
  · have : Subsingleton ((TL ℓ X N ν).X i) := subsingleton_trunc (L := GLz ℓ X _) h
    exact ⟨0, Subsingleton.elim _ _⟩

/-- **Kernel of the truncated `ρ`.** -/
lemma Tρ_ker (ν i : ℕ) (x : (TL ℓ X N (ν + 1)).X i) (hx : Tρ ℓ (X := X) N ν i x = 0) :
    ∃ y, x = ((ℓ : ZMod (ℓ ^ (ν + 1 + 1))) ^ (ν + 1)) • y := by
  obtain ⟨x, hxm⟩ := x
  have hx' : Gρ ℓ X ν i x = 0 := congrArg Subtype.val hx
  rcases lt_trichotomy i N with h | rfl | h
  · obtain ⟨y, hy⟩ := Gρ_ker ℓ X ν i x hx'
    exact ⟨⟨y, by rw [truncSub_of_lt h]; exact Submodule.mem_top⟩, Subtype.ext hy⟩
  · rw [truncSub_self] at hxm
    obtain ⟨y₀, rfl⟩ := Gρ_ker ℓ X ν i x hx'
    obtain ⟨y, hy, hyy⟩ := lemmaP (K := GLz ℓ X (ν + 1)) (N := i)
      (a := (ℓ : ZMod (ℓ ^ (ν + 1 + 1)))) (b := (ℓ : ZMod (ℓ ^ (ν + 1 + 1))) ^ (ν + 1))
      (by rw [← pow_succ', natCast_pow_self])
      (fun v hv ↦ by
        obtain ⟨w, hw⟩ := GL_powExact ℓ X (ν + 1) (i + 1) (ν + 1) (by omega) v hv
        exact ⟨w, by rw [hw, show ν + 1 + 1 - (ν + 1) = 1 by omega, pow_one]⟩)
      (fun u hu ↦ by
        obtain ⟨w, hw⟩ := GL_powExact ℓ X (ν + 1) (i + 1 + 1) 1 (by omega) u (by rwa [pow_one])
        exact ⟨w, by rw [hw, show ν + 1 + 1 - 1 = ν + 1 by omega]⟩)
      (vanishMod_of_red (Gρ_chain ℓ X ν) (by rw [map_pow, map_natCast, natCast_pow_self])
        (Gρ_surjective ℓ X ν i) (Gρ_ker ℓ X ν (i + 1)) fun w' hw' ↦ by
          obtain ⟨t, ht⟩ := GL_van ℓ i hvan ν i (by omega) w' hw'
          exact ⟨t, ht.symm⟩) hxm
    exact ⟨⟨y, by rw [truncSub_self]; exact hy⟩, Subtype.ext hyy.symm⟩
  · have : Subsingleton ((TL ℓ X N (ν + 1)).X i) := subsingleton_trunc (L := GLz ℓ X _) h
    exact ⟨0, Subsingleton.elim _ _⟩

/-- The cohomology of the truncation. -/
def Te (ν i : ℕ) : Hfin ℓ X ν i ≃+ (TL ℓ X N ν).H i :=
  (Ge ℓ X ν i).trans ((isQIso_truncι (GL_van ℓ N hvan ν)).Hequiv
    (isChain_truncι (GLz ℓ X ν) N) i).symm.toAddEquiv

omit hvan in
lemma Hmap_truncι_natural {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
    {L : Cx.{0, 1} R} {L' : Cx.{0, 1} S} {f : ∀ i, L.X i →ₛₗ[σ] L'.X i}
    (hf : Cx.IsChain L L' f) (i : ℕ) (y : (trunc L N).H i) :
    Cx.Hmap (isChain_truncι L' N) i (Cx.Hmap (isChain_truncMap (N := N) hf) i y) =
      Cx.Hmap hf i (Cx.Hmap (isChain_truncι L N) i y) := by
  rw [← Cx.Hmap_comp_apply, ← Cx.Hmap_comp_apply]
  exact Cx.Hmap_congr _ _ (fun _ _ ↦ rfl) i y

lemma Te_natural {ν ν' : ℕ}
    (τ : ZMod (ℓ ^ (ν' + 1)) →+* ZMod (ℓ ^ (ν + 1)))
    {f : ∀ i, (GLz ℓ X ν').X i →ₛₗ[τ] (GLz ℓ X ν).X i} (hf : Cx.IsChain _ _ f) (i : ℕ)
    (x : Hfin ℓ X ν' i) (x' : Hfin ℓ X ν i)
    (hx : Ge ℓ X ν i x' = Cx.Hmap hf i (Ge ℓ X ν' i x)) :
    Te ℓ N hvan ν i x' = Cx.Hmap (isChain_truncMap (N := N) hf) i (Te ℓ N hvan ν' i x) := by
  set Q := (isQIso_truncι (GL_van ℓ N hvan ν)).Hequiv (isChain_truncι (GLz ℓ X ν) N) i
  set Q' := (isQIso_truncι (GL_van ℓ N hvan ν')).Hequiv (isChain_truncι (GLz ℓ X ν') N) i
  have k : Q (Te ℓ N hvan ν i x') = Ge ℓ X ν i x' := Q.apply_symm_apply _
  have k' : Q' (Te ℓ N hvan ν' i x) = Ge ℓ X ν' i x := Q'.apply_symm_apply _
  apply Q.injective
  rw [k, hx, ← k']
  exact (Hmap_truncι_natural N hf i _).symm

end Trunc

/-- **The truncated Godement model**, in `Type 1`. -/
def truncModel {X : Scheme.{0}} (N : ℕ) (hvan : ∀ i, N < i → Subsingleton (Hfin ℓ X 0 i))
    (f : X ⟶ X) [IsIso f] : LamModelU.{0, 1} ℓ X f where
  L := TL ℓ X N
  flat := TL_flat ℓ N hvan
  bound _ := ⟨N, fun _ hi ↦ subsingleton_trunc hi⟩
  F ν := truncMap (N := N) (GF_chain ℓ f ν)
  F_chain ν := isChain_truncMap (GF_chain ℓ f ν)
  ρ := Tρ ℓ N
  ρ_chain := Tρ_chain ℓ N
  ρ_F ν := Cx.Htp.of_eq fun i x ↦ Subtype.ext (Gρ_F ℓ f ν i x.1)
  ρ_surj := Tρ_surj ℓ N hvan
  ρ_ker := Tρ_ker ℓ N hvan
  e := Te ℓ N hvan
  e_red ν i x := Te_natural ℓ N hvan (redZ (ℓ := ℓ) ν) (Gρ_chain ℓ X ν) i x _ (Ge_red ℓ X ν i x)
  e_frob ν i x := Te_natural ℓ N hvan (RingHom.id _) (GF_chain ℓ f ν) i x _ (Ge_frob ℓ f ν i x)

section Geom

variable (p : ℕ) [Fact p.Prime]

/-- **The truncated Godement model of `X_k̄`, for `geomFrob`.** -/
def geomModelU {k : Type} [Field k] [Finite k] [CharP k p] {X : Scheme.{0}}
    (c : X ⟶ Spec (.of k)) (N : ℕ) (hvan : ∀ i, N < i → Subsingleton (Hfin ℓ (geom c) 0 i)) :
    LamModelU.{0, 1} ℓ (geom c) (geomFrob p c) :=
  let M := truncModel ℓ N hvan (Noether.frobAut p c).hom
  { M with
    e_frob := fun ν i x ↦ by
      rw [pullbackFin_geomFrob p c ℓ ν i]
      exact M.e_frob ν i x }

end Geom

end WeilConjectures.TraceFormula.Lam


