-- Prove2me | Definitions.hex_28.hex_95.Def_RPLib_FX_EtArtinVan_017
-- name    : RPLib_FX_EtArtinVan_017
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T06:07:20.62414+00:00
-- url     : https://prove2.me/theorems/2895ca15-c175-54ee-bab4-2e231a44c764
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 017
-- statement:
--   File 017 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_GalFV`: S4-EtSheaves, part O10d-2(iv-c): the Galois representation on `(F_V)_x̄` is `ρ ∘ galFV`
--   * `S4.Def_RP_EtSheaves_UnramMain`: S4-EtSheaves, O10c part 5: the generic Galois representation of a lisse sheaf is unramified
--   * `S4.Def_RP_EtCompact_LerayG2`: S4-EtCompact, part 41: the Leray step for `g_*` without `R²g_* = 0` (CC4, degrees 1-3)
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_f8.hex_07.Def_RPLib_FX_EtArtinVan_013
import Definitions.hex_8a.hex_b5.Def_RPLib_FX_EtArtinVan_014
import Definitions.hex_c5.hex_39.Def_RPLib_FX_EtArtinVan_015

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 017

Declarations of the formalization of H^n(A^1_k, G) = 0 (n >= 2) for lisse étale sheaves G of Λ-modules
on the affine line over an algebraic closure k of a finite field (l^m Λ = 0, l invertible in k): Galois
covers and induced sheaves F_V, finite étale pushforward, H^2 of Dedekind schemes with l-divisible class
group, and the l-divisibility of class groups of integral closures of k[X], re-hosted declaration by
declaration from the library modules below, on top of the curve and Jacobian libraries RPLib_F2_* and
RPLib_FX_GOSC_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_GalFV`: S4-EtSheaves, part O10d-2(iv-c): the Galois representation on `(F_V)_x̄` is `ρ ∘ galFV`
* `S4.Def_RP_EtSheaves_UnramMain`: S4-EtSheaves, O10c part 5: the generic Galois representation of a lisse sheaf is unramified
* `S4.Def_RP_EtCompact_LerayG2`: S4-EtCompact, part 41: the Leray step for `g_*` without `R²g_* = 0` (CC4, degrees 1-3)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtSheaves_GalFV =====
section

/-!
# S4-EtSheaves, part O10d-2(iv-c): the Galois representation on `(F_V)_x̄` is `ρ ∘ galFV`

Every geometric point `s` of `X = Spec A` lifts to `Y = Spec B` (`exists_lift`); for a lift `l`, the stalk of `F_V`
at `s` is `V` (`stalkFVAt`), an automorphism `τ` of `Spec Ω` over `X` moves `l` by a unique `actOfL τ ∈ G`
(`actOfL_eq_iff`, multiplicative: `actOfL_comp`) and acts on the stalk by `ρ (actOfL τ)` (`stalkAut_stalkFVAt`).
At `x̄ = geomPtAt x` this gives a hom `galFV : Gal(κ(x)^sep/κ(x)) →* G` with open kernel (`isOpen_ker_galFV`, via
the regular representation and discreteness of stalks), and the Galois representation on `(F_V)_x̄` is
`ρ ∘ galFV` (`galRep_FV`, `stalkFVAt_galRep`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A}

section Act

variable (s : GeomPt (SX A)) (l : Spec (CommRingCat.of s.Ω) ⟶ SY C)

theorem actOfL_eq_iff (hl : l ≫ pr C = s.pt) (τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω)) (hτ : τ ≫ s.pt = s.pt)
    (g : C.G) : actOfL s l hl τ hτ = g ↔ τ ≫ l = l ≫ act C g :=
  ⟨fun h => h ▸ actOfL_spec s l hl τ hτ,
    fun h => (existsUnique_act l τ (liftPt_comp s l hl τ hτ)).unique (actOfL_spec s l hl τ hτ) h⟩

end Act

/-- **The Galois group of `κ(x)` acting through `G`**: `σ ↦` the element moving the lift `l` of `x̄`. -/
def galFV (x : SX A) (l : Spec (CommRingCat.of (geomPtAt x).Ω) ⟶ SY C) (hl : l ≫ pr C = (geomPtAt x).pt) :
    Gal x →* C.G where
  toFun σ := actOfL (geomPtAt x) l hl (galSpec x σ) (galSpec_comp x σ)
  map_one' := (actOfL_eq_iff _ l hl _ _ 1).2
    (((congrArg (fun φ : Spec (CommRingCat.of (geomPtAt x).Ω) ⟶ Spec (CommRingCat.of (geomPtAt x).Ω) => φ ≫ l)
      (galSpec_one x)).trans (Category.id_comp l)).trans
      ((Category.comp_id l).symm.trans (congrArg (fun φ => l ≫ φ) (act_one C).symm)))
  map_mul' σ τ := (actOfL_eq_iff _ l hl _ _ _).2 (by
    refine (congrArg (fun φ : Spec (CommRingCat.of (geomPtAt x).Ω) ⟶ Spec (CommRingCat.of (geomPtAt x).Ω) =>
      φ ≫ l) (galSpec_mul x σ τ)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun φ => galSpec x σ ≫ φ) (actOfL_spec _ l hl _ (galSpec_comp x τ))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (fun φ => φ ≫ act C _) (actOfL_spec _ l hl _ (galSpec_comp x σ))).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (fun φ => l ≫ φ) (act_mul C _ _)))

end RamanujanPetersson.EtSheaves.TorSec

end

end

-- ===== S4.Def_RP_EtSheaves_UnramMain =====
section

/-!
# S4-EtSheaves, O10c part 5: the generic Galois representation of a lisse sheaf is unramified

For a lisse `F` on `Spec A` (`A` an integrally closed domain with fraction field `K`), the Galois
representation on the generic stalk `F_η̄` is trivial on the kernel of `Gal(κ(η)^sep/κ(η)) → π₁(Spec A)`
(`galRep_unram`). The fixed field `L0` of its (open) kernel is a finite Galois extension of `K`; its copy
in `K̄` is unramified over `A` (`unram`): an inertia element lifts (`InertiaLift.exists_inertia_lift`) to an
automorphism fixing a chart point (`Plumb.exists_chart`), hence `L0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtSheaves.UnramMain

open GenBr

attribute [local instance] genAlg genAlgSep genTower Plumb.genAlgA

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

attribute [local instance] tower isGaloisK

variable {Λ : Type} [CommRing Λ] (F : EtSh Λ (Spec (CommRingCat.of A)))

theorem fixingSubgroup_L0 (hF : IsLisse Λ F) : (L0 A F).fixingSubgroup = (galRep Λ F (genPt A)).ker :=
  InfiniteGalois.fixingSubgroup_fixedField
    ⟨(galRep Λ F (genPt A)).ker, Subgroup.isClosed_of_isOpen _ (isOpen_ker_galRep hF _)⟩

theorem finiteDimensional_L0 (hF : IsLisse Λ F) : FiniteDimensional (genField A) (L0 A F) :=
  (InfiniteGalois.isOpen_iff_finite _).mp (by
    rw [fixingSubgroup_L0 A F hF]
    exact isOpen_ker_galRep hF _)

theorem isGalois_L0 (hF : IsLisse Λ F) : IsGalois (genField A) (L0 A F) :=
  (InfiniteGalois.normal_iff_isGalois _).mp (by
    rw [fixingSubgroup_L0 A F hF]
    infer_instance)

theorem finK (hF : IsLisse Λ F) : FiniteDimensional K (L0 A F) := by
  have := finiteDimensional_L0 A F hF
  have : Module.Finite K (genField A) := Module.Finite.of_surjective (Algebra.linearMap K (genField A))
    (fun y => ⟨(fracIso A K).symm y, (fracIso A K).apply_symm_apply y⟩)
  exact Module.Finite.trans (genField A) (L0 A F)

/-- `K`-copies of `L0` are finite over `K` (with the `K`-module structure of the `K`-algebra `L0`). -/
theorem finRange (hF : IsLisse Λ F) (j : L0 A F →ₐ[K] AlgebraicClosure K) : FiniteDimensional K j.fieldRange := by
  have := finiteDimensional_L0 A F hF
  have : Module.Finite K (genField A) := Module.Finite.of_surjective (Algebra.linearMap K (genField A))
    (fun y => ⟨(fracIso A K).symm y, (fracIso A K).apply_symm_apply y⟩)
  letI : Module K (L0 A F) := Algebra.toModule
  letI : IsScalarTower K (genField A) (L0 A F) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Module.Finite K (L0 A F) := Module.Finite.trans (genField A) (L0 A F)
  exact Module.Finite.equiv j.equivFieldRange.toLinearEquiv

theorem galK (hF : IsLisse Λ F) : IsGalois K (L0 A F) := by
  have := isGalois_L0 A F hF
  exact IsGalois.of_equiv_equiv (F := genField A) (E := L0 A F) (f := (fracIso A K).symm)
    (g := RingEquiv.refl _) (RingHom.ext fun x => by
      rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply K (genField A) (L0 A F)]
      exact congrArg (algebraMap (genField A) (L0 A F)) ((fracIso A K).apply_symm_apply x))

/-- Any `K`-copy `L` of `L0` inside `K̄` is unramified over `A`. -/
theorem unram [IsIntegrallyClosed A] (hF : IsLisse Λ F) (L : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K L] [IsGalois K L] (e0 : L0 A F ≃ₐ[K] L) : IsUnramifiedSub A K L := by
  intro Q hQ
  have := hQ
  have : IsFractionRing (integralClosure A L) L :=
    integralClosure.isFractionRing_of_finite_extension (A := A) K L
  have : IsIntegrallyClosed (integralClosure A L) := integralClosure.isIntegrallyClosedOfFiniteExtension K
  rw [eq_bot_iff]
  intro τ hτ
  rw [Subgroup.mem_bot]
  let τB : integralClosure A L ≃ₐ[A] integralClosure A L :=
    AlgEquiv.ofRingEquiv (f := MulSemiringAction.toRingEquiv _ (integralClosure A L) τ) (fun a =>
      Subtype.ext (by
        show τ (algebraMap A L a) = algebraMap A L a
        rw [IsScalarTower.algebraMap_apply A K L]
        exact τ.commutes _))
  obtain ⟨R', _, _, P0, u, hu, hcomp, H⟩ :=
    Plumb.exists_chart A F hF ⟨Q.comap (algebraMap A (integralClosure A L)), inferInstance⟩
  have := hu
  obtain ⟨ψ, ι, τ', hψ, hι⟩ := InertiaLift.exists_inertia_lift P0 τ τB (fun _ => rfl) Q
    (fun b => AddSubgroup.mem_inertia.mp hτ b) u hcomp (SeparableClosure (genField A))
  have hN : toGal A K τ' ∈ (L0 A F).fixingSubgroup := by
    rw [fixingSubgroup_L0 A F hF]
    exact MonoidHom.mem_ker.mpr (H ψ (toGal A K τ') hψ)
  have hx : ∀ x, τ x = x := by
    intro x
    have hmem : ι x ∈ L0 A F := by
      obtain ⟨y, hy⟩ := AlgHom.mem_fieldRange.mp
        (mem_fieldRange_of_normal ι (((L0 A F).val.restrictScalars K).comp e0.symm.toAlgHom) x)
      rw [← hy]
      exact (e0.symm y).2
    apply ι.toRingHom.injective
    show ι (τ x) = ι x
    rw [← hι x]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hN (ι x) hmem
  exact AlgEquiv.ext hx

/-- **HEADLINE (O10c).** For lisse `F` on `Spec A` (`A` integrally closed), the Galois representation on the
generic stalk `F_η̄` factors through `π₁(Spec A)`: it is trivial on the kernel of `genToPi1`. -/
theorem galRep_unram [IsIntegrallyClosed A] (hF : IsLisse Λ F) (σ : Gal (genPt A))
    (hσ : genToPi1 A K σ = 1) : galRep Λ F (genPt A) σ = LinearMap.id := by
  have := finiteDimensional_L0 A F hF
  have := isGalois_L0 A F hF
  have := finK A K F hF
  have := galK A K F hF
  let j : L0 A F →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let e0 := j.equivFieldRange
  have : FiniteDimensional K j.fieldRange := finRange A K F hF j
  have : IsGalois K j.fieldRange := IsGalois.of_algEquiv e0
  have hmem : j.fieldRange ∈ unramSet A K := ⟨inferInstance, inferInstance, unram A K F hF j.fieldRange e0⟩
  have hle : j.fieldRange ≤ maxUnram A K := by
    rw [maxUnram_eq_sSup]
    exact le_sSup hmem
  have hker : σ ∈ (galRep Λ F (genPt A)).ker := by
    rw [← fixingSubgroup_L0 A F hF, IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    obtain ⟨z, hz⟩ := AlgHom.mem_fieldRange.mp (mem_fieldRange_of_normal
      (((L0 A F).val.restrictScalars K).comp e0.symm.toAlgHom)
      ((emb A K (SeparableClosure (genField A))).comp (IntermediateField.inclusion hle)) (e0 ⟨y, hy⟩))
    have h2 : ((e0.symm (e0 ⟨y, hy⟩) : L0 A F) : SeparableClosure (genField A)) = y := by
      rw [AlgEquiv.symm_apply_apply]
    have hz' : genEmb A K (IntermediateField.inclusion hle z) = y := hz.trans h2
    rw [← hz']
    exact (genToPi1_eq_one_iff A K σ).mp hσ _
  exact MonoidHom.mem_ker.mp hker

end RamanujanPetersson.EtSheaves.UnramMain

end

end

-- ===== S4.Def_RP_EtCompact_LerayG2 =====
section

/-!
# S4-EtCompact, part 41: the Leray step for `g_*` without `R²g_* = 0` (CC4, degrees 1-3)

Generic (`LerayG`, `adj : L ⊣ R`, `eAB : L A ≅ B`):
* **`H_push_one_eq_zero`**: `Ext¹(A, R F) = 0` when `Ext¹(B, F) = 0` (the edge `H¹(X, g_*F) ↪ H¹(Y, F)`);
* **`H_push_two_eq_zero'`**: `Ext²(A, R N) = 0` when `Ext²(B, -) = 0` and every `A`-section of `R¹R N` lifts to
  `R (I/N)` (no `R²R = 0` needed);
* **`H_push_three_eq_zero`**: `Ext³(A, R N) = 0` when moreover `Ext¹(A, R¹R N) = 0` and the sections of
  `R¹R (I/N)` lift.
Specialised to `pull g ⊣ push g` (étale cohomology `H Λ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

namespace LerayG

open Abelian

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  [EnoughInjectives D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [R.PreservesZeroMorphisms]
  [L.PreservesMonomorphisms] {A : C} {B : D} (eAB : L.obj A ≅ B) [HasExt.{w} C] [HasExt.{w} D]

include adj eAB in
/-- **`Ext²(A, R N) = 0`** when `Ext²(B, -) = 0` and every `A`-section of `R¹R N` lifts to `R (I/N)`. -/
theorem H_push_two_eq_zero' (hη : ∀ (M : D) (e : Ext.{w} B M 2), e = 0) (N : D)
    (hs : ∀ b : A ⟶ R1 R N, ∃ a : A ⟶ R.obj (Qt N), a ≫ cokernel.π (pushπ R N) = b)
    (e : Ext.{w} A (R.obj N) 2) : e = 0 := by
  have : Injective (presA R N).X₂ := injective_push adj (Injective.under N)
  obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ _ (presA_shortExact adj N) e
    (Ext.eq_zero_of_injective _) (show 1 + 1 = 2 from rfl)
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ (presB_shortExact R N) x₃
    (H_push_one_eq_zero adj eAB (Qt N) (H_Qt_one_eq_zero hη N) _) (show 0 + 1 = 1 from rfl)
  obtain ⟨a, ha⟩ := hs (Ext.homEquiv₀ y)
  have hy : y = (Ext.mk₀ a).comp (Ext.mk₀ (cokernel.π (pushπ R N))) (zero_add 0) := by
    rw [Ext.mk₀_comp_mk₀, ha, Ext.mk₀_homEquiv₀_apply]
  have hc : (Ext.mk₀ (cokernel.π (pushπ R N))).comp (presB_shortExact R N).extClass (zero_add 1) = 0 :=
    (presB_shortExact R N).comp_extClass
  rw [hy, Ext.comp_assoc_of_second_deg_zero, hc, Ext.comp_zero, Ext.zero_comp]

end LerayG

open RamanujanPetersson.EtSheaves

universe u

end RamanujanPetersson.EtCompact

end

end


