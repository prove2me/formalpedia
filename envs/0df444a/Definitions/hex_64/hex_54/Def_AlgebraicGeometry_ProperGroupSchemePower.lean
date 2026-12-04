-- Prove2me | Definitions.hex_64.hex_54.Def_AlgebraicGeometry_ProperGroupSchemePower
-- name    : AlgebraicGeometry_ProperGroupSchemePower
-- status  : Definition
-- author  : @tomasz
-- created : 2026-12-03T11:45:54.61827+00:00
-- url     : https://prove2.me/theorems/645412f1-ac8c-53ed-b796-09d72180b224
-- title:
--   Multiplication and torsion on proper commutative group schemes
-- statement:
--   Multiplication by an invertible integer is finite. On proper integral commutative group schemes over an algebraically closed field it is surjective on rational points. One finite algebra describes the torsion points over every extension field.
-- source:
--   Stacks Project, Lemma 44.6.7 and Theorem 59.24.1, https://stacks.math.columbia.edu/tag/0BA0.

import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.LinearAlgebra.Prod
import Mathlib.Order.OrderIsoNat
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Tactic.Ring

noncomputable section

section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace PhilipponGroupSchemeInfinitesimal

universe u

variable (K : Type u) [Field K]

local instance oppositeModule (M : Type u) [AddCommGroup M] [Module K M] : Module Kᵐᵒᵖ M :=
  Module.compHom M
    { toFun := MulOpposite.unop
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => mul_comm _ _ }

local instance centralScalar (M : Type u) [AddCommGroup M] [Module K M] : IsCentralScalar K M :=
  ⟨fun _ _ => rfl⟩

/-- The affine scheme of a `K`-algebra with its structure morphism. -/
abbrev specOver (R : Type u) [CommRing R] [Algebra K R] : Over (Spec (.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K R)))

/-- The contravariant map of affine `K`-schemes from a map of algebras. -/
def specMap {R S : Type u} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (f : R →ₐ[K] S) : specOver K S ⟶ specOver K R :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    change (Spec.map (CommRingCat.ofHom f.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K R)) = Spec.map (CommRingCat.ofHom (algebraMap K S))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun m : K →+* S => Spec.map (CommRingCat.ofHom m)) f.comp_algebraMap)

theorem specMap_comp {R S T : Type u} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [CommRing T] [Algebra K T] (f : R →ₐ[K] S) (g : S →ₐ[K] T) :
    specMap K (g.comp f) = specMap K g ≫ specMap K f := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom f.toRingHom ≫ CommRingCat.ofHom g.toRingHom) =
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Spec.map (CommRingCat.ofHom f.toRingHom)
  exact Spec.map_comp _ _

variable {M N P : Type u} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P]

/-- The split square-zero thickening with ideal `M`. -/
abbrev thickening (M : Type u) [AddCommGroup M] [Module K M] :=
  specOver K (TrivSqZeroExt K M)

/-- Inclusion of the reduced base in the square-zero thickening. -/
def reduction (M : Type u) [AddCommGroup M] [Module K M] :
    specOver K K ⟶ thickening K M := specMap K (TrivSqZeroExt.fstHom K K M)

/-- The morphism of square-zero thickenings induced by a linear map of ideals. -/
def thickeningMap (f : M →ₗ[K] N) : thickening K N ⟶ thickening K M :=
  specMap K (TrivSqZeroExt.map f)

theorem reduction_thickeningMap (f : M →ₗ[K] N) :
    reduction K N ≫ thickeningMap K f = reduction K M := by
  rw [reduction, thickeningMap, ← specMap_comp, TrivSqZeroExt.fstHom_comp_map]
  rfl

theorem thickeningMap_comp (f : M →ₗ[K] N) (g : N →ₗ[K] P) :
    thickeningMap K g ≫ thickeningMap K f = thickeningMap K (g.comp f) := by
  simp only [thickeningMap, ← specMap_comp, TrivSqZeroExt.map_comp_map]

theorem thickeningMap_id : thickeningMap K (LinearMap.id : M →ₗ[K] M) = 𝟙 _ := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map (LinearMap.id : M →ₗ[K] M)).toRingHom) = 𝟙 _
  rw [TrivSqZeroExt.map_id]
  exact Spec.map_id _

theorem thickeningMap_zero : thickeningMap K (0 : M →ₗ[K] N) =
    specMap K (TrivSqZeroExt.inlAlgHom K K N) ≫ reduction K M := by
  rw [thickeningMap, reduction, ← specMap_comp]
  congr 1
  apply AlgHom.ext
  intro x
  apply TrivSqZeroExt.ext
  · simp
  · simp

private theorem surjective_of_squareZero {R S : CommRingCat.{u}} (f : R ⟶ S)
    (hs : Function.Surjective f) (hn : RingHom.ker f.hom ^ 2 = ⊥) :
    Function.Surjective (Spec.map f) := by
  intro x
  change x ∈ Set.range (PrimeSpectrum.comap f.hom)
  rw [range_comap_of_surjective S f.hom hs]
  intro z hz
  apply x.isPrime.mem_of_pow_mem 2
  have hz' : z ^ 2 ∈ RingHom.ker f.hom ^ 2 := Ideal.pow_mem_pow hz 2
  rw [hn] at hz'
  exact (bot_le : (⊥ : Ideal R) ≤ x.asIdeal) hz'

private theorem surjective_reduction : Function.Surjective (reduction K M).left :=
  surjective_of_squareZero (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K M).toRingHom)
    TrivSqZeroExt.fst_surjective (TrivSqZeroExt.kerIdeal_sq K M)

private theorem joint_thickeningMap_hom_ext {G : Over (Spec (.of K))}
    {x y : thickening K (M × M) ⟶ G}
    (hl : thickeningMap K (LinearMap.fst K M M) ≫ x =
      thickeningMap K (LinearMap.fst K M M) ≫ y)
    (hr : thickeningMap K (LinearMap.snd K M M) ≫ x =
      thickeningMap K (LinearMap.snd K M M) ≫ y) : x = y := by
  have hxy : reduction K (M × M) ≫ x = reduction K (M × M) ≫ y := by
    have h := congrArg (fun z => reduction K M ≫ z) hl
    simpa only [← Category.assoc, reduction_thickeningMap] using h
  let e := (reduction K (M × M)).left
  let z : Spec (.of K) := IsLocalRing.closedPoint K
  let : Subsingleton ((specOver K K).left) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  obtain ⟨U, hU, hmem, _⟩ := exists_isAffineOpen_mem_and_subset
    (X := G.left) (x := x.left (e z)) (U := ⊤) trivial
  have hrange : Set.range x.left ⊆ Set.range hU.fromSpec := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨w', rfl⟩ := surjective_reduction K w
    rw [hU.range_fromSpec, Subsingleton.elim w' z]
    exact hmem
  have erange : Set.range y.left ⊆ Set.range hU.fromSpec := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨w', rfl⟩ := surjective_reduction K w
    have hw : x.left (e w') = y.left (e w') :=
      congrArg (fun t => t.left w') hxy
    exact hw ▸ hrange ⟨e w', rfl⟩
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift hU.fromSpec x.left hrange)
  obtain ⟨b, hb⟩ := Spec.map_surjective (IsOpenImmersion.lift hU.fromSpec y.left erange)
  have hx : Spec.map a ≫ hU.fromSpec = x.left := ha ▸ IsOpenImmersion.lift_fac _ _ _
  have hy : Spec.map b ≫ hU.fromSpec = y.left := hb ▸ IsOpenImmersion.lift_fac _ _ _
  have ha (f : M × M →ₗ[K] M) (h : thickeningMap K f ≫ x = thickeningMap K f ≫ y) :
      a ≫ CommRingCat.ofHom (TrivSqZeroExt.map f).toRingHom =
        b ≫ CommRingCat.ofHom (TrivSqZeroExt.map f).toRingHom := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, ← cancel_mono hU.fromSpec, Category.assoc, Category.assoc, hx, hy]
    exact congrArg Over.Hom.left h
  have hab : a = b := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    have h₁ := congrArg (fun f : _ ⟶ CommRingCat.of (TrivSqZeroExt K M) => f r)
      (ha (LinearMap.fst K M M) hl)
    have h₂ := congrArg (fun f : _ ⟶ CommRingCat.of (TrivSqZeroExt K M) => f r)
      (ha (LinearMap.snd K M M) hr)
    change TrivSqZeroExt.map (LinearMap.fst K M M) (a.hom r) =
      TrivSqZeroExt.map (LinearMap.fst K M M) (b.hom r) at h₁
    change TrivSqZeroExt.map (LinearMap.snd K M M) (a.hom r) =
      TrivSqZeroExt.map (LinearMap.snd K M M) (b.hom r) at h₂
    apply TrivSqZeroExt.ext
    · simpa only [TrivSqZeroExt.fst_map] using congrArg TrivSqZeroExt.fst h₁
    · apply Prod.ext
      · simpa only [TrivSqZeroExt.snd_map, LinearMap.fst_apply] using congrArg TrivSqZeroExt.snd h₁
      · simpa only [TrivSqZeroExt.snd_map, LinearMap.snd_apply] using congrArg TrivSqZeroExt.snd h₂
  exact Over.OverMorphism.ext (by rw [← hx, ← hy, hab])

open MonObj

private theorem zero_comp_infinitesimal {G : Over (Spec (.of K))} [GrpObj G]
    (x : thickening K M ⟶ G) (hx : reduction K M ≫ x = 1) :
    thickeningMap K (0 : M →ₗ[K] N) ≫ x = 1 := by
  rw [thickeningMap_zero, Category.assoc, hx, comp_one]

/-- A point reducing to the identity turns addition of linear maps on the
square-zero ideal into multiplication of group-valued points. -/
theorem thickeningMap_add_comp {G : Over (Spec (.of K))} [GrpObj G]
    (x : thickening K M ⟶ G) (hx : reduction K M ≫ x = 1) (f g : M →ₗ[K] N) :
    thickeningMap K (f + g) ≫ x = (thickeningMap K f ≫ x) * (thickeningMap K g ≫ x) := by
  let l := LinearMap.inl K M M
  let r := LinearMap.inr K M M
  have hsum : thickeningMap K (l + r) ≫ x =
      (thickeningMap K l ≫ x) * (thickeningMap K r ≫ x) := by
    apply joint_thickeningMap_hom_ext K
    · simp only [comp_mul, ← Category.assoc, thickeningMap_comp, LinearMap.comp_add,
        l, r, LinearMap.fst_comp_inl, LinearMap.fst_comp_inr, add_zero, thickeningMap_id,
        Category.id_comp, zero_comp_infinitesimal K x hx, _root_.mul_one]
    · simp only [comp_mul, ← Category.assoc, thickeningMap_comp, LinearMap.comp_add,
        l, r, LinearMap.snd_comp_inl, LinearMap.snd_comp_inr, zero_add, thickeningMap_id,
        Category.id_comp, zero_comp_infinitesimal K x hx, _root_.one_mul]
  have hl : (f.coprod g).comp l = f := by ext v; simp [l]
  have hr : (f.coprod g).comp r = g := by ext v; simp [r]
  have h := congrArg (fun t => thickeningMap K (f.coprod g) ≫ t) hsum
  simpa only [comp_mul, ← Category.assoc, thickeningMap_comp, LinearMap.comp_add,
    hl, hr] using h

/-- The `n`th power of a point in the square-zero kernel is induced by
scalar multiplication by `n` on the ideal. -/
theorem thickeningMap_nsmul_comp {G : Over (Spec (.of K))} [GrpObj G]
    (x : thickening K M ⟶ G) (hx : reduction K M ≫ x = 1) (n : ℕ) :
    thickeningMap K (n • (LinearMap.id : M →ₗ[K] M)) ≫ x = x ^ n := by
  induction n with
  | zero =>
    rw [zero_nsmul, pow_zero]
    exact zero_comp_infinitesimal K x hx
  | succ n ih =>
    rw [succ_nsmul, thickeningMap_add_comp K x hx, ih, thickeningMap_id, Category.id_comp, pow_succ]

/-- An invertible integer has trivial torsion in the square-zero kernel. -/
theorem eq_one_of_pow_eq_one {G : Over (Spec (.of K))} [GrpObj G]
    (x : thickening K M ⟶ G) (hx : reduction K M ≫ x = 1)
    (n : ℕ) (hn : (n : K) ≠ 0) (hnx : x ^ n = 1) : x = 1 := by
  let f : M →ₗ[K] M := (n : K)⁻¹ • LinearMap.id
  have hf : f.comp (n • (LinearMap.id : M →ₗ[K] M)) = LinearMap.id := by
    apply LinearMap.ext
    intro v
    change (n : K)⁻¹ • (n • v) = v
    rw [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have h := congrArg (fun y => thickeningMap K f ≫ y) ((thickeningMap_nsmul_comp K x hx n).trans hnx)
  simpa only [← Category.assoc, thickeningMap_comp, hf, thickeningMap_id, Category.id_comp, comp_one] using h

/-- Division by an invertible integer preserves the square-zero kernel. -/
theorem exists_pow_eq {G : Over (Spec (.of K))} [GrpObj G]
    (x : thickening K M ⟶ G) (hx : reduction K M ≫ x = 1)
    (n : ℕ) (hn : (n : K) ≠ 0) :
    ∃ y : thickening K M ⟶ G, reduction K M ≫ y = 1 ∧ y ^ n = x := by
  let f : M →ₗ[K] M := (n : K)⁻¹ • LinearMap.id
  let y := thickeningMap K f ≫ x
  have hy : reduction K M ≫ y = 1 := by
    change reduction K M ≫ (thickeningMap K f ≫ x) = 1
    rw [← Category.assoc, reduction_thickeningMap, hx]
  have hf : (n • (LinearMap.id : M →ₗ[K] M)).comp f = LinearMap.id := by
    apply LinearMap.ext
    intro v
    change n • ((n : K)⁻¹ • v) = v
    rw [← Nat.cast_smul_eq_nsmul K, smul_smul, mul_inv_cancel₀ hn, one_smul]
  refine ⟨y, hy, ?_⟩
  rw [← thickeningMap_nsmul_comp K y hy n]
  change thickeningMap K (n • (LinearMap.id : M →ₗ[K] M)) ≫ (thickeningMap K f ≫ x) = x
  rw [← Category.assoc, thickeningMap_comp, hf,
    thickeningMap_id, Category.id_comp]

section SquareZeroExtension

variable {R S A : Type u} [CommRing R] [CommRing S] [CommRing A]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S)
    (hf : RingHom.ker f.toRingHom ^ 2 = ⊥)

private abbrev kernelModule := (RingHom.ker f.toRingHom).restrictScalars K

include hf in
private theorem kernel_mul_eq_zero (x y : kernelModule K f) : (x : R) * (y : R) = 0 := by
  have h : (x : R) * (y : R) ∈ RingHom.ker f.toRingHom ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul x.property y.property
  rwa [hf, Ideal.mem_bot] at h

include hf in
private def evaluateSplit : TrivSqZeroExt K (kernelModule K f) →ₐ[K] R :=
  TrivSqZeroExt.lift (Algebra.ofId K R) (kernelModule K f).subtype
    (kernel_mul_eq_zero K f hf) (fun r x => Algebra.smul_def r (x : R))
    (fun r x => (Algebra.smul_def r (x : R)).trans (mul_comm _ _))

private theorem evaluateSplit_apply (z : TrivSqZeroExt K (kernelModule K f)) :
    evaluateSplit K f hf z = algebraMap K R z.fst + (z.snd : R) := rfl

private theorem evaluateSplit_injective [Nontrivial S] :
    Function.Injective (evaluateSplit K f hf) := by
  intro x y he
  rw [evaluateSplit_apply, evaluateSplit_apply] at he
  have h := congrArg f he
  have hx : f (x.snd : R) = 0 := x.snd.property
  have hy : f (y.snd : R) = 0 := y.snd.property
  rw [map_add, map_add, AlgHom.commutes, AlgHom.commutes, hx, hy, add_zero, add_zero] at h
  have hfst : x.fst = y.fst := (algebraMap K S).injective h
  rw [hfst] at he
  exact TrivSqZeroExt.ext hfst (Subtype.ext (add_left_cancel he))

private def factorThroughSplit (hSquare : RingHom.ker f.toRingHom ^ 2 = ⊥)
    (a : A →+* R) (b : A →+* K)
    (h : f.toRingHom.comp a = (algebraMap K S).comp b) :
    A →+* TrivSqZeroExt K (kernelModule K f) := by
  let d (x : A) : kernelModule K f := ⟨a x - algebraMap K R (b x), by
    change f (a x - algebraMap K R (b x)) = 0
    rw [map_sub, AlgHom.commutes, sub_eq_zero]
    exact RingHom.congr_fun h x⟩
  refine
    { toFun := fun x => (b x, d x)
      map_zero' := TrivSqZeroExt.ext (map_zero b) (Subtype.ext (by simp [d]))
      map_one' := TrivSqZeroExt.ext (map_one b) (Subtype.ext (by simp [d]))
      map_add' := fun x y => TrivSqZeroExt.ext (map_add b x y) (Subtype.ext (by
        change a (x + y) - algebraMap K R (b (x + y)) = (d x : R) + (d y : R)
        simp only [map_add, d]
        ring))
      map_mul' := fun x y => TrivSqZeroExt.ext (map_mul b x y) (Subtype.ext (by
        simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_mk, TrivSqZeroExt.fst_mk, op_smul_eq_smul]
        rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, Algebra.smul_def, Algebra.smul_def]
        change a (x * y) - algebraMap K R (b (x * y)) =
          algebraMap K R (b x) * (d y : R) + algebraMap K R (b y) * (d x : R)
        calc
          _ = (d x : R) * (d y : R) + algebraMap K R (b x) * (d y : R) + algebraMap K R (b y) * (d x : R) := by
            simp only [map_mul, d]
            ring
          _ = _ := by rw [kernel_mul_eq_zero K f hSquare, zero_add])) }

private theorem evaluateSplit_factorThroughSplit (a : A →+* R) (b : A →+* K)
    (h : f.toRingHom.comp a = (algebraMap K S).comp b) :
    (evaluateSplit K f hf).toRingHom.comp (factorThroughSplit K f hf a b h) = a := by
  apply RingHom.ext
  intro x
  change evaluateSplit K f hf (factorThroughSplit K f hf a b h x) = a x
  rw [evaluateSplit_apply]
  change algebraMap K R (b x) + (a x - algebraMap K R (b x)) = a x
  ring

end SquareZeroExtension

section LiftingPoints

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) (hf : RingHom.ker f.toRingHom ^ 2 = ⊥)

private theorem restrict_evaluateSplit {G : Over (Spec (.of K))}
    (x : thickening K (kernelModule K f) ⟶ G) :
    specMap K f ≫ specMap K (evaluateSplit K f hf) ≫ x =
      specMap K (Algebra.ofId K S) ≫ reduction K (kernelModule K f) ≫ x := by
  rw [← Category.assoc, ← Category.assoc, reduction, ← specMap_comp, ← specMap_comp]
  congr 2
  apply AlgHom.ext
  intro z
  change f (evaluateSplit K f hf z) = algebraMap K S z.fst
  rw [evaluateSplit_apply, map_add, AlgHom.commutes, show f (z.snd : R) = 0 from z.snd.property, add_zero]

private theorem exists_split_factor_of_restriction (hs : Function.Surjective f)
    {G : Over (Spec (.of K))} (t : specOver K R ⟶ G) (g : specOver K K ⟶ G)
    (h : specMap K f ≫ t = specMap K (Algebra.ofId K S) ≫ g) :
    ∃ x : thickening K (kernelModule K f) ⟶ G,
      reduction K (kernelModule K f) ≫ x = g ∧ specMap K (evaluateSplit K f hf) ≫ x = t := by
  let z : Spec (.of K) := IsLocalRing.closedPoint K
  let e := (specMap K f).left
  let j := (specMap K (Algebra.ofId K S)).left
  obtain ⟨U, hU, hmem, _⟩ := exists_isAffineOpen_mem_and_subset
    (X := G.left) (x := g.left z) (U := ⊤) trivial
  have hrange₀ : Set.range g.left ⊆ Set.range hU.fromSpec := by
    rintro _ ⟨w, rfl⟩
    change PrimeSpectrum K at w
    rw [hU.range_fromSpec, Subsingleton.elim w z]
    exact hmem
  have hrange : Set.range t.left ⊆ Set.range hU.fromSpec := by
    rintro _ ⟨w, rfl⟩
    have he : Function.Surjective e := surjective_of_squareZero (CommRingCat.ofHom f.toRingHom) hs hf
    obtain ⟨v, rfl⟩ := he w
    have hv : t.left (e v) = g.left (j v) := congrArg (fun m => m.left v) h
    rw [hv]
    exact hrange₀ ⟨j v, rfl⟩
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift hU.fromSpec t.left hrange)
  obtain ⟨b, hb⟩ := Spec.map_surjective (IsOpenImmersion.lift hU.fromSpec g.left hrange₀)
  have ht : Spec.map a ≫ hU.fromSpec = t.left := ha ▸ IsOpenImmersion.lift_fac _ _ _
  have hg : Spec.map b ≫ hU.fromSpec = g.left := hb ▸ IsOpenImmersion.lift_fac _ _ _
  have hab : a ≫ CommRingCat.ofHom f.toRingHom = b ≫ CommRingCat.ofHom (algebraMap K S) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, ← cancel_mono hU.fromSpec, Category.assoc, Category.assoc, ht, hg]
    exact congrArg Over.Hom.left h
  let b₀ : Γ(G.left, U) →+* K := b.hom
  have hab₀ : f.toRingHom.comp a.hom = (algebraMap K S).comp b₀ := congrArg CommRingCat.Hom.hom hab
  let c := CommRingCat.ofHom (factorThroughSplit K f hf a.hom b₀ hab₀)
  let k := Spec.preimage (hU.fromSpec ≫ G.hom)
  have haK : k ≫ a = CommRingCat.ofHom (algebraMap K R) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc, ht]
    exact Over.w t
  have hbK : k ≫ b = CommRingCat.ofHom (algebraMap K K) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc, hg]
    exact Over.w g
  have hcK : k ≫ c = CommRingCat.ofHom (algebraMap K (TrivSqZeroExt K (kernelModule K f))) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    have haK' : a.hom (k.hom r) = algebraMap K R r := congrArg (fun m => m.hom r) haK
    have hbK' : b.hom (k.hom r) = r := congrArg (fun m => m.hom r) hbK
    apply TrivSqZeroExt.ext
    · exact hbK'
    · apply Subtype.ext
      change a.hom (k.hom r) - algebraMap K R (b.hom (k.hom r)) = 0
      rw [haK', hbK', sub_self]
  let x : thickening K (kernelModule K f) ⟶ G :=
    Over.homMk (Spec.map c ≫ hU.fromSpec) (by
      change (Spec.map c ≫ hU.fromSpec) ≫ G.hom = Spec.map _
      rw [Category.assoc, ← Spec.map_preimage (hU.fromSpec ≫ G.hom), ← Spec.map_comp, hcK])
  refine ⟨x, ?_, ?_⟩
  · have hc : c ≫ CommRingCat.ofHom (TrivSqZeroExt.fstHom K K (kernelModule K f)).toRingHom = b := by
      apply CommRingCat.hom_ext
      rfl
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K (kernelModule K f)).toRingHom) ≫
      Spec.map c ≫ hU.fromSpec = g.left
    rw [← Spec.map_comp_assoc, hc, hg]
  · have hc : c ≫ CommRingCat.ofHom (evaluateSplit K f hf).toRingHom = a :=
      CommRingCat.hom_ext (evaluateSplit_factorThroughSplit K f hf a.hom b₀ hab₀)
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (evaluateSplit K f hf).toRingHom) ≫
      Spec.map c ≫ hU.fromSpec = t.left
    rw [← Spec.map_comp_assoc, hc, ht]

include hf in
/-- Division by an invertible integer lifts through any square-zero extension
in the kernel of restriction of group-valued points. -/
theorem exists_pow_eq_of_restriction_one (hs : Function.Surjective f)
    {G : Over (Spec (.of K))} [GrpObj G] (t : specOver K R ⟶ G) (ht : specMap K f ≫ t = 1)
    (n : ℕ) (hn : (n : K) ≠ 0) :
    ∃ y : specOver K R ⟶ G, specMap K f ≫ y = 1 ∧ y ^ n = t := by
  have ht' : specMap K f ≫ t = specMap K (Algebra.ofId K S) ≫ (1 : specOver K K ⟶ G) :=
    ht.trans (comp_one _).symm
  obtain ⟨x, hx, hxt⟩ := exists_split_factor_of_restriction K f hf hs t 1 ht'
  obtain ⟨y, hy, hypow⟩ := exists_pow_eq K x hx n hn
  refine ⟨specMap K (evaluateSplit K f hf) ≫ y, ?_, ?_⟩
  · rw [restrict_evaluateSplit, hy, comp_one]
  · rw [← comp_pow, hypow, hxt]

private theorem evaluateSplit_hom_ext [Nontrivial S] {G : Over (Spec (.of K))}
    {x y : thickening K (kernelModule K f) ⟶ G}
    (h₀ : reduction K (kernelModule K f) ≫ x = reduction K (kernelModule K f) ≫ y)
    (h : specMap K (evaluateSplit K f hf) ≫ x = specMap K (evaluateSplit K f hf) ≫ y) : x = y := by
  let e := (reduction K (kernelModule K f)).left
  let z : Spec (.of K) := IsLocalRing.closedPoint K
  let : Subsingleton ((specOver K K).left) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  obtain ⟨U, hU, hmem, _⟩ := exists_isAffineOpen_mem_and_subset
    (X := G.left) (x := x.left (e z)) (U := ⊤) trivial
  have hrange : Set.range x.left ⊆ Set.range hU.fromSpec := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨w', rfl⟩ := surjective_reduction K w
    rw [hU.range_fromSpec, Subsingleton.elim w' z]
    exact hmem
  have erange : Set.range y.left ⊆ Set.range hU.fromSpec := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨w', rfl⟩ := surjective_reduction K w
    have hw : x.left (e w') = y.left (e w') := congrArg (fun t => t.left w') h₀
    exact hw ▸ hrange ⟨e w', rfl⟩
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift hU.fromSpec x.left hrange)
  obtain ⟨b, hb⟩ := Spec.map_surjective (IsOpenImmersion.lift hU.fromSpec y.left erange)
  have hx : Spec.map a ≫ hU.fromSpec = x.left := ha ▸ IsOpenImmersion.lift_fac _ _ _
  have hy : Spec.map b ≫ hU.fromSpec = y.left := hb ▸ IsOpenImmersion.lift_fac _ _ _
  let φ := CommRingCat.ofHom (evaluateSplit K f hf).toRingHom
  have hab : a ≫ φ = b ≫ φ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, ← cancel_mono hU.fromSpec, Category.assoc, Category.assoc, hx, hy]
    exact congrArg Over.Hom.left h
  have he : a = b := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact evaluateSplit_injective K f hf (congrArg (fun m => m.hom r) hab)
  exact Over.OverMorphism.ext (by rw [← hx, ← hy, he])

include hf in
/-- The kernel of restriction along a square-zero extension has trivial
torsion at integers invertible over the base field. -/
theorem eq_one_of_pow_eq_one_of_restriction_one (hs : Function.Surjective f)
    {G : Over (Spec (.of K))} [GrpObj G] (t : specOver K R ⟶ G)
    (ht : specMap K f ≫ t = 1) (n : ℕ) (hn : (n : K) ≠ 0) (htn : t ^ n = 1) : t = 1 := by
  by_cases hS : Nontrivial S
  · let : Nontrivial S := hS
    have ht' : specMap K f ≫ t = specMap K (Algebra.ofId K S) ≫ (1 : specOver K K ⟶ G) :=
      ht.trans (comp_one _).symm
    obtain ⟨x, hx, hxt⟩ := exists_split_factor_of_restriction K f hf hs t 1 ht'
    have hxpow : x ^ n = 1 := by
      apply evaluateSplit_hom_ext K f hf
      · rw [comp_pow, hx, one_pow, comp_one]
      · rw [comp_pow, hxt, htn, comp_one]
    rw [← hxt, eq_one_of_pow_eq_one K x hx n hn hxpow, comp_one]
  · let : Subsingleton S := not_nontrivial_iff_subsingleton.mp hS
    let a : kernelModule K f := ⟨1, Subsingleton.elim _ _⟩
    have ha : (1 : R) * 1 = 0 := kernel_mul_eq_zero K f hf a a
    let : Subsingleton R := subsingleton_of_zero_eq_one (by simpa using ha.symm)
    let : IsEmpty (specOver K R).left := PrimeSpectrum.isEmpty_iff_subsingleton.mpr inferInstance
    exact Over.OverMorphism.ext ((AlgebraicGeometry.isInitialOfIsEmpty (X := (specOver K R).left)).hom_ext _ _)

end LiftingPoints

end PhilipponGroupSchemeInfinitesimal
end

end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PhilipponGroupSchemeInfinitesimal (specOver specMap eq_one_of_pow_eq_one_of_restriction_one)

noncomputable section

namespace PhilipponGroupSchemePower

open MonObj GrpObj

universe u

variable {K : Type u} [Field K] (G : Over (Spec (.of K))) [GrpObj G]

/-- Multiplication by `n` on a group scheme, written in the multiplicative
notation for its points. -/
abbrev power (n : ℕ) : G ⟶ G := (𝟙 G) ^ n

theorem comp_power {X : Over (Spec (.of K))} (x : X ⟶ G) (n : ℕ) : x ≫ power G n = x ^ n :=
  (MonObj.comp_pow (𝟙 G) n x).trans (congrArg (· ^ n) (Category.comp_id x))

variable [IsCommMonObj G]

/-- Multiplication by an integer invertible in the base field is formally
unramified on a commutative group scheme. -/
theorem formallyUnramified_power (n : ℕ) (hn : (n : K) ≠ 0) :
    FormallyUnramified (power G n).left := by
  apply FormallyUnramified.of_hom_ext
  intro R S φ hs hI g₁ g₂ he hp
  have hr : g₁ ≫ G.hom = g₂ ≫ G.hom := by
    calc
      _ = (g₁ ≫ (power G n).left) ≫ G.hom := by rw [Category.assoc, Over.w]
      _ = _ := by rw [hp, Category.assoc, Over.w]
  let k := (Spec.preimage (g₁ ≫ G.hom)).hom
  let : Algebra K R := k.toAlgebra
  let : Algebra K S := (φ.hom.comp k).toAlgebra
  let f : R →ₐ[K] S := ⟨φ.hom, fun _ => rfl⟩
  let x : specOver K R ⟶ G := Over.homMk g₁ (Spec.map_preimage (g₁ ≫ G.hom)).symm
  let y : specOver K R ⟶ G := Over.homMk g₂ (hr.symm.trans (Over.w x))
  have hxy : specMap K f ≫ x = specMap K f ≫ y := Over.OverMorphism.ext he
  have hnx : x ^ n = y ^ n := by
    rw [← comp_power G x n, ← comp_power G y n]
    exact Over.OverMorphism.ext hp
  have h₀ : specMap K f ≫ (x * y⁻¹) = 1 := by
    rw [comp_mul, comp_inv, hxy, mul_inv_cancel]
  have h₁ : (x * y⁻¹) ^ n = 1 := by rw [mul_pow, inv_pow, hnx, mul_inv_cancel]
  have h := eq_one_of_pow_eq_one_of_restriction_one K f hI hs (x * y⁻¹) h₀ n hn h₁
  exact congrArg Over.Hom.left (mul_inv_eq_one.mp h)

private theorem locallyQuasiFinite_of_unramified {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [FormallyUnramified f] : LocallyQuasiFinite f := by
  constructor
  intro U hU V hV e
  let g := (f.appLE U V e).hom
  let : Algebra Γ(Y, U) Γ(X, V) := g.toAlgebra
  let : Algebra.FiniteType Γ(Y, U) Γ(X, V) := f.finiteType_appLE hU hV e
  let : Algebra.FormallyUnramified Γ(Y, U) Γ(X, V) := f.formallyUnramified_appLE hU hV e
  exact inferInstanceAs (Algebra.QuasiFinite Γ(Y, U) Γ(X, V))

/-- Multiplication by an invertible integer on a proper commutative group
scheme over a field is finite. -/
theorem finite_power [IsProper G.hom] (n : ℕ) (hn : (n : K) ≠ 0) : IsFinite (power G n).left := by
  let f := (power G n).left
  let : IsProper (f ≫ G.hom) := (Over.w (power G n)).symm ▸ inferInstanceAs (IsProper G.hom)
  let : IsProper f := IsProper.of_comp f G.hom
  let : FormallyUnramified f := formallyUnramified_power G n hn
  let : LocallyQuasiFinite f := locallyQuasiFinite_of_unramified f
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

private theorem surjective_of_proper_locallyQuasiFinite_endomorphism {X : Scheme.{u}}
    [IsIntegral X] [NoetherianSpace X] (f : X ⟶ X) [IsProper f] [LocallyQuasiFinite f] :
    Function.Surjective f := by
  by_contra hn
  let eta := genericPoint X
  have hclosed : IsClosed (Set.range f) := f.isClosedMap.isClosed_range
  have hne : eta ≠ f eta := by
    intro he
    have hη : eta ∈ Set.range f := ⟨eta, he.symm⟩
    have hc : closure ({eta} : Set X) ⊆ Set.range f := closure_minimal (Set.singleton_subset_iff.mpr hη) hclosed
    have hc' : closure ({eta} : Set X) = Set.univ := genericPoint_closure X
    rw [hc'] at hc
    exact hn (Set.range_eq_univ.mp (Set.univ_subset_iff.mp hc))
  let q (j : ℕ) := (f : X → X)^[j] eta
  have hstep (j : ℕ) : q (j + 1) = f (q j) := Function.iterate_succ_apply' _ _ _
  have hspec (j : ℕ) : q j ⤳ q (j + 1) := by
    induction j with
    | zero => exact genericPoint_specializes _
    | succ j ih => simpa only [← hstep] using ih.map f.continuous
  have hneq (j : ℕ) : q j ≠ q (j + 1) := by
    induction j with
    | zero => exact hne
    | succ j ih =>
      intro he
      apply ih
      have h₁ : q j ∈ f ⁻¹' ({q (j + 1)} : Set X) := Set.mem_singleton_iff.mpr (hstep j).symm
      have h₂ : q (j + 1) ∈ f ⁻¹' ({q (j + 1)} : Set X) :=
        Set.mem_singleton_iff.mpr ((hstep (j + 1)).symm.trans he.symm)
      exact (f.isDiscrete_preimage_singleton _).eq_of_specializes (hspec j) h₁ h₂
  let C (j : ℕ) : Closeds X := ⟨closure ({q j} : Set X), isClosed_closure⟩
  apply not_strictAnti_of_wellFoundedLT C
  apply strictAnti_nat_of_succ_lt
  intro j
  refine lt_of_le_of_ne (hspec j).closure_subset ?_
  intro he
  have hle : C j ≤ C (j + 1) := he.ge
  exact hneq j (inseparable_iff_eq.mp ((hspec j).antisymm (specializes_iff_closure_subset.mpr hle)))

/-- Multiplication by an invertible integer on a proper integral commutative
group scheme over a field is surjective. -/
theorem surjective_power [IsProper G.hom] [IsIntegral G.left]
    (n : ℕ) (hn : (n : K) ≠ 0) : Surjective (power G n).left := by
  let f := (power G n).left
  let : IsFinite f := finite_power G n hn
  let : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  let : CompactSpace G.left := QuasiCompact.compactSpace_of_compactSpace G.hom
  let : IsNoetherian G.left := ⟨⟩
  exact ⟨surjective_of_proper_locallyQuasiFinite_endomorphism f⟩

/-- Over an algebraically closed field, points of a proper integral
commutative group scheme are divisible by each invertible integer. -/
theorem surjective_pow_points [IsAlgClosed K] [IsProper G.hom] [IsIntegral G.left]
    (n : ℕ) (hn : (n : K) ≠ 0) :
    Function.Surjective (fun t : specOver K K ⟶ G => t ^ n) := by
  intro y
  let f := (power G n).left
  let : IsFinite f := finite_power G n hn
  let : Surjective f := surjective_power G n hn
  let z := IsLocalRing.closedPoint K
  have hbase : (specOver K K).hom = 𝟙 _ := Spec.map_id _
  have hy : y.left ≫ G.hom = 𝟙 _ := (Over.w y).trans hbase
  have hyc : IsClosed ({y.left z} : Set G.left) := (pointEquivClosedPoint G.hom ⟨y.left, hy⟩).property
  obtain ⟨x, hx⟩ := f.surjective (y.left z)
  have hxc : IsClosed ({x} : Set G.left) := isClosed_of_subset_discrete_closed
    (Set.singleton_subset_iff.mpr hx) (f.isDiscrete_preimage_singleton (y.left z)) (hyc.preimage f.continuous)
  let t : specOver K K ⟶ G := Over.homMk (pointOfClosedPoint G.hom x hxc)
    ((pointOfClosedPoint_comp G.hom x hxc).trans hbase.symm)
  refine ⟨t, ?_⟩
  change t ^ n = y
  rw [← comp_power G t n]
  apply Over.OverMorphism.ext
  apply ext_of_apply_closedPoint_eq G.hom ((Over.w _).trans hbase) hy
  change f (pointOfClosedPoint G.hom x hxc z) = y.left z
  rw [pointOfClosedPoint_apply, hx]

end PhilipponGroupSchemePower
end

end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open PhilipponGroupSchemeInfinitesimal (specOver specMap)
open PhilipponGroupSchemePower (power comp_power finite_power)

noncomputable section

namespace PhilipponGroupSchemeTorsionPoints

universe u

variable {K : Type u} [Field K]

private def structureHom (W : Over (Spec (.of K))) [IsAffine W.left] :
    CommRingCat.of K ⟶ Γ(W.left, ⊤) := Spec.preimage (W.left.isoSpec.inv ≫ W.hom)

private def pointsEquiv {W : Over (Spec (.of K))} [IsAffine W.left]
    (L : Type u) [CommRing L] [Algebra K L] :
    letI : Algebra K Γ(W.left, ⊤) := (structureHom W).hom.toAlgebra
    (specOver K L ⟶ W) ≃ (Γ(W.left, ⊤) →ₐ[K] L) := by
  let k := structureHom W
  let : Algebra K Γ(W.left, ⊤) := k.hom.toAlgebra
  let e := W.left.isoSpec
  have hk : Spec.map k = e.inv ≫ W.hom := Spec.map_preimage _
  let forward (a : specOver K L ⟶ W) : Γ(W.left, ⊤) →ₐ[K] L := by
    let f := Spec.preimage (a.left ≫ e.hom)
    have hf : k ≫ f = CommRingCat.ofHom (algebraMap K L) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, hk, Category.assoc, e.hom_inv_id_assoc]
      exact Over.w a
    exact ⟨f.hom, fun c => congrArg (fun m => m.hom c) hf⟩
  let backward (a : Γ(W.left, ⊤) →ₐ[K] L) : specOver K L ⟶ W := by
    let f := CommRingCat.ofHom a.toRingHom
    have hf : k ≫ f = CommRingCat.ofHom (algebraMap K L) := CommRingCat.hom_ext a.comp_algebraMap
    refine Over.homMk (Spec.map f ≫ e.inv) ?_
    change (Spec.map f ≫ e.inv) ≫ W.hom = Spec.map _
    rw [Category.assoc, ← hk, ← Spec.map_comp, hf]
  refine ⟨forward, backward, ?_, ?_⟩
  · intro a
    apply Over.OverMorphism.ext
    change Spec.map (Spec.preimage (a.left ≫ e.hom)) ≫ e.inv = a.left
    rw [Spec.map_preimage, Category.assoc, e.hom_inv_id, Category.comp_id]
  · intro a
    apply AlgHom.coe_ringHom_injective
    let m := Spec.map (CommRingCat.ofHom a.toRingHom)
    change (Spec.preimage ((m ≫ e.inv) ≫ e.hom)).hom = a.toRingHom
    rw [show (m ≫ e.inv) ≫ e.hom = m from by simp [Category.assoc]]
    exact congrArg CommRingCat.Hom.hom (Spec.preimage_map (CommRingCat.ofHom a.toRingHom))

open MonObj

variable (G : Over (Spec (.of K))) [GrpObj G] (n : ℕ)

private abbrev unitPoint : specOver K K ⟶ G := 1

private abbrev kernel : Over (Spec (.of K)) :=
  Over.mk (pullback.snd (power G n).left (unitPoint G).left ≫ (specOver K K).hom)

private def torsionEquivKernel (L : Type u) [CommRing L] [Algebra K L] :
    {a : specOver K L ⟶ G // a ^ n = 1} ≃ (specOver K L ⟶ kernel G n) := by
  let f := (power G n).left
  let e := (unitPoint G).left
  let j := specMap K (Algebra.ofId K L)
  have hj : j.left = (specOver K L).hom := rfl
  have hbase : (specOver K K).hom = 𝟙 _ := Spec.map_id _
  let p := pullback.fst f e
  let q := pullback.snd f e
  have hp : p ≫ G.hom = (kernel G n).hom := by
    change p ≫ G.hom = q ≫ (specOver K K).hom
    calc
      _ = p ≫ f ≫ G.hom := by rw [Over.w (power G n)]
      _ = q ≫ e ≫ G.hom := (pullback.condition_assoc _)
      _ = _ := by rw [Over.w (unitPoint G)]
  have hq (a : specOver K L ⟶ kernel G n) : a.left ≫ q = j.left := by
    have h := Over.w a
    change a.left ≫ q ≫ (specOver K K).hom = _ at h
    rw [hbase, Category.comp_id] at h
    exact h.trans hj.symm
  let up (a : {a : specOver K L ⟶ G // a ^ n = 1}) : specOver K L ⟶ kernel G n := by
    have h : a.val.left ≫ f = j.left ≫ e := by
      have ha : a.val ≫ power G n = j ≫ unitPoint G :=
        ((comp_power G a.val n).trans a.property).trans (comp_one j).symm
      exact congrArg Over.Hom.left ha
    refine Over.homMk (pullback.lift a.val.left j.left h) ?_
    change pullback.lift a.val.left j.left h ≫ q ≫ (specOver K K).hom = _
    rw [pullback.lift_snd_assoc]
    exact Over.w j
  let down (a : specOver K L ⟶ kernel G n) : {a : specOver K L ⟶ G // a ^ n = 1} := by
    let b : specOver K L ⟶ G := Over.homMk (a.left ≫ p) (by rw [Category.assoc, hp, Over.w])
    refine ⟨b, ?_⟩
    rw [← comp_power G b n, ← comp_one j]
    apply Over.OverMorphism.ext
    change (a.left ≫ p) ≫ f = j.left ≫ e
    rw [Category.assoc, pullback.condition, ← Category.assoc, hq]
  refine ⟨up, down, ?_, ?_⟩
  · intro a
    apply Subtype.ext
    apply Over.OverMorphism.ext
    exact pullback.lift_fst _ _ _
  · intro a
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans (hq a).symm

/-- The kernel of multiplication on a proper commutative group scheme is
modeled by one finite algebra over the base field. The model applies to
points over every field extension. -/
theorem exists_finite_torsion_algebra [IsCommMonObj G] [IsProper G.hom] (hn : (n : K) ≠ 0) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra K A) (_ : Module.Finite K A),
      ∀ (L : Type u) [Field L] [Algebra K L],
        Nonempty ({t : specOver K L ⟶ G // t ^ n = 1} ≃ (A →ₐ[K] L)) := by
  let f := (power G n).left
  let e := (unitPoint G).left
  let : IsFinite f := finite_power G n hn
  let : IsIso (specOver K K).hom := by
    have h : (specOver K K).hom = 𝟙 _ := Spec.map_id _
    rw [h]
    infer_instance
  let : IsFinite (kernel G n).hom := inferInstanceAs (IsFinite (pullback.snd f e ≫ (specOver K K).hom))
  let : IsAffine (kernel G n).left := isAffine_of_isAffineHom (kernel G n).hom
  let A := Γ((kernel G n).left, ⊤)
  let k := structureHom (kernel G n)
  let : Algebra K A := k.hom.toAlgebra
  let : IsFinite (Spec.map k) := by
    rw [show Spec.map k = (kernel G n).left.isoSpec.inv ≫ (kernel G n).hom from Spec.map_preimage _]
    infer_instance
  let : Module.Finite K A := (IsFinite.SpecMap_iff k).mp inferInstance
  refine ⟨A, inferInstance, inferInstance, inferInstance, fun L _ _ => ?_⟩
  exact ⟨(torsionEquivKernel G n L).trans (pointsEquiv (W := kernel G n) L)⟩

end PhilipponGroupSchemeTorsionPoints
end

end


end


