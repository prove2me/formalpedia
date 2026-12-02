-- Prove2me | Definitions.hex_49.hex_a6.Def_HodgeComputerFormal_CechDeRham_Local
-- name    : HodgeComputerFormal_CechDeRham_Local
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T15:57:17.029193+00:00
-- url     : https://prove2.me/theorems/49a6bc53-4a71-503e-b4c5-4ae3731e9d72
-- title:
--   Concrete Čech–de Rham Local Theory & Affine Exactness
-- statement:
--   Over an arbitrary commutative base ring `K`, this module establishes:
--   1. **Étale base change & localization of exterior powers of Kähler differentials:**
--   - `deRhamAlgBaseChange : B ⊗[A] DeRhamAlg K A ≃ₐ[B] DeRhamAlg K B` for formally étale `A → B`.
--   - `deRhamModuleBaseChange : B ⊗[A] deRhamModule K A p ≃ₗ[B] deRhamModule K B p`.
--   - `isLocalizedModule_deRhamModule`: for `IsLocalization M B`, `Ω^p_{B/K}` is the localization
--   of `Ω^p_{A/K}` at `M`.
--   2. **Diamond-free `K`-algebra of scheme sections `Sec sX U`** on any `K`-scheme
--   `sX : X ⟶ Spec (CommRingCat.of K)`, with functorial restriction `secRes` and pullback
--   `secPullback`, plus localization on `X.basicOpen f` for affine opens.
--   3. **Presheaf Čech complex & affine acyclicity** (`CechAugExact`):
--   - `cechAugExact_of_split`: exactness when `W ≤ V i₀` (explicit contracting homotopy).
--   - `cechAugExact_of_basicOpen`: exactness for principal basic-open covers `{X.basicOpen (s i)}`
--   of an affine open `W` (uniform-exponent partition-of-unity argument).
--   - `cechAugExact_of_affine`: exactness for ANY finite affine open cover of an affine open `W`
--   on a separated `K`-scheme (refinement by finite basic-open cover + double-Čech bicomplex
--   via...
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Local.lean

import Definitions.hex_dd.hex_f7.Def_HodgeComputerFormal_CechDeRham_Core
import Definitions.hex_08.hex_6a.Def_HodgeComputerFormal_CechDeRham_Bicomplex
import Mathlib.RingTheory.Etale.Kaehler
import Definitions.hex_58.hex_46.Def_HodgeComputerFormal_ExteriorAlgebraCompat
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.Algebra.Module.LocalizedModule.Away
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Concrete Čech–de Rham Local Theory & Affine Exactness

Over an arbitrary commutative base ring `K`, this module establishes:
1. **Étale base change & localization of exterior powers of Kähler differentials:**
   - `deRhamAlgBaseChange : B ⊗[A] DeRhamAlg K A ≃ₐ[B] DeRhamAlg K B` for formally étale `A → B`.
   - `deRhamModuleBaseChange : B ⊗[A] deRhamModule K A p ≃ₗ[B] deRhamModule K B p`.
   - `isLocalizedModule_deRhamModule`: for `IsLocalization M B`, `Ω^p_{B/K}` is the localization
     of `Ω^p_{A/K}` at `M`.
2. **Diamond-free `K`-algebra of scheme sections `Sec sX U`** on any `K`-scheme
   `sX : X ⟶ Spec (CommRingCat.of K)`, with functorial restriction `secRes` and pullback
   `secPullback`, plus localization on `X.basicOpen f` for affine opens.
3. **Presheaf Čech complex & affine acyclicity** (`CechAugExact`):
   - `cechAugExact_of_split`: exactness when `W ≤ V i₀` (explicit contracting homotopy).
   - `cechAugExact_of_basicOpen`: exactness for principal basic-open covers `{X.basicOpen (s i)}`
     of an affine open `W` (uniform-exponent partition-of-unity argument).
   - `cechAugExact_of_affine`: exactness for ANY finite affine open cover of an affine open `W`
     on a separated `K`-scheme (refinement by finite basic-open cover + double-Čech bicomplex
     via `KBicomplex.augToTot_isQuasiIso` and `KBicomplex.augRowToTot_isQuasiIso`).
-/

noncomputable section

open scoped TensorProduct DirectSum
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u v

/-! ## Part 1: Étale Base Change & Localization of `deRhamModule K A p` -/

section BaseChange

variable (K : Type u) [CommRing K]
variable (A B : Type u) [CommRing A] [CommRing B]
variable [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]

lemma deRhamMap_smul {K' : Type u} [CommRing K'] {A' B' : Type v} [CommRing A'] [CommRing B']
    [Algebra K' A'] [Algebra K' B'] (f : A' →ₐ[K'] B') (p : ℕ) (a : A')
    (ω : deRhamModule K' A' p) :
    deRhamMap f p (a • ω) = f a • deRhamMap f p ω := by
  ext
  change deRhamAlgMap f (a • ω.1) = f a • deRhamAlgMap f ω.1
  rw [Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap, ← Algebra.smul_def]

/-- `A`-linear pushforward `Ω^p_{A/K} →ₗ[A] Ω^p_{B/K}` along `IsScalarTower K A B`. -/
def deRhamMapA (p : ℕ) : deRhamModule K A p →ₗ[A] deRhamModule K B p where
  toFun := deRhamMap (IsScalarTower.toAlgHom K A B) p
  map_add' := map_add _
  map_smul' a ω := by
    change deRhamMap (IsScalarTower.toAlgHom K A B) p (a • ω) =
      algebraMap A B a • deRhamMap (IsScalarTower.toAlgHom K A B) p ω
    exact deRhamMap_smul (IsScalarTower.toAlgHom K A B) p a ω

@[simp]
lemma deRhamMapA_apply (p : ℕ) (ω : deRhamModule K A p) :
    deRhamMapA K A B p ω = deRhamMap (IsScalarTower.toAlgHom K A B) p ω := rfl

/-- An equivalence of `B`-modules induces an `AlgEquiv` of their exterior algebras. -/
def exteriorAlgebraEquiv {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (e : M ≃ₗ[R] N) :
    ExteriorAlgebra R M ≃ₐ[R] ExteriorAlgebra R N where
  __ := ExteriorAlgebra.lift R ⟨(ExteriorAlgebra.ι R).comp e.toLinearMap, fun _ =>
    ExteriorAlgebra.ι_sq_zero _⟩
  invFun := ExteriorAlgebra.lift R ⟨(ExteriorAlgebra.ι R).comp e.symm.toLinearMap, fun _ =>
    ExteriorAlgebra.ι_sq_zero _⟩
  left_inv x := by
    change ExteriorAlgebra.lift R _ (ExteriorAlgebra.lift R _ x) = x
    induction x using ExteriorAlgebra.induction with
    | algebraMap a => simp
    | ι m => simp
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | mul u v hu hv => rw [map_mul, map_mul, hu, hv]
  right_inv y := by
    change ExteriorAlgebra.lift R _ (ExteriorAlgebra.lift R _ y) = y
    induction y using ExteriorAlgebra.induction with
    | algebraMap a => simp
    | ι n => simp
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | mul u v hu hv => rw [map_mul, map_mul, hu, hv]

lemma exteriorAlgebraEquiv_ι {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (e : M ≃ₗ[R] N) (m : M) :
    exteriorAlgebraEquiv e (ExteriorAlgebra.ι R m) = ExteriorAlgebra.ι R (e m) :=
  ExteriorAlgebra.lift_ι_apply R ((ExteriorAlgebra.ι R).comp e.toLinearMap)
    (fun _ => ExteriorAlgebra.ι_sq_zero _) m

/-- Canonical `B`-algebra isomorphism `B ⊗[A] ⋀• Ω[A⁄K] ≃ₐ[B] ⋀• Ω[B⁄K]` for formally étale
`A → B`. -/
def deRhamAlgBaseChange [Algebra.FormallyEtale A B] :
    B ⊗[A] DeRhamAlg K A ≃ₐ[B] DeRhamAlg K B :=
  (ExteriorAlgebra.baseChangeEquiv A (KaehlerDifferential K A) B).trans
    (exteriorAlgebraEquiv (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A B))

lemma deRhamAlgBaseChange_tmul [Algebra.FormallyEtale A B] (b : B) (x : DeRhamAlg K A) :
    deRhamAlgBaseChange K A B (b ⊗ₜ[A] x) =
      b • deRhamAlgMap (IsScalarTower.toAlgHom K A B) x := by
  have h1 : ∀ y : DeRhamAlg K A,
      deRhamAlgBaseChange K A B (1 ⊗ₜ[A] y) =
        deRhamAlgMap (IsScalarTower.toAlgHom K A B) y := by
    intro y
    induction y using ExteriorAlgebra.induction with
    | algebraMap a =>
      have htmul : (1 : B) ⊗ₜ[A] algebraMap A (DeRhamAlg K A) a =
          algebraMap B (B ⊗[A] DeRhamAlg K A) (algebraMap A B a) := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.algebraMap_apply,
            TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
            Algebra.algebraMap_self, RingHom.id_apply]
      rw [htmul, AlgEquiv.commutes, deRhamAlgMap_algebraMap]
      rfl
    | ι ω =>
      rw [deRhamAlgBaseChange, AlgEquiv.trans_apply, ExteriorAlgebra.baseChangeEquiv_apply,
          exteriorAlgebraEquiv_ι, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
          KaehlerDifferential.mapBaseChange_tmul, one_smul, deRhamAlgMap_ι]
      congr 1
      have hmem : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨a, rfl⟩
        rw [KaehlerDifferential.map_D, kaehlerMap_D]; rfl
      · simp
      · intro u v _ _ hu hv; simp [map_add, hu, hv]
      · intro a u _ hu
        rw [map_smul, kaehlerMap_smul, hu, ← algebraMap_smul B a]
        rfl
    | add u v hu hv =>
      rw [TensorProduct.tmul_add, map_add, map_add, hu, hv]
    | mul u v hu hv =>
      have hmul : (1 : B) ⊗ₜ[A] (u * v) = ((1 : B) ⊗ₜ[A] u) * ((1 : B) ⊗ₜ[A] v) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [hmul, map_mul, map_mul, hu, hv]
  have hsmul : b ⊗ₜ[A] x = b • ((1 : B) ⊗ₜ[A] x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hsmul, map_smul, h1 x]

/-- Degree-`p` `A`-linear projection `⋀• Ω[A⁄K] →ₗ[A] ⋀^p Ω[A⁄K]` from the `ℕ`-grading. -/
def deRhamModuleProj (p : ℕ) : DeRhamAlg K A →ₗ[A] deRhamModule K A p :=
  (DirectSum.component A ℕ (fun i => ⋀[A]^i (KaehlerDifferential K A)) p).comp
    (ExteriorAlgebra.GradedAlgebra.liftι A (KaehlerDifferential K A)).toLinearMap

@[simp]
lemma deRhamModuleProj_coe (p : ℕ) (x : deRhamModule K A p) :
    deRhamModuleProj K A p x.1 = x := by
  change DirectSum.component A ℕ (fun i => ⋀[A]^i (KaehlerDifferential K A)) p
    (ExteriorAlgebra.GradedAlgebra.liftι A (KaehlerDifferential K A) x.1) = x
  rw [ExteriorAlgebra.GradedAlgebra.liftι_eq A (KaehlerDifferential K A) p x]
  exact DirectSum.component.lof_self A p x

/-- Forward base-change map `B ⊗[A] Ω^p_{A/K} →ₗ[B] Ω^p_{B/K}`. -/
def deRhamModuleBaseChangeFwd (p : ℕ) :
    B ⊗[A] deRhamModule K A p →ₗ[B] deRhamModule K B p :=
  (deRhamMapA K A B p).liftBaseChange B

lemma deRhamModuleBaseChangeFwd_tmul (p : ℕ) (b : B) (x : deRhamModule K A p) :
    deRhamModuleBaseChangeFwd K A B p (b ⊗ₜ[A] x) =
      b • deRhamMap (IsScalarTower.toAlgHom K A B) p x := rfl

lemma deRhamModuleBaseChangeFwd_surjective [Algebra.FormallyEtale A B] (p : ℕ) :
    Function.Surjective (deRhamModuleBaseChangeFwd K A B p) := by
  rw [← LinearMap.range_eq_top]
  have h1 : ∀ y : DeRhamAlg K B, y ∈ ⋀[B]^p (KaehlerDifferential K B) →
      ∃ t : B ⊗[A] deRhamModule K A p, (deRhamModuleBaseChangeFwd K A B p t).1 = y := by
    intro y hy
    rw [← ExteriorAlgebra.ιMulti_span_fixedDegree B p] at hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨v, rfl⟩
      -- Express each `v i ∈ Ω[B⁄K]` via `B ⊗[A] Ω[A⁄K] ≃ Ω[B⁄K]` and expand by multilinearity.
      have hgen : ∀ (k : ℕ) (w : Fin k → KaehlerDifferential K B),
          ∃ t : B ⊗[A] deRhamModule K A k,
            (deRhamModuleBaseChangeFwd K A B k t).1 = ExteriorAlgebra.ιMulti B k w := by
        intro k
        induction k with
        | zero =>
          intro w
          refine ⟨1 ⊗ₜ[A] ⟨1, ?_⟩, ?_⟩
          · have : (1 : DeRhamAlg K A) = ExteriorAlgebra.ιMulti A 0 Fin.elim0 := by
              simp [ExteriorAlgebra.ιMulti_apply]
            rw [this]
            exact ExteriorAlgebra.ιMulti_range A 0 (Set.mem_range_self _)
          · simp [deRhamModuleBaseChangeFwd_tmul, ExteriorAlgebra.ιMulti_apply]
        | succ k ih =>
          intro w
          obtain ⟨t₀, ht₀⟩ := ih (Fin.tail w)
          have hw0 : w 0 ∈ Submodule.span B
              (Set.range (KaehlerDifferential.map K K A B)) := by
            have hsurj := (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A B).surjective
            obtain ⟨z, hz⟩ := hsurj (w 0)
            rw [← hz]
            clear hz
            induction z using TensorProduct.inductionOn with
            | tmul b ω =>
              rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
                  KaehlerDifferential.mapBaseChange_tmul]
              exact Submodule.smul_mem _ b (Submodule.subset_span ⟨ω, rfl⟩)
            | add u v hu hv =>
              rw [map_add]
              exact Submodule.add_mem _ hu hv
          have hstep : ∀ ω ∈ Submodule.span B (Set.range (KaehlerDifferential.map K K A B)),
              ∃ t : B ⊗[A] deRhamModule K A (k + 1),
                (deRhamModuleBaseChangeFwd K A B (k + 1) t).1 =
                  ExteriorAlgebra.ι B ω * ExteriorAlgebra.ιMulti B k (Fin.tail w) := by
            intro ω hω
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hω
            · rintro _ ⟨η, rfl⟩
              have hwedge : ∀ u : B ⊗[A] deRhamModule K A k,
                  ∃ t : B ⊗[A] deRhamModule K A (k + 1),
                    (deRhamModuleBaseChangeFwd K A B (k + 1) t).1 =
                      ExteriorAlgebra.ι B (KaehlerDifferential.map K K A B η) *
                        (deRhamModuleBaseChangeFwd K A B k u).1 := by
                intro u
                induction u using TensorProduct.inductionOn with
                | tmul b x =>
                  have hη : ExteriorAlgebra.ι A η ∈ ⋀[A]^1 (KaehlerDifferential K A) := by simp
                  have hmul : ExteriorAlgebra.ι A η * x.1 ∈
                      ⋀[A]^(k + 1) (KaehlerDifferential K A) := by
                    have hm := SetLike.GradedMul.mul_mem hη x.2
                    rwa [show 1 + k = k + 1 by omega] at hm
                  refine ⟨b ⊗ₜ[A] ⟨ExteriorAlgebra.ι A η * x.1, hmul⟩, ?_⟩
                  change b • deRhamAlgMap (IsScalarTower.toAlgHom K A B)
                      (ExteriorAlgebra.ι A η * x.1) =
                    ExteriorAlgebra.ι B (KaehlerDifferential.map K K A B η) *
                      (b • deRhamAlgMap (IsScalarTower.toAlgHom K A B) x.1)
                  rw [map_mul, deRhamAlgMap_ι, mul_smul_comm]
                  congr 3
                  have hmem : η ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
                    rw [KaehlerDifferential.span_range_derivation]; trivial
                  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
                  · rintro _ ⟨a, rfl⟩
                    rw [kaehlerMap_D, KaehlerDifferential.map_D]; rfl
                  · simp
                  · intro r s _ _ hr hs; simp [map_add, hr, hs]
                  · intro a r _ hr
                    rw [kaehlerMap_smul, map_smul, hr, ← algebraMap_smul B a]; rfl
                | add u₁ u₂ hu₁ hu₂ =>
                  obtain ⟨t₁, ht₁⟩ := hu₁
                  obtain ⟨t₂, ht₂⟩ := hu₂
                  refine ⟨t₁ + t₂, ?_⟩
                  simp only [map_add, Submodule.coe_add, ht₁, ht₂, mul_add]
              obtain ⟨t, ht⟩ := hwedge t₀
              exact ⟨t, ht.trans (by rw [ht₀])⟩
            · exact ⟨0, by simp⟩
            · intro ω₁ ω₂ _ _ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
              refine ⟨t₁ + t₂, ?_⟩
              simp only [map_add, Submodule.coe_add, ht₁, ht₂, add_mul]
            · intro b ω₁ _ ⟨t₁, ht₁⟩
              refine ⟨b • t₁, ?_⟩
              simp only [map_smul, SetLike.val_smul, ht₁, smul_mul_assoc]
          obtain ⟨t, ht⟩ := hstep (w 0) hw0
          refine ⟨t, ht.trans ?_⟩
          simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.prod_cons, Fin.tail]
      exact hgen p v
    · exact ⟨0, by simp⟩
    · intro u v _ _ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
      exact ⟨t₁ + t₂, by simp [map_add, ht₁, ht₂]⟩
    · intro b u _ ⟨t₁, ht₁⟩
      exact ⟨b • t₁, by simp [map_smul, ht₁]⟩
  rw [Submodule.eq_top_iff']
  intro y
  obtain ⟨t, ht⟩ := h1 y.1 y.2
  exact ⟨t, Subtype.ext ht⟩

/-- Canonical `B`-linear isomorphism `B ⊗[A] Ω^p_{A/K} ≃ₗ[B] Ω^p_{B/K}` for formally étale
`A → B`. -/
def deRhamModuleBaseChange [Algebra.FormallyEtale A B] (p : ℕ) :
    B ⊗[A] deRhamModule K A p ≃ₗ[B] deRhamModule K B p := by
  let fwd := deRhamModuleBaseChangeFwd K A B p
  let bwd : deRhamModule K B p →ₗ[B] B ⊗[A] deRhamModule K A p :=
    ((deRhamModuleProj K A p).baseChange B).comp
      ((deRhamAlgBaseChange K A B).symm.toLinearMap.comp
        (⋀[B]^p (KaehlerDifferential K B)).subtype)
  have hleft : ∀ t : B ⊗[A] deRhamModule K A p, bwd (fwd t) = t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul b x =>
      change ((deRhamModuleProj K A p).baseChange B)
          ((deRhamAlgBaseChange K A B).symm
            (b • deRhamAlgMap (IsScalarTower.toAlgHom K A B) x.1)) = b ⊗ₜ[A] x
      rw [← deRhamAlgBaseChange_tmul K A B b x.1, AlgEquiv.symm_apply_apply,
          LinearMap.baseChange_tmul, deRhamModuleProj_coe]
    | add u v hu hv =>
      rw [map_add, map_add, hu, hv]
  refine LinearEquiv.ofBijective fwd ⟨?_, deRhamModuleBaseChangeFwd_surjective K A B p⟩
  exact Function.LeftInverse.injective hleft

lemma deRhamModuleBaseChange_tmul [Algebra.FormallyEtale A B] (p : ℕ) (b : B)
    (x : deRhamModule K A p) :
    deRhamModuleBaseChange K A B p (b ⊗ₜ[A] x) =
      b • deRhamMap (IsScalarTower.toAlgHom K A B) p x := rfl

/-- If `B` is a localization of `A` at `M`, then `Ω^p_{B/K}` is the localization of `Ω^p_{A/K}`
at `M`. -/
theorem isLocalizedModule_deRhamModule (M : Submonoid A) [IsLocalization M B] (p : ℕ) :
    IsLocalizedModule M (deRhamMapA K A B p) := by
  have _ : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization (Rₘ := B) M
  refine (isLocalizedModule_iff_isBaseChange M B (deRhamMapA K A B p)).mpr ?_
  change Function.Bijective _
  convert (deRhamModuleBaseChange K A B p).bijective using 1
  change _ = ((deRhamModuleBaseChange K A B p).toLinearMap.restrictScalars A :
      B ⊗[A] deRhamModule K A p → _)
  congr!

private lemma isLocalizedModule_deRhamModule_away_surj
    (f : A) [IsLocalization.Away f B] (g : A →ₐ[K] B)
    (hg : ∀ a, algebraMap A B a = g a) (p : ℕ) (y : deRhamModule K B p) :
    ∃ (n : ℕ) (x : deRhamModule K A p), (g f) ^ n • y = deRhamMap g p x := by
  have _ : IsLocalizedModule.Away f (deRhamMapA K A B p) :=
    isLocalizedModule_deRhamModule K A B (Submonoid.powers f) p
  obtain ⟨n, x, hx⟩ := IsLocalizedModule.Away.surj (deRhamMapA K A B p) f y
  have halg : IsScalarTower.toAlgHom K A B = g := AlgHom.ext hg
  refine ⟨n, x, ?_⟩
  rw [← hg f, ← map_pow, algebraMap_smul B (f ^ n) y, hx, deRhamMapA_apply, halg]

end BaseChange

/-! ## Part 2: Diamond-Free `K`-Algebra of Scheme Sections & Localization on `basicOpen` -/

section SchemeSections

variable {K : Type u} [CommRing K]

/-- Sections `Γ(X, U)` wrapped with the canonical `K`-algebra structure induced by
`sX : X ⟶ Spec (CommRingCat.of K)`, avoiding `Algebra` typeclass diamonds on `Γ(X, U)`. -/
def Sec {X : Scheme.{u}} (_sX : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens) : Type u :=
  Γ(X, U)

instance Sec.commRing {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens) :
    CommRing (Sec sX U) :=
  inferInstanceAs (CommRing Γ(X, U))

lemma le_preimage_top {X Y : Scheme.{u}} (f : X ⟶ Y) (U : X.Opens) : U ≤ f ⁻¹ᵁ ⊤ :=
  fun _ _ => trivial

/-- Canonical structure ring hom `K →+* Sec sX U`. -/
def secStrHom {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens) :
    K →+* Sec sX U :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ sX.appLE ⊤ U (le_preimage_top sX U)).hom

instance Sec.algebra {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens) :
    Algebra K (Sec sX U) :=
  (secStrHom sX U).toAlgebra

/-- Ring equivalence identifying `Sec sX U` with `Γ(X, U)`. -/
def secToΓ {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens) :
    Sec sX U ≃+* Γ(X, U) :=
  RingEquiv.refl _

/-- Functorial `K`-algebra restriction `Sec sX V →ₐ[K] Sec sX U` for `U ≤ V`. -/
def secRes {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opens} (h : U ≤ V) : Sec sX V →ₐ[K] Sec sX U where
  toRingHom := (X.presheaf.map (homOfLE h).op).hom
  commutes' k := by
    change ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
      sX.appLE ⊤ V (le_preimage_top sX V) ≫ X.presheaf.map (homOfLE h).op).hom k =
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ sX.appLE ⊤ U (le_preimage_top sX U)).hom k
    rw [Scheme.Hom.appLE_map]

lemma secRes_id {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens) :
    secRes sX (le_refl U) = AlgHom.id K (Sec sX U) := by
  ext a
  change (X.presheaf.map (𝟙 (op U))).hom a = a
  rw [X.presheaf.map_id]
  rfl

lemma secRes_comp {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U V W : X.Opens} (hUV : U ≤ V) (hVW : V ≤ W) :
    (secRes sX hUV).comp (secRes sX hVW) = secRes sX (hUV.trans hVW) := by
  ext a
  change (X.presheaf.map (homOfLE hVW).op ≫ X.presheaf.map (homOfLE hUV).op).hom a = _
  rw [← X.presheaf.map_comp]
  rfl

/-- Functorial `K`-algebra pullback `Sec sY U →ₐ[K] Sec sX V` along a `K`-morphism
`f : X ⟶ Y` (`f ≫ sY = sX`) for `V ≤ f ⁻¹ᵁ U`. -/
def secPullback {X Y : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U : Y.Opens} {V : X.Opens} (hVU : V ≤ f ⁻¹ᵁ U) :
    Sec sY U →ₐ[K] Sec sX V where
  toRingHom := (f.appLE U V hVU).hom
  commutes' k := by
    change ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
      sY.appLE ⊤ U (le_preimage_top sY U) ≫ f.appLE U V hVU).hom k =
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ sX.appLE ⊤ V (le_preimage_top sX V)).hom k
    have hcomp : sY.appLE ⊤ U (le_preimage_top sY U) ≫ f.appLE U V hVU =
        sX.appLE ⊤ V (le_preimage_top sX V) := by
      rw [Scheme.Hom.appLE, Category.assoc, Scheme.Hom.map_appLE, Scheme.Hom.appLE,
          ← Category.assoc, ← Scheme.Hom.comp_app]
      subst hf
      rfl
    rw [hcomp]

/-- Algebraic `p`-forms on an open subset `U` of `(X, sX)`. -/
abbrev deRhamSec {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : X.Opens) (p : ℕ) : Type u :=
  deRhamModule K (Sec sX U) p

/-- Restriction map on algebraic `p`-forms `Ω^p(V) →ₗ[K] Ω^p(U)` for `U ≤ V`. -/
abbrev deRhamSecRes {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opens} (h : U ≤ V) (p : ℕ) :
    deRhamSec sX V p →ₗ[K] deRhamSec sX U p :=
  deRhamMap (secRes sX h) p

lemma deRhamSecRes_id {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : X.Opens) (p : ℕ) :
    deRhamSecRes sX (le_refl U) p = LinearMap.id := by
  rw [deRhamSecRes, secRes_id, deRhamMap_id]

lemma deRhamSecRes_comp {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U V W : X.Opens} (hUV : U ≤ V) (hVW : V ≤ W) (p : ℕ) :
    (deRhamSecRes sX hUV p).comp (deRhamSecRes sX hVW p) =
      deRhamSecRes sX (hUV.trans hVW) p := by
  rw [deRhamSecRes, deRhamSecRes, ← deRhamMap_comp, secRes_comp]

lemma deRhamSecRes_comp_apply {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U V W : X.Opens} (hUV : U ≤ V) (hVW : V ≤ W) (p : ℕ) (ω : deRhamSec sX W p) :
    deRhamSecRes sX hUV p (deRhamSecRes sX hVW p ω) =
      deRhamSecRes sX (hUV.trans hVW) p ω :=
  LinearMap.congr_fun (deRhamSecRes_comp sX hUV hVW p) ω

lemma deRhamSecRes_smul {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opens} (h : U ≤ V) (p : ℕ) (a : Sec sX V) (ω : deRhamSec sX V p) :
    deRhamSecRes sX h p (a • ω) = secRes sX h a • deRhamSecRes sX h p ω :=
  deRhamMap_smul (secRes sX h) p a ω

/-- Transport `IsLocalization` between two `Algebra` instances with the same `algebraMap`,
avoiding expensive definitional-equality unfolding of scheme presheaf maps. -/
private lemma isLocalization_of_algebraMap_eq {R S : Type*} [CommRing R] [CommRing S]
    (M : Submonoid R) (a₁ a₂ : Algebra R S)
    (h : ∀ r, @algebraMap R S _ _ a₁ r = @algebraMap R S _ _ a₂ r)
    (hL : @IsLocalization R _ M S _ a₁) : @IsLocalization R _ M S _ a₂ := by
  let _ := a₂
  refine ⟨fun y => by simpa [← h y.1] using @IsLocalization.map_units R _ M S _ a₁ hL y,
          fun z => by
            obtain ⟨⟨x, s⟩, hxs⟩ := @IsLocalization.surj R _ M S _ a₁ hL z
            exact ⟨⟨x, s⟩, by simpa [← h s.1, ← h x] using hxs⟩,
          fun {x y} hxy => by
            have hxy' : @algebraMap R S _ _ a₁ x = @algebraMap R S _ _ a₁ y := by
              simpa [h] using hxy
            exact @IsLocalization.exists_of_eq R _ M S _ a₁ hL x y hxy'⟩

/-- Surjectivity of denominator-cleared restriction from an affine open `U` to `X.basicOpen f`. -/
lemma deRhamSec_basicOpen_surj {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U : X.Opens} (hU : IsAffineOpen U) (f : Sec sX U) (p : ℕ)
    (y : deRhamSec sX (X.basicOpen (secToΓ sX U f)) p) :
    ∃ (n : ℕ) (x : deRhamSec sX U p),
      (secRes sX (X.basicOpen_le (secToΓ sX U f)) f) ^ n • y =
        deRhamSecRes sX (X.basicOpen_le (secToΓ sX U f)) p x := by
  let V : X.Opens := X.basicOpen (secToΓ sX U f)
  have hVU : V ≤ U := X.basicOpen_le (secToΓ sX U f)
  let algRes : Algebra (Sec sX U) (Sec sX V) := (secRes sX hVU).toRingHom.toAlgebra
  let _ := algRes
  have _ : IsScalarTower K (Sec sX U) (Sec sX V) :=
    IsScalarTower.of_algebraMap_eq fun k => ((secRes sX hVU).commutes k).symm
  have _ : IsLocalization.Away f (Sec sX V) :=
    isLocalization_of_algebraMap_eq (Submonoid.powers f)
      (X.presheaf.map (homOfLE (X.basicOpen_le (secToΓ sX U f))).op).hom.toAlgebra
      algRes (fun _ => rfl) (hU.isLocalization_basicOpen (secToΓ sX U f))
  exact isLocalizedModule_deRhamModule_away_surj K (Sec sX U) (Sec sX V) f
    (secRes sX hVU) (fun _ => rfl) p y

/-- Elements of `Ω^p(U)` vanishing on `X.basicOpen f` are annihilated by a power of `f`. -/
lemma deRhamSec_basicOpen_exists_of_eq_zero {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U : X.Opens} (hU : IsAffineOpen U) (f : Sec sX U) (p : ℕ)
    (x : deRhamSec sX U p)
    (hx : deRhamSecRes sX (X.basicOpen_le (secToΓ sX U f)) p x = 0) :
    ∃ n : ℕ, f ^ n • x = 0 := by
  let V : X.Opens := X.basicOpen (secToΓ sX U f)
  have hVU : V ≤ U := X.basicOpen_le (secToΓ sX U f)
  let algRes : Algebra (Sec sX U) (Sec sX V) := (secRes sX hVU).toRingHom.toAlgebra
  let _ := algRes
  have _ : IsScalarTower K (Sec sX U) (Sec sX V) :=
    IsScalarTower.of_algebraMap_eq fun k => ((secRes sX hVU).commutes k).symm
  have _ : IsLocalization.Away f (Sec sX V) :=
    isLocalization_of_algebraMap_eq (Submonoid.powers f)
      (X.presheaf.map (homOfLE (X.basicOpen_le (secToΓ sX U f))).op).hom.toAlgebra
      algRes (fun _ => rfl) (hU.isLocalization_basicOpen (secToΓ sX U f))
  have _ : IsLocalizedModule.Away f (deRhamMapA K (Sec sX U) (Sec sX V) p) :=
    isLocalizedModule_deRhamModule K (Sec sX U) (Sec sX V) (Submonoid.powers f) p
  have halg : IsScalarTower.toAlgHom K (Sec sX U) (Sec sX V) = secRes sX hVU := by
    ext a; rfl
  have hx' : deRhamMapA K (Sec sX U) (Sec sX V) p x = deRhamMapA K (Sec sX U) (Sec sX V) p 0 := by
    rw [map_zero, deRhamMapA_apply, halg]
    exact hx
  obtain ⟨n, hn⟩ := IsLocalizedModule.Away.exists_of_eq f hx'
  exact ⟨n, by simpa using hn⟩

/-- Transported version of `deRhamSec_basicOpen_surj` for any `V = X.basicOpen f`. -/
lemma deRhamSec_eq_basicOpen_surj {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opens} (hU : IsAffineOpen U) (f : Sec sX U)
    (hV : V = X.basicOpen (secToΓ sX U f)) (hVU : V ≤ U) (p : ℕ)
    (y : deRhamSec sX V p) :
    ∃ (n : ℕ) (x : deRhamSec sX U p),
      (secRes sX hVU f) ^ n • y = deRhamSecRes sX hVU p x := by
  subst hV
  exact deRhamSec_basicOpen_surj sX hU f p y

/-- Transported version of `deRhamSec_basicOpen_exists_of_eq_zero` for any `V = X.basicOpen f`. -/
lemma deRhamSec_eq_basicOpen_exists_of_eq_zero {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opens} (hU : IsAffineOpen U) (f : Sec sX U)
    (hV : V = X.basicOpen (secToΓ sX U f)) (hVU : V ≤ U) (p : ℕ)
    (x : deRhamSec sX U p) (hx : deRhamSecRes sX hVU p x = 0) :
    ∃ n : ℕ, f ^ n • x = 0 := by
  subst hV
  exact deRhamSec_basicOpen_exists_of_eq_zero sX hU f p x hx

end SchemeSections

/-! ## Part 3: Presheaf Čech Complex & Affine Exactness -/

section CechExact

variable {K : Type u} [CommRing K] {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))

/-- Finite intersection `V_{α 0} ∩ ... ∩ V_{α q}` for a tuple `α : Fin (q + 1) → Fin m`. -/
def opensInter {m : ℕ} (V : Fin m → X.Opens) {q : ℕ} (α : Fin (q + 1) → Fin m) : X.Opens :=
  ⨅ k : Fin (q + 1), V (α k)

lemma opensInter_le {m : ℕ} (V : Fin m → X.Opens) {q : ℕ} (α : Fin (q + 1) → Fin m)
    (k : Fin (q + 1)) : opensInter V α ≤ V (α k) :=
  iInf_le (fun j => V (α j)) k

lemma opensInter_le_face {m : ℕ} (V : Fin m → X.Opens) {q : ℕ}
    (α : Fin (q + 2) → Fin m) (k : Fin (q + 2)) :
    opensInter V α ≤ opensInter V (α ∘ k.succAbove) :=
  le_iInf fun j => iInf_le (fun i => V (α i)) (k.succAbove j)

lemma opensInter_cons_le {m : ℕ} (V : Fin m → X.Opens) {q : ℕ} (i : Fin m)
    (α : Fin (q + 1) → Fin m) : opensInter V (Fin.cons i α) ≤ opensInter V α :=
  le_iInf fun k => opensInter_le V (Fin.cons i α) k.succ

lemma opensInter_cons_le_head {m : ℕ} (V : Fin m → X.Opens) {q : ℕ} (i : Fin m)
    (α : Fin (q + 1) → Fin m) :
    opensInter V (Fin.cons i α) ≤ opensInter V (fun _ : Fin 1 => i) :=
  le_iInf fun _ => opensInter_le V (Fin.cons i α) 0

lemma opensInter_le_of_le {m : ℕ} {V : Fin m → X.Opens} {W : X.Opens}
    (hVW : ∀ i, V i ≤ W) {q : ℕ} (α : Fin (q + 1) → Fin m) :
    opensInter V α ≤ W :=
  (opensInter_le V α 0).trans (hVW (α 0))

lemma mem_opensInter {m : ℕ} (V : Fin m → X.Opens) {q : ℕ} (α : Fin (q + 1) → Fin m) (x : X) :
    x ∈ opensInter V α ↔ ∀ k : Fin (q + 1), x ∈ V (α k) := by
  refine ⟨fun hx k => opensInter_le V α k hx, fun hx => ?_⟩
  let W : X.Opens := ⟨⋂ k : Fin (q + 1), (V (α k) : Set X),
    isOpen_iInter_of_finite fun k => (V (α k)).isOpen⟩
  have hW : W ≤ opensInter V α :=
    le_iInf fun k y hy => Set.mem_iInter.mp hy k
  exact hW (Set.mem_iInter.mpr hx)

/-- Degree-`q` Čech cochains for `p`-forms with respect to a finite open family `V`. -/
def cechObj {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ) : Type u :=
  (α : Fin (q + 1) → Fin m) → deRhamSec sX (opensInter V α) p

lemma deRhamSecRes_cech_congr {m : ℕ} (V : Fin m → X.Opens) {p q : ℕ}
    (c : cechObj sX V p q) {U : X.Opens} {α₁ α₂ : Fin (q + 1) → Fin m}
    (hα : α₁ = α₂) (h₁ : U ≤ opensInter V α₁) (h₂ : U ≤ opensInter V α₂) :
    deRhamSecRes sX h₁ p (c α₁) = deRhamSecRes sX h₂ p (c α₂) := by
  subst hα; rfl

instance cechObj.addCommGroup {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ) :
    AddCommGroup (cechObj sX V p q) :=
  Pi.addCommGroup

instance cechObj.module {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ) :
    Module K (cechObj sX V p q) :=
  Pi.module _ _ K

/-- Čech coboundary `δ^q : C^q(V, Ω^p) →ₗ[K] C^{q+1}(V, Ω^p)`. -/
def cechDiff {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ) :
    cechObj sX V p q →ₗ[K] cechObj sX V p (q + 1) where
  toFun c α :=
    ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
      deRhamSecRes sX (opensInter_le_face V α k) p (c (α ∘ k.succAbove))
  map_add' c₁ c₂ := by
    funext α
    change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face V α k) p (c₁ (α ∘ k.succAbove) + c₂ (α ∘ k.succAbove)) =
      (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face V α k) p (c₁ (α ∘ k.succAbove))) +
      (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face V α k) p (c₂ (α ∘ k.succAbove)))
    simp_rw [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' r c := by
    funext α
    change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face V α k) p (r • c (α ∘ k.succAbove)) =
      r • ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face V α k) p (c (α ∘ k.succAbove))
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_comm]

/-- Helper: `predAbove (j.succAbove i)` recovers `i`. -/
private lemma predAbove_succAbove_swap {n : ℕ} (j : Fin (n + 2)) (i : Fin (n + 1)) :
    (i.predAbove j).predAbove (j.succAbove i) = i := by
  ext
  simp only [Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc, apply_dite Fin.val,
    Fin.val_pred, Fin.coe_castPred, dite_eq_ite, apply_ite Fin.val, Fin.val_succ]
  split_ifs <;> omega

private lemma parity_swap_succAbove_predAbove {n : ℕ} (j : Fin (n + 2)) (i : Fin (n + 1)) :
    (-1 : ℤ) ^ ((j.succAbove i).1 + (i.predAbove j).1) = -(-1 : ℤ) ^ (j.1 + i.1) := by
  by_cases h : i.castSucc < j
  · have h1 : (j.succAbove i).1 = i.1 := by rw [Fin.succAbove_of_castSucc_lt _ _ h]; rfl
    have h2 : (i.predAbove j).1 = j.1 - 1 := by
      rw [Fin.predAbove_of_castSucc_lt _ _ h]; rfl
    have hlt : i.1 < j.1 := h
    rw [h1, h2]
    have hsum : j.1 + i.1 = (i.1 + (j.1 - 1)) + 1 := by omega
    rw [hsum, pow_succ, mul_neg_one, neg_neg]
  · have hle : j ≤ i.castSucc := not_lt.mp h
    have h1 : (j.succAbove i).1 = i.1 + 1 := by rw [Fin.succAbove_of_le_castSucc _ _ hle]; rfl
    have h2 : (i.predAbove j).1 = j.1 := by rw [Fin.predAbove_of_le_castSucc _ _ hle]; rfl
    rw [h1, h2]
    have hsum : i.1 + 1 + j.1 = (j.1 + i.1) + 1 := by omega
    rw [hsum, pow_succ, mul_neg_one]

private lemma sum_fin_succAbove_involution {M : Type*} [AddCommGroup M] {q : ℕ}
    (g : Fin (q + 3) → Fin (q + 2) → M)
    (hswap : ∀ (j : Fin (q + 3)) (i : Fin (q + 2)),
      g (j.succAbove i) (i.predAbove j) = g j i) :
    ∑ j : Fin (q + 3), ∑ i : Fin (q + 2), (-1 : ℤ) ^ (j.1 + i.1) • g j i = 0 := by
  rw [← Fintype.sum_prod_type']
  let f : Fin (q + 3) × Fin (q + 2) → M := fun ji =>
    (-1 : ℤ) ^ (ji.1.1 + ji.2.1) • g ji.1 ji.2
  change ∑ ji : Fin (q + 3) × Fin (q + 2), f ji = 0
  let sA : Finset (Fin (q + 3) × Fin (q + 2)) :=
    Finset.univ.filter fun ji => ji.2.castSucc < ji.1
  let sB : Finset (Fin (q + 3) × Fin (q + 2)) :=
    Finset.univ.filter fun ji => ¬ (ji.2.castSucc < ji.1)
  have hsplit : ∑ ji : Fin (q + 3) × Fin (q + 2), f ji = (∑ ji ∈ sA, f ji) + (∑ ji ∈ sB, f ji) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun ji => ji.2.castSucc < ji.1) f).symm
  rw [hsplit]
  have hbij : ∑ ji ∈ sB, f ji = ∑ ji ∈ sA, f (ji.1.succAbove ji.2, ji.2.predAbove ji.1) := by
    refine (Finset.sum_bij (fun ji _ => (ji.1.succAbove ji.2, ji.2.predAbove ji.1)) ?_ ?_ ?_ ?_).symm
    · intro ji hji
      simp only [sA, sB, Finset.mem_filter, Finset.mem_univ, true_and] at hji ⊢
      have h1 : (ji.1.succAbove ji.2).1 = ji.2.1 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ hji]; rfl
      have h2 : (ji.2.predAbove ji.1).1 = ji.1.1 - 1 := by
        rw [Fin.predAbove_of_castSucc_lt _ _ hji]; rfl
      have hlt : ji.2.1 < ji.1.1 := hji
      change ¬ ((ji.2.predAbove ji.1).1 < (ji.1.succAbove ji.2).1)
      omega
    · intro ji₁ _ ji₂ _ heq
      have h1 : ji₁.1.succAbove ji₁.2 = ji₂.1.succAbove ji₂.2 := congrArg Prod.fst heq
      have h2 : ji₁.2.predAbove ji₁.1 = ji₂.2.predAbove ji₂.1 := congrArg Prod.snd heq
      ext
      · have := congrArg₂ Fin.succAbove h1 h2
        simpa [Fin.succAbove_succAbove_predAbove] using congrArg Fin.val this
      · have := congrArg₂ Fin.predAbove h2 h1
        simpa [predAbove_succAbove_swap] using congrArg Fin.val this
    · intro ji hji
      refine ⟨(ji.1.succAbove ji.2, ji.2.predAbove ji.1), ?_, ?_⟩
      · simp only [sA, sB, Finset.mem_filter, Finset.mem_univ, true_and] at hji ⊢
        have hle : ji.1 ≤ ji.2.castSucc := not_lt.mp hji
        have h1 : (ji.1.succAbove ji.2).1 = ji.2.1 + 1 := by
          rw [Fin.succAbove_of_le_castSucc _ _ hle]; rfl
        have h2 : (ji.2.predAbove ji.1).1 = ji.1.1 := by
          rw [Fin.predAbove_of_le_castSucc _ _ hle]; rfl
        change (ji.2.predAbove ji.1).1 < (ji.1.succAbove ji.2).1
        have hle' : ji.1.1 ≤ ji.2.1 := hle
        omega
      · exact Prod.ext (Fin.succAbove_succAbove_predAbove _ _) (predAbove_succAbove_swap _ _)
    · intro _ _; rfl
  rw [hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun ji _ => ?_
  dsimp only [f]
  rw [hswap ji.1 ji.2, parity_swap_succAbove_predAbove, neg_smul, add_neg_cancel]

/-- `δ^{q+1} ∘ δ^q = 0` for the Čech coboundary (characteristic-free via involution pairing). -/
lemma cechDiff_comp_cechDiff {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ) :
    (cechDiff sX V p (q + 1)).comp (cechDiff sX V p q) = 0 := by
  refine LinearMap.ext fun c => ?_
  funext α
  change ∑ j : Fin (q + 3), (-1 : ℤ) ^ j.1 •
      deRhamSecRes sX (opensInter_le_face V α j) p
        (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.1 •
          deRhamSecRes sX (opensInter_le_face V (α ∘ j.succAbove) i) p
            (c ((α ∘ j.succAbove) ∘ i.succAbove))) = 0
  have hterm : ∀ (j : Fin (q + 3)) (i : Fin (q + 2)),
      (-1 : ℤ) ^ j.1 • deRhamSecRes sX (opensInter_le_face V α j) p
        ((-1 : ℤ) ^ i.1 • deRhamSecRes sX (opensInter_le_face V (α ∘ j.succAbove) i) p
          (c ((α ∘ j.succAbove) ∘ i.succAbove))) =
      (-1 : ℤ) ^ (j.1 + i.1) •
        deRhamSecRes sX
          ((opensInter_le_face V α j).trans (opensInter_le_face V (α ∘ j.succAbove) i)) p
          (c (α ∘ j.succAbove ∘ i.succAbove)) := by
    intro j i
    rw [map_zsmul, smul_smul, ← pow_add, deRhamSecRes_comp_apply]
    rfl
  simp_rw [map_sum, Finset.smul_sum, hterm]
  refine sum_fin_succAbove_involution (fun j i =>
    deRhamSecRes sX
      ((opensInter_le_face V α j).trans (opensInter_le_face V (α ∘ j.succAbove) i)) p
      (c (α ∘ j.succAbove ∘ i.succAbove))) fun j i => ?_
  have hcomp : α ∘ (j.succAbove i).succAbove ∘ (i.predAbove j).succAbove =
      α ∘ j.succAbove ∘ i.succAbove := by
    funext k
    exact congrArg α (Fin.succAbove_succAbove_succAbove_predAbove j i k)
  exact deRhamSecRes_cech_congr sX V c hcomp _ _

/-- Pure coherent Čech cochain complex `C•(V, Ω^p)`. -/
def cechCohomComplex {m : ℕ} (V : Fin m → X.Opens) (p : ℕ) : KComplex.{u, u} K :=
  KComplex.ofNat (cechObj sX V p) (cechDiff sX V p) (cechDiff_comp_cechDiff sX V p)

/-- Augmentation map `ε : Ω^p(W) →ₗ[K] C^0(V, Ω^p)` when `∀ i, V i ≤ W`. -/
def cechAug {m : ℕ} (V : Fin m → X.Opens) (W : X.Opens) (hVW : ∀ i, V i ≤ W) (p : ℕ) :
    deRhamSec sX W p →ₗ[K] cechObj sX V p 0 where
  toFun ω α := deRhamSecRes sX (opensInter_le_of_le hVW α) p ω
  map_add' _ _ := by funext α; exact map_add _ _ _
  map_smul' _ _ := by funext α; exact map_smul _ _ _

lemma cechDiff_comp_cechAug {m : ℕ} (V : Fin m → X.Opens) (W : X.Opens)
    (hVW : ∀ i, V i ≤ W) (p : ℕ) :
    (cechDiff sX V p 0).comp (cechAug sX V W hVW p) = 0 := by
  refine LinearMap.ext fun ω => ?_
  funext α
  change ∑ k : Fin 2, (-1 : ℤ) ^ k.1 •
      deRhamSecRes sX (opensInter_le_face V α k) p
        (deRhamSecRes sX (opensInter_le_of_le hVW (α ∘ k.succAbove)) p ω) = 0
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, one_zsmul,
    deRhamSecRes_comp_apply, add_neg_cancel]

/-- Exactness of the augmented Čech complex `0 → Ω^p(W) → C^0(V, Ω^p) → C^1(V, Ω^p) → …`. -/
structure CechAugExact {m : ℕ} (V : Fin m → X.Opens) (W : X.Opens)
    (hVW : ∀ i, V i ≤ W) (p : ℕ) : Prop where
  inj : Function.Injective (cechAug sX V W hVW p)
  exact0 : ∀ c : cechObj sX V p 0, cechDiff sX V p 0 c = 0 →
    ∃ x : deRhamSec sX W p, cechAug sX V W hVW p x = c
  exactSucc : ∀ (q : ℕ) (c : cechObj sX V p (q + 1)), cechDiff sX V p (q + 1) c = 0 →
    ∃ b : cechObj sX V p q, cechDiff sX V p q b = c

lemma CechAugExact.congr {m : ℕ} {V₁ V₂ : Fin m → X.Opens} {W : X.Opens}
    (hV : V₁ = V₂) {h₁ : ∀ i, V₁ i ≤ W} {h₂ : ∀ i, V₂ i ≤ W} {p : ℕ}
    (h : CechAugExact sX V₁ W h₁ p) : CechAugExact sX V₂ W h₂ p := by
  subst hV; exact h

/-- Helper: finite intersection with a fixed open on the left. -/
lemma opensInter_inf_left_fam {k : ℕ} (U : X.Opens) (D : Fin k → X.Opens)
    {b : ℕ} (β : Fin (b + 1) → Fin k) :
    opensInter (fun j => U ⊓ D j) β = U ⊓ opensInter D β := by
  apply Opens.ext; ext x
  change x ∈ opensInter (fun j => U ⊓ D j) β ↔ x ∈ U ⊓ opensInter D β
  simp only [mem_opensInter, Opens.mem_inf]
  exact ⟨fun h => ⟨(h 0).1, fun j => (h j).2⟩, fun ⟨h1, h2⟩ j => ⟨h1, h2 j⟩⟩

/-- Helper: finite intersection with a fixed open on the right. -/
lemma opensInter_inf_right_fam {m : ℕ} (V : Fin m → X.Opens) (U : X.Opens)
    {a : ℕ} (α : Fin (a + 1) → Fin m) :
    opensInter (fun i => V i ⊓ U) α = opensInter V α ⊓ U := by
  apply Opens.ext; ext x
  change x ∈ opensInter (fun i => V i ⊓ U) α ↔ x ∈ opensInter V α ⊓ U
  simp only [mem_opensInter, Opens.mem_inf]
  exact ⟨fun h => ⟨fun i => (h i).1, (h 0).2⟩, fun ⟨h1, h2⟩ i => ⟨h1 i, h2⟩⟩

/-- Degree-`(a, b)` object of the pure double Čech bicomplex for two finite open families
`V : Fin m → X.Opens` and `D : Fin k → X.Opens` in fixed form degree `p`. -/
abbrev pureDoubleCechObj {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (p a b : ℕ) : Type u :=
  (α : Fin (a + 1) → Fin m) → (β : Fin (b + 1) → Fin k) →
    deRhamSec sX (opensInter V α ⊓ opensInter D β) p

/-- Horizontal differential (`V`-Čech) of `pureDoubleCech`. -/
def pureDoubleCechDH {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens) (p a b : ℕ) :
    pureDoubleCechObj sX V D p a b →ₗ[K] pureDoubleCechObj sX V D p (a + 1) b where
  toFun c α β :=
    ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
      deRhamSecRes sX (inf_le_inf_right (opensInter D β) (opensInter_le_face V α i)) p
        (c (α ∘ i.succAbove) β)
  map_add' c₁ c₂ := by
    funext α β
    change ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 • deRhamSecRes sX _ p
        (c₁ (α ∘ i.succAbove) β + c₂ (α ∘ i.succAbove) β) =
      (∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 • deRhamSecRes sX _ p (c₁ (α ∘ i.succAbove) β)) +
      (∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 • deRhamSecRes sX _ p (c₂ (α ∘ i.succAbove) β))
    simp_rw [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' r c := by
    funext α β
    change ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
        deRhamSecRes sX (inf_le_inf_right (opensInter D β) (opensInter_le_face V α i)) p
          (r • c (α ∘ i.succAbove) β) =
      r • ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
        deRhamSecRes sX (inf_le_inf_right (opensInter D β) (opensInter_le_face V α i)) p
          (c (α ∘ i.succAbove) β)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_comm]

/-- Vertical differential (`D`-Čech) of `pureDoubleCech`. -/
def pureDoubleCechDV {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens) (p a b : ℕ) :
    pureDoubleCechObj sX V D p a b →ₗ[K] pureDoubleCechObj sX V D p a (b + 1) where
  toFun c α β :=
    ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
      deRhamSecRes sX (inf_le_inf_left (opensInter V α) (opensInter_le_face D β j)) p
        (c α (β ∘ j.succAbove))
  map_add' c₁ c₂ := by
    funext α β
    change ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 • deRhamSecRes sX _ p
        (c₁ α (β ∘ j.succAbove) + c₂ α (β ∘ j.succAbove)) =
      (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 • deRhamSecRes sX _ p (c₁ α (β ∘ j.succAbove))) +
      (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 • deRhamSecRes sX _ p (c₂ α (β ∘ j.succAbove)))
    simp_rw [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' r c := by
    funext α β
    change ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
        deRhamSecRes sX (inf_le_inf_left (opensInter V α) (opensInter_le_face D β j)) p
          (r • c α (β ∘ j.succAbove)) =
      r • ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
        deRhamSecRes sX (inf_le_inf_left (opensInter V α) (opensInter_le_face D β j)) p
          (c α (β ∘ j.succAbove))
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_comm]

/-- Pure double Čech bicomplex for two finite open families `V`, `D` in fixed form degree `p`. -/
def pureDoubleCech {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens) (p : ℕ) :
    KBicomplex.{u, u} K where
  obj := pureDoubleCechObj sX V D p
  dH := pureDoubleCechDH sX V D p
  dV := pureDoubleCechDV sX V D p
  dH_dH a b := by
    refine LinearMap.ext fun c => ?_
    funext α β
    let rowFam : Fin m → X.Opens := fun i => V i ⊓ opensInter D β
    let cβ : cechObj sX rowFam p a := fun α' =>
      deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α')) p (c α' β)
    have hdd := congrFun (LinearMap.congr_fun (cechDiff_comp_cechDiff sX rowFam p a) cβ) α
    have htr := congrArg
      (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α).symm) p) hdd
    change _ = deRhamSecRes sX _ p 0 at htr
    rw [map_zero] at htr
    change _ = (0 : deRhamSec sX _ p)
    rw [← htr]
    change ∑ i : Fin (a + 3), (-1 : ℤ) ^ i.1 • deRhamSecRes sX _ p
        (∑ j : Fin (a + 2), (-1 : ℤ) ^ j.1 • deRhamSecRes sX _ p _) =
      deRhamSecRes sX _ p (∑ i : Fin (a + 3), (-1 : ℤ) ^ i.1 • deRhamSecRes sX _ p
        (∑ j : Fin (a + 2), (-1 : ℤ) ^ j.1 • deRhamSecRes sX _ p (deRhamSecRes sX _ p _)))
    simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
    simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
  dV_dV a b := by
    refine LinearMap.ext fun c => ?_
    funext α β
    let colFam : Fin k → X.Opens := fun j => opensInter V α ⊓ D j
    let cα : cechObj sX colFam p b := fun β' =>
      deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β')) p (c α β')
    have hdd := congrFun (LinearMap.congr_fun (cechDiff_comp_cechDiff sX colFam p b) cα) β
    have htr := congrArg
      (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β).symm) p) hdd
    change _ = deRhamSecRes sX _ p 0 at htr
    rw [map_zero] at htr
    change _ = (0 : deRhamSec sX _ p)
    rw [← htr]
    change ∑ i : Fin (b + 3), (-1 : ℤ) ^ i.1 • deRhamSecRes sX _ p
        (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 • deRhamSecRes sX _ p _) =
      deRhamSecRes sX _ p (∑ i : Fin (b + 3), (-1 : ℤ) ^ i.1 • deRhamSecRes sX _ p
        (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 • deRhamSecRes sX _ p (deRhamSecRes sX _ p _)))
    simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
    simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
  comm a b := by
    refine LinearMap.ext fun c => ?_
    funext α β
    change ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 • deRhamSecRes sX _ p
        (∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 • deRhamSecRes sX _ p _) =
      ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 • deRhamSecRes sX _ p
        (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 • deRhamSecRes sX _ p _)
    simp_rw [map_sum, map_zsmul, Finset.smul_sum, deRhamSecRes_comp_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm]

/-- Column augmentation `C^a(V, Ω^p) →ₗ[K] pureDoubleCech^{a, 0}`. -/
def pureDoubleCechAugV {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens) (p a : ℕ) :
    cechObj sX V p a →ₗ[K] (pureDoubleCech sX V D p).obj a 0 where
  toFun c α _ := deRhamSecRes sX inf_le_left p (c α)
  map_add' _ _ := by funext α β; exact map_add _ _ _
  map_smul' r c := by funext α β; exact map_smul (deRhamSecRes sX inf_le_left p) r (c α)

/-- Row augmentation `C^b(D, Ω^p) →ₗ[K] pureDoubleCech^{0, b}`. -/
def pureDoubleCechAugD {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens) (p b : ℕ) :
    cechObj sX D p b →ₗ[K] (pureDoubleCech sX V D p).obj 0 b where
  toFun c _ β := deRhamSecRes sX inf_le_right p (c β)
  map_add' _ _ := by funext α β; exact map_add _ _ _
  map_smul' r c := by funext α β; exact map_smul (deRhamSecRes sX inf_le_right p) r (c β)

private lemma pureDoubleCechAugV_dH {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (p a : ℕ) :
    ((pureDoubleCech sX V D p).dH a 0).comp (pureDoubleCechAugV sX V D p a) =
      (pureDoubleCechAugV sX V D p (a + 1)).comp (cechDiff sX V p a) := by
  refine LinearMap.ext fun c => ?_; funext α β
  change ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
      deRhamSecRes sX (inf_le_inf_right (opensInter D β) (opensInter_le_face V α i)) p
        (deRhamSecRes sX inf_le_left p (c (α ∘ i.succAbove))) =
    deRhamSecRes sX inf_le_left p
      (∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
        deRhamSecRes sX (opensInter_le_face V α i) p (c (α ∘ i.succAbove)))
  simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]

private lemma pureDoubleCechAugV_dV {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (p a : ℕ) :
    ((pureDoubleCech sX V D p).dV a 0).comp (pureDoubleCechAugV sX V D p a) = 0 := by
  refine LinearMap.ext fun c => ?_; funext α β
  change ∑ j : Fin 2, (-1 : ℤ) ^ j.1 •
      deRhamSecRes sX (inf_le_inf_left (opensInter V α) (opensInter_le_face D β j)) p
        (deRhamSecRes sX inf_le_left p (c α)) = 0
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, one_zsmul,
    deRhamSecRes_comp_apply, add_neg_cancel]

private lemma pureDoubleCechAugD_dV {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (p b : ℕ) :
    ((pureDoubleCech sX V D p).dV 0 b).comp (pureDoubleCechAugD sX V D p b) =
      (pureDoubleCechAugD sX V D p (b + 1)).comp (cechDiff sX D p b) := by
  refine LinearMap.ext fun c => ?_; funext α β
  change ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
      deRhamSecRes sX (inf_le_inf_left (opensInter V α) (opensInter_le_face D β j)) p
        (deRhamSecRes sX inf_le_right p (c (β ∘ j.succAbove))) =
    deRhamSecRes sX inf_le_right p
      (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
        deRhamSecRes sX (opensInter_le_face D β j) p (c (β ∘ j.succAbove)))
  simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]

private lemma pureDoubleCechAugD_dH {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (p b : ℕ) :
    ((pureDoubleCech sX V D p).dH 0 b).comp (pureDoubleCechAugD sX V D p b) = 0 := by
  refine LinearMap.ext fun c => ?_; funext α β
  change ∑ i : Fin 2, (-1 : ℤ) ^ i.1 •
      deRhamSecRes sX (inf_le_inf_right (opensInter D β) (opensInter_le_face V α i)) p
        (deRhamSecRes sX inf_le_right p (c β)) = 0
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, one_zsmul,
    deRhamSecRes_comp_apply, add_neg_cancel]

/-- Column augmentation chain map `C•(V, Ω^p) → Tot(pureDoubleCech V D p)`. -/
def pureDoubleCechColMap {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens) (p : ℕ) :
    KChainMap (cechCohomComplex sX V p) (pureDoubleCech sX V D p).tot :=
  (pureDoubleCech sX V D p).augToTot (cechObj sX V p) (cechDiff sX V p)
    (cechDiff_comp_cechDiff sX V p) (pureDoubleCechAugV sX V D p)
    (pureDoubleCechAugV_dH sX V D p) (pureDoubleCechAugV_dV sX V D p)

/-- Row augmentation chain map `C•(D, Ω^p) → Tot(pureDoubleCech V D p)`. -/
def pureDoubleCechRowMap {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens) (p : ℕ) :
    KChainMap (cechCohomComplex sX D p) (pureDoubleCech sX V D p).tot :=
  (pureDoubleCech sX V D p).augRowToTot (cechObj sX D p) (cechDiff sX D p)
    (cechDiff_comp_cechDiff sX D p) (pureDoubleCechAugD sX V D p)
    (pureDoubleCechAugD_dV sX V D p) (pureDoubleCechAugD_dH sX V D p)

end CechExact

/-- Bundled exactness and double-Čech quasi-isomorphism theorems for affine covers. -/
structure LocalTheorems : Prop where
  cechAugExact_of_split : ∀ {K : Type u} [CommRing K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens) (W : X.Opens)
    (hVW : ∀ i, V i ≤ W) (i₀ : Fin m) (_hi₀ : W ≤ V i₀) (p : ℕ),
    CechAugExact sX V W hVW p
  pureDoubleCechColMap_isQuasiIso : ∀ {K : Type u} [CommRing K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (p : ℕ)
    (_hcolExact : ∀ (a : ℕ) (α : Fin (a + 1) → Fin m),
      CechAugExact sX (fun j => opensInter V α ⊓ D j) (opensInter V α) (fun _ => inf_le_left) p),
    (pureDoubleCechColMap sX V D p).IsQuasiIso
  pureDoubleCechRowMap_isQuasiIso : ∀ {K : Type u} [CommRing K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (p : ℕ)
    (_hrowExact : ∀ (b : ℕ) (β : Fin (b + 1) → Fin k),
      CechAugExact sX (fun i => V i ⊓ opensInter D β) (opensInter D β) (fun _ => inf_le_right) p),
    (pureDoubleCechRowMap sX V D p).IsQuasiIso
  cechAugExact_of_affine : ∀ {K : Type u} [CommRing K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) [X.IsSeparated] {W : X.Opens} (_hW : IsAffineOpen W)
    {m : ℕ} (V : Fin m → X.Opens) (_hVaff : ∀ i, IsAffineOpen (V i))
    (hcov : ⨆ i : Fin m, V i = W) (p : ℕ),
    CechAugExact sX V W (fun i => by rw [← hcov]; exact le_iSup V i) p

end HodgeComputer.CechDeRham


