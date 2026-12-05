-- Prove2me | Definitions.hex_3b.hex_cb.Def_WeilConjectures_TraceFormula_LevelExactSequence
-- name    : WeilConjectures_TraceFormula_LevelExactSequence
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T23:09:51.697506+00:00
-- url     : https://prove2.me/theorems/3bcb9806-04d5-558b-9a5a-3fc4d4eb6b9d
-- title:
--   The exact sequence $0\to\mathbb Z/\ell^{\nu+1}\to\mathbb Z/\ell^{\nu+2}\to\mathbb Z/\ell\to0$ in étale cohomology, and vanishing at all levels from level zero
-- statement:
--   Let $\ell$ be a prime and $X$ a scheme. Write $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$, $H^i_\nu=H^i(X_{\mathrm{et}},\Lambda_\nu)$ for the cohomology of the constant sheaf, $\mathrm{red}$ for the reductions and $H^i(X,\mathbb Z_\ell)$ for the compatible families $(x_\nu)$, as in `Coefficients`.
--
--   - **Coefficients.** Multiplication by $\ell$ is an injective additive map $\iota_\nu:\mathbb Z/\ell^{\nu+1}\to\mathbb Z/\ell^{\nu+2}$, and
--   $$0\to\mathbb Z/\ell^{\nu+1}\xrightarrow{\ \iota_\nu\ }\mathbb Z/\ell^{\nu+2}\xrightarrow{\ \mathrm{red}\ }\mathbb Z/\ell\to0$$
--   is a short exact sequence of abelian groups; the constant sheaf functor on the small étale site is exact, so it gives a short exact sequence of constant sheaves on $X_{\mathrm{et}}$.
--   - **Cohomology.** In each degree $i$ the image of $\iota_\nu:H^i_\nu\to H^i_{\nu+1}$ is the kernel of $\mathrm{red}:H^i_{\nu+1}\to H^i_0$. Moreover $\mathrm{red}\circ\iota_\nu=\ell\cdot\mathrm{id}$ on $H^i_\nu$, and $\iota_\nu\circ\mathrm{red}=\mathrm{red}\circ\iota_{\nu+1}$ on $H^i_{\nu+1}$.
--   - **Vanishing.** If $H^i(X_{\mathrm{et}},\mathbb Z/\ell)=0$ then $H^i(X_{\mathrm{et}},\mathbb Z/\ell^{\nu+1})=0$ for every $\nu$ (induction on $\nu$ along the exact sequence).
--   - **$\ell$-adic separation.** A compatible family lying in $\mathfrak m^{\nu+1}H^i(X,\mathbb Z_\ell)$, $\mathfrak m=\ell\mathbb Z_\ell$, has zero component at level $\nu$; hence $H^i(X,\mathbb Z_\ell)$ is Hausdorff for the $\mathfrak m$-adic topology (registered as an instance). The projection to level $0$ is $\mathbb Z_\ell$-linear.
--   - `ModEllHyp p ℓ` is the **predicate** asserting that for every finite field $k$ of characteristic $p$, every $n$ and every smooth, geometrically irreducible, projective $X/k$ of relative dimension $n$, with $\ell\neq p$, the groups $H^i(X_{\bar k},\mathbb Z/\ell)$ are finite for all $i$ and vanish for $i>2n$. It is a definition, not proved here; it is the mod-$\ell$ case of the finiteness and vanishing theorems.
--
--   **Formalization Note.** $X$ lives in universe $u$ and coefficients in `Ab.{u + 1}` (through `ULift`); in `ModEllHyp` schemes live in universe $0$ and $k$ in `Type`. The two instances that the constant sheaf functor preserves finite limits and finite colimits are named `preservesFiniteLimits_constantSheaf'` and `preservesFiniteColimits_constantSheaf'`. The geometric base change is `geom` of `BaseChange`.
-- source:
--   Standard: the long exact cohomology sequence of a short exact sequence of sheaves. For the statements named by ModEllHyp: P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, « Arcata », IV, Théorème d'annulation 6.1 and Théorème de finitude 6.2, p. 49 (IV-12); Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 92.2 (tag 095U), pp. 187–188, for the vanishing. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_4f.hex_d3.Def_FiniteFields_Dwork_Foundations
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_85.hex_23.Def_FiniteFields_Schemes_GeneralFrobenius
import Definitions.hex_8a.hex_50.Def_FiniteFields_Schemes_GeneralFrobeniusNaturality
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_03.hex_b2.Def_WeilConjectures_Etale_LongExact
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_14.hex_04.Def_WeilConjectures_TraceFormula_LevelSystem
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_d7.hex_38.Def_WeilConjectures_TraceFormula_PerfectModel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The exact sequence $0\to\mathbb Z/\ell^{\nu+1}\to\mathbb Z/\ell^{\nu+2}\to\mathbb Z/\ell\to0$ in étale cohomology, and vanishing at all levels from level zero -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Assembly

open WeilConjectures.Etale WeilConjectures.TraceFormula

universe u v

set_option backward.isDefEq.respectTransparency.types false

section Levels

variable (ℓ : ℕ) [Fact ℓ.Prime]

omit [Fact ℓ.Prime] in
lemma natCast_pow_succ_eq_zero (ν : ℕ) : ((ℓ : ZMod (ℓ ^ (ν + 1 + 1))) * (ℓ : ZMod _) ^ (ν + 1)) = 0 := by
  rw [← pow_succ', ← Nat.cast_pow, ZMod.natCast_self]

/-- Multiplication by `ℓ`, as an additive map `ZMod (ℓ ^ (ν + 1)) → ZMod (ℓ ^ (ν + 1 + 1))`. -/
def mulEll (ν : ℕ) : ZMod (ℓ ^ (ν + 1)) →+ ZMod (ℓ ^ (ν + 1 + 1)) :=
  ZMod.lift _ ⟨(AddMonoidHom.mulLeft (ℓ : ZMod (ℓ ^ (ν + 1 + 1)))).comp (Int.castAddHom _), by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, Int.coe_castAddHom, Nat.cast_pow,
      Int.cast_pow, Int.cast_natCast, AddMonoidHom.coe_mulLeft]
    exact natCast_pow_succ_eq_zero ℓ ν⟩

omit [Fact ℓ.Prime] in
lemma mulEll_intCast (ν : ℕ) (k : ℤ) :
    mulEll ℓ ν (k : ZMod (ℓ ^ (ν + 1))) = (ℓ : ZMod (ℓ ^ (ν + 1 + 1))) * (k : ZMod _) := by
  simp [mulEll, ZMod.lift_coe]

lemma mulEll_injective (ν : ℕ) : Function.Injective (mulEll ℓ ν) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  rw [mulEll_intCast, ← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hℓ : (ℓ : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  push_cast at hx ⊢
  rw [pow_succ'] at hx
  exact (mul_dvd_mul_iff_left hℓ).mp hx

/-- Reduction `ZMod (ℓ ^ (ν + 1 + 1)) → ZMod ℓ`, written `ZMod (ℓ ^ (0 + 1))`. -/
abbrev red0 (ν : ℕ) : ZMod (ℓ ^ (ν + 1 + 1)) →+* ZMod (ℓ ^ (0 + 1)) :=
  ZMod.castHom (pow_dvd_pow ℓ (by omega)) _

lemma red0_mulEll (ν : ℕ) (x : ZMod (ℓ ^ (ν + 1))) : red0 ℓ ν (mulEll ℓ ν x) = 0 := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  rw [mulEll_intCast, map_mul, map_natCast, map_intCast, zero_add, pow_one, ZMod.natCast_self,
    zero_mul]

omit [Fact ℓ.Prime] in
lemma exists_mulEll_of_red0 (ν : ℕ) (y : ZMod (ℓ ^ (ν + 1 + 1))) (hy : red0 ℓ ν y = 0) :
    ∃ x, mulEll ℓ ν x = y := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective y
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, zero_add, pow_one] at hy
  obtain ⟨m, rfl⟩ := hy
  exact ⟨(m : ZMod _), by rw [mulEll_intCast]; push_cast; ring⟩

/-- Multiplication by `ℓ`, `Lam ℓ ν ⟶ Lam ℓ (ν + 1)`, in `Ab`. -/
abbrev iotaLam (ν : ℕ) : Lam.{u} ℓ ν ⟶ Lam.{u} ℓ (ν + 1) :=
  AddCommGrpCat.uliftFunctor.{u + 1, 0}.map (AddCommGrpCat.ofHom (mulEll ℓ ν))

/-- Reduction `Lam ℓ (ν + 1) ⟶ Lam ℓ 0`, in `Ab`. -/
abbrev red0Lam (ν : ℕ) : Lam.{u} ℓ (ν + 1) ⟶ Lam.{u} ℓ 0 :=
  AddCommGrpCat.uliftFunctor.{u + 1, 0}.map (finiteEllAdicReduction ℓ (Nat.zero_le (ν + 1)))

/-- The short complex `ℤ/ℓ^{ν+1} → ℤ/ℓ^{ν+2} → ℤ/ℓ` given by multiplication by `ℓ` and reduction. -/
def levelSC (ν : ℕ) : ShortComplex Ab.{u + 1} where
  f := iotaLam.{u} ℓ ν
  g := red0Lam.{u} ℓ ν
  zero := by
    ext ⟨a⟩
    apply ULift.ext
    exact red0_mulEll ℓ ν a

lemma levelSES (ν : ℕ) : (levelSC.{u} ℓ ν).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.ab_exact_iff]
    rintro ⟨y⟩ hy
    obtain ⟨x, hx⟩ := exists_mulEll_of_red0 ℓ ν y (congrArg ULift.down hy)
    exact ⟨⟨x⟩, ULift.ext _ _ hx⟩
  · rw [AddCommGrpCat.mono_iff_injective]
    rintro ⟨a⟩ ⟨b⟩ h
    exact ULift.ext _ _ (mulEll_injective ℓ ν (congrArg ULift.down h))
  · rw [AddCommGrpCat.epi_iff_surjective]
    rintro ⟨b⟩
    obtain ⟨a, ha⟩ := finiteEllAdicReduction_surjective ℓ (Nat.zero_le (ν + 1)) b
    exact ⟨⟨a⟩, ULift.ext _ _ ha⟩

/-- The constant sheaf functor on the small étale site of `X` preserves finite limits. Registered as an instance. -/
instance preservesFiniteLimits_constantSheaf' (X : Scheme.{u}) :
    PreservesFiniteLimits (constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}) := by
  unfold constantSheaf
  infer_instance

/-- The constant sheaf functor on the small étale site of `X` preserves finite colimits. Registered as an instance. -/
instance preservesFiniteColimits_constantSheaf' (X : Scheme.{u}) :
    PreservesFiniteColimits (constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}) := by
  unfold constantSheaf
  infer_instance

lemma sheafSES (X : Scheme.{u}) (ν : ℕ) :
    ((levelSC.{u} ℓ ν).map (constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1})).ShortExact :=
  (levelSES ℓ ν).map_of_exact _

variable (X : Scheme.{u})

/-- The map `Hⁱ(X_ét, ℤ/ℓ^{ν+1}) → Hⁱ(X_ét, ℤ/ℓ^{ν+2})` induced by multiplication by `ℓ`. -/
def iotaH (ν i : ℕ) : Hfin ℓ X ν i →+ Hfin ℓ X (ν + 1) i :=
  Sheaf.H.map ((constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}).map (iotaLam ℓ ν)) i

/-- The map `Hⁱ(X_ét, ℤ/ℓ^{ν+2}) → Hⁱ(X_ét, ℤ/ℓ)` induced by reduction. -/
def red0H (ν i : ℕ) : Hfin ℓ X (ν + 1) i →+ Hfin ℓ X 0 i :=
  Sheaf.H.map ((constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}).map (red0Lam ℓ ν)) i

lemma range_iotaH (ν i : ℕ) : (iotaH ℓ X ν i).range = (red0H ℓ X ν i).ker :=
  map_f_range (sheafSES ℓ X ν) i

lemma iotaLam_redLam (ν : ℕ) : iotaLam.{u} ℓ ν ≫ redLam.{u} ℓ ν = ℓ • 𝟙 (Lam.{u} ℓ ν) := by
  ext ⟨a⟩
  apply ULift.ext
  change (ZMod.castHom (pow_dvd_pow ℓ (Nat.add_le_add_right (Nat.le_succ ν) 1))
    (ZMod (ℓ ^ (ν + 1)))) (mulEll ℓ ν a) = ℓ • a
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
  rw [mulEll_intCast, map_mul, map_natCast, map_intCast, nsmul_eq_mul]

lemma redLam_iotaLam (ν : ℕ) :
    redLam.{u} ℓ ν ≫ iotaLam.{u} ℓ ν = iotaLam.{u} ℓ (ν + 1) ≫ redLam.{u} ℓ (ν + 1) := by
  ext ⟨a⟩
  apply ULift.ext
  change mulEll ℓ ν ((ZMod.castHom (pow_dvd_pow ℓ (Nat.add_le_add_right (Nat.le_succ ν) 1))
    (ZMod (ℓ ^ (ν + 1)))) a) = (ZMod.castHom (pow_dvd_pow ℓ (Nat.add_le_add_right
      (Nat.le_succ (ν + 1)) 1)) (ZMod (ℓ ^ (ν + 1 + 1)))) (mulEll ℓ (ν + 1) a)
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
  rw [map_intCast, mulEll_intCast, mulEll_intCast, map_mul, map_natCast, map_intCast]

lemma redH_iotaH (ν i : ℕ) (y : Hfin ℓ X ν i) : redH ℓ X ν i (iotaH ℓ X ν i y) = ℓ • y := by
  let c := constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}
  refine (Sheaf.H.map_comp_apply (n := i) (c.map (iotaLam ℓ ν)) (c.map (redLam ℓ ν)) y).symm.trans ?_
  rw [← Functor.map_comp, iotaLam_redLam, Functor.map_nsmul, CategoryTheory.Functor.map_id]
  exact H_map_nsmul_id _ ℓ i y

lemma iotaH_redH (ν i : ℕ) (y : Hfin ℓ X (ν + 1) i) :
    iotaH ℓ X ν i (redH ℓ X ν i y) = redH ℓ X (ν + 1) i (iotaH ℓ X (ν + 1) i y) := by
  let c := constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}
  have hc : c.map (redLam ℓ ν) ≫ c.map (iotaLam ℓ ν) =
      c.map (iotaLam ℓ (ν + 1)) ≫ c.map (redLam ℓ (ν + 1)) := by
    rw [← c.map_comp, ← c.map_comp, redLam_iotaLam]
  refine (Sheaf.H.map_comp_apply (n := i) (c.map (redLam ℓ ν)) (c.map (iotaLam ℓ ν)) y).symm.trans
    (Eq.trans ?_ (Sheaf.H.map_comp_apply (n := i) (c.map (iotaLam ℓ (ν + 1)))
      (c.map (redLam ℓ (ν + 1))) y))
  rw [hc]

theorem subsingleton_Hfin (i : ℕ) (h0 : Subsingleton (Hfin ℓ X 0 i)) :
    ∀ ν, Subsingleton (Hfin ℓ X ν i)
  | 0 => h0
  | ν + 1 => by
    have := subsingleton_Hfin i h0 ν
    refine ⟨fun a b ↦ ?_⟩
    have ha : a ∈ (iotaH ℓ X ν i).range := by
      rw [range_iotaH]; exact Subsingleton.elim _ _
    have hb : b ∈ (iotaH ℓ X ν i).range := by
      rw [range_iotaH]; exact Subsingleton.elim _ _
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    rw [Subsingleton.elim a' b']

lemma Hint_smul_apply (i : ℕ) (a : ℤ_[ℓ]) (x : Hint ℓ X i) (ν : ℕ) :
    (a • x).1 ν = a • x.1 ν := rfl

/-- The `ℤ_[ℓ]`-linear projection of `Hint ℓ X i` to level `0`. -/
def proj0 (i : ℕ) : Hint ℓ X i →ₗ[ℤ_[ℓ]] Hfin ℓ X 0 i where
  toFun x := x.1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma apply_eq_zero_of_mem_pow_smul (i ν : ℕ) {y : Hint ℓ X i}
    (hy : y ∈ ((IsLocalRing.maximalIdeal ℤ_[ℓ]) ^ (ν + 1)) • (⊤ : Submodule ℤ_[ℓ] (Hint ℓ X i))) :
    y.1 ν = 0 := by
  refine Submodule.smul_induction_on (p := fun y : Hint ℓ X i ↦ y.1 ν = 0) hy
    (fun a ha m _ ↦ ?_) (fun a b ha hb ↦ ?_)
  · rw [Hint_smul_apply, padic_smul_def]
    have : PadicInt.toZModPow (p := ℓ) (ν + 1) a = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← Ideal.span_singleton_pow,
        ← PadicInt.maximalIdeal_eq_span_p]
      exact ha
    rw [this, zero_smul]
  · change a.1 ν + b.1 ν = 0
    rw [ha, hb, add_zero]

/-- `Hint ℓ X i` is Hausdorff for the adic topology of the maximal ideal of `ℤ_[ℓ]`. Registered as an instance. -/
instance isHausdorff_Hint (i : ℕ) : IsHausdorff (IsLocalRing.maximalIdeal ℤ_[ℓ]) (Hint ℓ X i) := by
  refine ⟨fun x hx ↦ Subtype.ext (funext fun ν ↦ ?_)⟩
  have h := hx (ν + 1)
  rw [SModEq.zero] at h
  exact apply_eq_zero_of_mem_pow_smul ℓ X i ν h

end Levels

section Weil

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {Y : Scheme.{0}} (f : Y ⟶ Spec (.of k)) (ℓ : ℕ) [Fact ℓ.Prime]

/-- The predicate: for every smooth, geometrically irreducible, projective variety of dimension `n` over a finite field of characteristic `p` and `ℓ ≠ p`, the groups `Hⁱ(X_{k̄}, ℤ/ℓ)` are finite and vanish for `i > 2 n`. -/
def ModEllHyp : Prop :=
  ∀ (k : Type) [Field k] [Finite k] [CharP k p] (n : ℕ) (X : Scheme.{0})
    (f : X ⟶ Spec (.of k)), SmoothOfRelativeDimension n f → GeometricallyIrreducible f →
    IsProjectiveOver k f → ℓ ≠ p →
    (∀ i, Finite (Hfin ℓ (geom f) 0 i)) ∧ ∀ i, 2 * n < i → Subsingleton (Hfin ℓ (geom f) 0 i)

end Weil

end WeilConjectures.TraceFormula.Assembly


