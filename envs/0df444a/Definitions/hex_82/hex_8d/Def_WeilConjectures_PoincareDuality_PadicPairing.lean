-- Prove2me | Definitions.hex_82.hex_8d.Def_WeilConjectures_PoincareDuality_PadicPairing
-- name    : WeilConjectures_PoincareDuality_PadicPairing
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T06:04:42.617932+00:00
-- url     : https://prove2.me/theorems/828dda9e-3c34-5619-9e1e-96b2caf034f7
-- title:
--   From level-compatible pairings into $\mathbb Q_\ell/\mathbb Z_\ell$ to a pairing on $H^*(X,\mathbb Q_\ell)$
-- statement:
--   Let $\ell$ be a prime, $X$ a scheme and $N\ge 0$. Write $H^i_\nu=H^i(X_{\mathrm{et}},\mathbb Z/\ell^{\nu+1})$ with the reduction maps $\rho\colon H^i_{\nu+1}\to H^i_\nu$.
--
--   * The projection $\mathbb Q_\ell\to\mathbb Q_\ell/\mathbb Z_\ell$ and, for each $\nu$, the additive map
--   $$\phi_\nu\colon\mathbb Z_\ell\to\mathbb Q_\ell/\mathbb Z_\ell,\qquad b\mapsto b/\ell^{\nu+1}\bmod\mathbb Z_\ell ,$$
--   are defined; $\phi_\nu$ identifies $\mathbb Z/\ell^{\nu+1}$ with the $\ell^{\nu+1}$-torsion of $\mathbb Q_\ell/\mathbb Z_\ell$, and $\ell\,\phi_{\nu+1}=\phi_\nu$. A sequence $z_\nu\in\mathbb Q_\ell/\mathbb Z_\ell$ with $\ell^{\nu+1}z_\nu=0$ and $z_\nu=\ell z_{\nu+1}$ is of the form $z_\nu=\phi_\nu(b)$ for a unique $b\in\mathbb Z_\ell$.
--   * A family of additive pairings $\langle\cdot,\cdot\rangle_{\nu,i}\colon H^i_\nu\times H^{N-i}_\nu\to\mathbb Q_\ell/\mathbb Z_\ell$ is **level-compatible** if for all $\nu$ and all $i\le N$,
--   $$\langle\rho x,\rho y\rangle_{\nu,i}=\ell\,\langle x,y\rangle_{\nu+1,i}.$$
--   * For a level-compatible family and $i\le N$, the **integral pairing** of compatible families $x=(x_\nu)\in H^i(X,\mathbb Z_\ell)$ and $y=(y_\nu)\in H^{N-i}(X,\mathbb Z_\ell)$ is the unique $B(x,y)\in\mathbb Z_\ell$ with $\phi_\nu(B(x,y))=\langle x_\nu,y_\nu\rangle_{\nu,i}$ for all $\nu$. It is $\mathbb Z_\ell$-bilinear.
--   * The **rational pairing** $H^i(X,\mathbb Q_\ell)\times H^{N-i}(X,\mathbb Q_\ell)\to\mathbb Q_\ell$ is the $\mathbb Q_\ell$-bilinear extension of $B$.
--
--   These constructions turn Poincaré duality with torsion coefficients into a pairing with $\mathbb Q_\ell$-coefficients.
-- source:
--   E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Ergebnisse der Mathematik (3) 13, Springer, 1988, Chapter II, §1, p. 149: the trace maps to $\mathbb Z_\ell$ and $\mathbb Q_\ell$ and the pairing with values in $\mathbb Z_\ell$, obtained by passing to limits, in the paragraph before Proposition 1.17. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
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
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_4f.hex_d3.Def_FiniteFields_Dwork_Foundations
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension
import Definitions.hex_42.hex_9d.Def_FiniteFields_Etale_FiniteConstantMorphism
import Definitions.hex_e2.hex_e2.Def_FiniteFields_Etale_FiniteEtaleRefinement
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_85.hex_23.Def_FiniteFields_Schemes_GeneralFrobenius
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_b7.hex_d8.Def_WeilConjectures_Etale_ClosedComplement
import Definitions.hex_10.hex_11.Def_WeilConjectures_Etale_ClosedLift
import Definitions.hex_b8.hex_0d.Def_WeilConjectures_Etale_ClosedLiftEq
import Definitions.hex_3e.hex_a6.Def_WeilConjectures_Etale_ClosedPushforward
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_1e.hex_cd.Def_WeilConjectures_Etale_CounitFiber
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_fc.hex_44.Def_WeilConjectures_Etale_OpenImmersion
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_17.hex_09.Def_WeilConjectures_Etale_PointUlift
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_26.hex_ed.Def_WeilConjectures_Etale_StalkPullback
import Definitions.hex_70.hex_aa.Def_WeilConjectures_Etale_StandardEtaleLift
import Definitions.hex_d3.hex_1d.Def_WeilConjectures_PoincareDuality_CurveTracePairing
import Definitions.hex_14.hex_04.Def_WeilConjectures_TraceFormula_LevelSystem
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_d7.hex_38.Def_WeilConjectures_TraceFormula_PerfectModel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # From level-compatible pairings into $\mathbb Q_\ell/\mathbb Z_\ell$ to a pairing on $H^*(X,\mathbb Q_\ell)$ -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.TraceFormula

variable (ℓ : ℕ) [Fact ℓ.Prime]

namespace Padic

lemma ellQ_ne_zero : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero

/-- The projection `ℚ_[ℓ] →+ QlZl ℓ`. -/
def mkQ : ℚ_[ℓ] →+ QlZl ℓ := QuotientAddGroup.mk' (PadicInt.subring ℓ).toAddSubgroup

lemma mkQ_eq_zero_iff (w : ℚ_[ℓ]) : mkQ ℓ w = 0 ↔ ∃ b : ℤ_[ℓ], (b : ℚ_[ℓ]) = w := by
  change (QuotientAddGroup.mk' (PadicInt.subring ℓ).toAddSubgroup w) = 0 ↔ _
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  constructor
  · intro h
    exact ⟨⟨w, h⟩, rfl⟩
  · rintro ⟨b, rfl⟩
    exact b.2

/-- The additive map `ℤ_[ℓ] →+ QlZl ℓ` sending `b` to the class of `b / ℓ ^ (ν + 1)`. -/
def phi (ν : ℕ) : ℤ_[ℓ] →+ QlZl ℓ :=
  (mkQ ℓ).comp ((AddMonoidHom.mulRight ((ℓ : ℚ_[ℓ]) ^ (ν + 1))⁻¹).comp
    (PadicInt.Coe.ringHom (p := ℓ)).toAddMonoidHom)

lemma phi_apply (ν : ℕ) (b : ℤ_[ℓ]) :
    phi ℓ ν b = mkQ ℓ ((b : ℚ_[ℓ]) * ((ℓ : ℚ_[ℓ]) ^ (ν + 1))⁻¹) := rfl

lemma phi_eq_zero_iff (ν : ℕ) (b : ℤ_[ℓ]) :
    phi ℓ ν b = 0 ↔ PadicInt.toZModPow (ν + 1) b = 0 := by
  rw [phi_apply, mkQ_eq_zero_iff, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton']
  have h := pow_ne_zero (ν + 1) (ellQ_ne_zero ℓ)
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, Subtype.ext ?_⟩
    change ((a : ℚ_[ℓ]) * ((ℓ : ℤ_[ℓ]) : ℚ_[ℓ]) ^ (ν + 1)) = (b : ℚ_[ℓ])
    rw [PadicInt.coe_natCast, ha, inv_mul_cancel_right₀ h]
  · rintro ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    change (a : ℚ_[ℓ]) = ((a : ℚ_[ℓ]) * ((ℓ : ℤ_[ℓ]) : ℚ_[ℓ]) ^ (ν + 1)) * _
    rw [PadicInt.coe_natCast, mul_inv_cancel_right₀ h]

lemma phi_eq_iff (ν : ℕ) (b b' : ℤ_[ℓ]) :
    phi ℓ ν b = phi ℓ ν b' ↔ PadicInt.toZModPow (ν + 1) b = PadicInt.toZModPow (ν + 1) b' := by
  rw [← sub_eq_zero, ← map_sub, phi_eq_zero_iff, map_sub, sub_eq_zero]

lemma ell_smul_phi (ν : ℕ) (b : ℤ_[ℓ]) : ℓ • phi ℓ (ν + 1) b = phi ℓ ν b := by
  rw [phi_apply, phi_apply, ← map_nsmul, nsmul_eq_mul]
  congr 1
  have := ellQ_ne_zero ℓ
  rw [pow_succ]
  field_simp

lemma exists_phi (ν : ℕ) (z : QlZl ℓ) (hz : ℓ ^ (ν + 1) • z = 0) : ∃ b, phi ℓ ν b = z := by
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective (PadicInt.subring ℓ).toAddSubgroup z
  change ℓ ^ (ν + 1) • mkQ ℓ w = 0 at hz
  rw [← map_nsmul, mkQ_eq_zero_iff] at hz
  obtain ⟨b, hb⟩ := hz
  refine ⟨b, ?_⟩
  change mkQ ℓ _ = mkQ ℓ w
  rw [show ((AddMonoidHom.mulRight ((ℓ : ℚ_[ℓ]) ^ (ν + 1))⁻¹).comp
    (PadicInt.Coe.ringHom (p := ℓ)).toAddMonoidHom) b = (b : ℚ_[ℓ]) * ((ℓ : ℚ_[ℓ]) ^ (ν + 1))⁻¹
    from rfl, hb, nsmul_eq_mul, Nat.cast_pow]
  congr 1
  have := pow_ne_zero (ν + 1) (ellQ_ne_zero ℓ)
  field_simp

lemma phi_mul (ν : ℕ) (a b : ℤ_[ℓ]) :
    phi ℓ ν (a * b) = (PadicInt.toZModPow (ν + 1) a).val • phi ℓ ν b := by
  rw [← map_nsmul, phi_eq_iff, nsmul_eq_mul, map_mul, map_mul, map_natCast, ZMod.natCast_zmod_val]

/-- A sequence in `QlZl ℓ` with `ℓ ^ (ν + 1) • z ν = 0` and `z ν = ℓ • z (ν + 1)` is of the form `phi ℓ ν b` for some `b : ℤ_[ℓ]`. -/
lemma exists_lim (z : ℕ → QlZl ℓ) (ht : ∀ ν, ℓ ^ (ν + 1) • z ν = 0)
    (hc : ∀ ν, z ν = ℓ • z (ν + 1)) : ∃ b : ℤ_[ℓ], ∀ ν, phi ℓ ν b = z ν := by
  choose b hb using fun ν ↦ exists_phi ℓ ν (z ν) (ht ν)
  have hcomp : ∀ ν, redZ ν (PadicInt.toZModPow (ν + 1 + 1) (b (ν + 1))) =
      PadicInt.toZModPow (ν + 1) (b ν) := fun ν ↦ by
    rw [redZ_toZModPow, ← phi_eq_iff, hb ν, ← ell_smul_phi, hb (ν + 1), hc ν]
  refine ⟨padicLimit (fun ν ↦ PadicInt.toZModPow (ν + 1) (b ν)) hcomp, fun ν ↦ ?_⟩
  rw [← hb ν, phi_eq_iff, toZModPow_padicLimit]

lemma eq_of_phi (b b' : ℤ_[ℓ]) (h : ∀ ν, phi ℓ ν b = phi ℓ ν b') : b = b' :=
  WeilConjectures.TraceFormula.padic_ext fun ν ↦ (phi_eq_iff ℓ ν b b').mp (h ν)

variable {ℓ}

variable {X : Scheme.{0}} {g : X ⟶ X} {N : ℕ}

variable (pairQ : ∀ ν i, Hfin ℓ X ν i →+ Hfin ℓ X ν (N - i) →+ QlZl ℓ)

/-- Level compatibility of a family of pairings: `pairQ ν i (redH x) (redH y) = ℓ • pairQ (ν + 1) i x y` for `i ≤ N`. -/
def HLev : Prop := ∀ ν i, i ≤ N → ∀ x y,
  pairQ ν i (redH ℓ X ν i x) (redH ℓ X ν (N - i) y) = ℓ • pairQ (ν + 1) i x y

lemma pairQ_tors (ν i : ℕ) (a : Hfin ℓ X ν i) (b : Hfin ℓ X ν (N - i)) :
    ℓ ^ (ν + 1) • pairQ ν i a b = 0 := by
  rw [← AddMonoidHom.nsmul_apply, ← map_nsmul, torsion, map_zero, AddMonoidHom.zero_apply]

lemma smul_hfin (ν i : ℕ) (a : ℤ_[ℓ]) (y : Hfin ℓ X ν i) :
    a • y = (PadicInt.toZModPow (ν + 1) a).val • y := by
  rw [padic_smul_def]
  conv_lhs => rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow (ν + 1) a)]
  rw [Nat.cast_smul_eq_nsmul]

variable {pairQ} (hlev : HLev pairQ)

include hlev in
lemma exists_B {i : ℕ} (hi : i ≤ N) (x : Hint ℓ X i) (y : Hint ℓ X (N - i)) :
    ∃ b : ℤ_[ℓ], ∀ ν, phi ℓ ν b = pairQ ν i (x.1 ν) (y.1 ν) :=
  exists_lim ℓ _ (fun ν ↦ pairQ_tors pairQ ν i _ _) fun ν ↦ by
    rw [← x.2 ν, ← y.2 ν, hlev ν i hi]

/-- The pairing `Hint ℓ X i → Hint ℓ X (N - i) → ℤ_[ℓ]` defined by a level-compatible family of pairings. -/
def B {i : ℕ} (hi : i ≤ N) (x : Hint ℓ X i) (y : Hint ℓ X (N - i)) : ℤ_[ℓ] :=
  (exists_B hlev hi x y).choose

lemma phi_B {i : ℕ} (hi : i ≤ N) (x : Hint ℓ X i) (y : Hint ℓ X (N - i)) (ν : ℕ) :
    phi ℓ ν (B hlev hi x y) = pairQ ν i (x.1 ν) (y.1 ν) :=
  (exists_B hlev hi x y).choose_spec ν

lemma B_eq {i : ℕ} (hi : i ≤ N) (x : Hint ℓ X i) (y : Hint ℓ X (N - i)) {b : ℤ_[ℓ]}
    (h : ∀ ν, phi ℓ ν b = pairQ ν i (x.1 ν) (y.1 ν)) : B hlev hi x y = b :=
  eq_of_phi ℓ _ _ fun ν ↦ (phi_B hlev hi x y ν).trans (h ν).symm

lemma B_add_left {i : ℕ} (hi : i ≤ N) (x x' : Hint ℓ X i) (y : Hint ℓ X (N - i)) :
    B hlev hi (x + x') y = B hlev hi x y + B hlev hi x' y :=
  B_eq hlev hi _ _ fun ν ↦ by
    rw [map_add, phi_B, phi_B]
    simp only [Submodule.coe_add, Pi.add_apply, map_add, AddMonoidHom.add_apply]

lemma B_add_right {i : ℕ} (hi : i ≤ N) (x : Hint ℓ X i) (y y' : Hint ℓ X (N - i)) :
    B hlev hi x (y + y') = B hlev hi x y + B hlev hi x y' :=
  B_eq hlev hi _ _ fun ν ↦ by
    rw [map_add, phi_B, phi_B]
    simp only [Submodule.coe_add, Pi.add_apply, map_add]

lemma B_smul_left {i : ℕ} (hi : i ≤ N) (a : ℤ_[ℓ]) (x : Hint ℓ X i) (y : Hint ℓ X (N - i)) :
    B hlev hi (a • x) y = a * B hlev hi x y :=
  B_eq hlev hi _ _ fun ν ↦ by
    rw [phi_mul, phi_B]
    simp only [Submodule.coe_smul, Pi.smul_apply]
    rw [smul_hfin, map_nsmul, AddMonoidHom.nsmul_apply]

lemma B_smul_right {i : ℕ} (hi : i ≤ N) (a : ℤ_[ℓ]) (x : Hint ℓ X i) (y : Hint ℓ X (N - i)) :
    B hlev hi x (a • y) = a * B hlev hi x y :=
  B_eq hlev hi _ _ fun ν ↦ by
    rw [phi_mul, phi_B]
    simp only [Submodule.coe_smul, Pi.smul_apply]
    rw [smul_hfin, map_nsmul]

/-- The pairing `B` as a `ℤ_[ℓ]`-bilinear map. -/
def Blin {i : ℕ} (hi : i ≤ N) : Hint ℓ X i →ₗ[ℤ_[ℓ]] Hint ℓ X (N - i) →ₗ[ℤ_[ℓ]] ℤ_[ℓ] :=
  LinearMap.mk₂ ℤ_[ℓ] (B hlev hi) (B_add_left hlev hi) (B_smul_left hlev hi)
    (B_add_right hlev hi) (B_smul_right hlev hi)

/-- The `ℚ_[ℓ]`-bilinear pairing `Hrat ℓ X i → Hrat ℓ X (N - i) → ℚ_[ℓ]` obtained from `B` by extension of scalars. -/
def pairRat {i : ℕ} (hi : i ≤ N) : Hrat ℓ X i →ₗ[ℚ_[ℓ]] Hrat ℓ X (N - i) →ₗ[ℚ_[ℓ]] ℚ_[ℓ] :=
  (((LinearMap.liftBaseChangeEquiv ℚ_[ℓ]).toLinearMap.restrictScalars ℤ_[ℓ]) ∘ₗ
    (Blin hlev hi).compr₂ (Algebra.linearMap ℤ_[ℓ] ℚ_[ℓ])).liftBaseChange ℚ_[ℓ]

variable (hperf : ∀ ν i, i ≤ N → Function.Bijective (fun y ↦ (pairQ ν i).flip y))

end Padic

end WeilConjectures.PoincareDuality


