-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.Padic.pairRat_flip_injective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-26T06:13:08.714221+00:00
-- url     : https://prove2.me/submissions/315dd32f-a124-480c-9e61-3cf4b42c3ea8

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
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
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_d3.hex_1d.Def_WeilConjectures_PoincareDuality_CurveTracePairing
import Definitions.hex_82.hex_8d.Def_WeilConjectures_PoincareDuality_PadicPairing
import Definitions.hex_14.hex_04.Def_WeilConjectures_TraceFormula_LevelSystem
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_d7.hex_38.Def_WeilConjectures_TraceFormula_PerfectModel
import Theorems.hex_23.hex_e0.Thm_WeilConjectures_TraceFormula_LevelSystem_exists_eq_pow_smul_of_toLevel_eq_zero
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.Padic.pairRat_flip_injective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry Matrix

namespace WeilConjectures.TraceFormula

open WeilConjectures.Etale

universe u

variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace PerfectModel

variable {X : Scheme.{u}} {g : X ⟶ X} {N : ℕ} (M : PerfectModel ℓ X g N)

lemma toLim_hintEquiv (i ν : ℕ) (x : Hint ℓ X i) :
    M.S.toLevel ν i (M.hintEquiv i x) = M.e ν i (x.1 ν) := by
  rw [← LevelSystem.toLim_apply]
  change (M.S.toLim i (M.hintAddEquiv i x)).1 ν = _
  rw [toLim_hintAddEquiv, hintLimEquiv_apply]

end PerfectModel

section Weil

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (ℓ : ℕ) [Fact ℓ.Prime]

end Weil

end WeilConjectures.TraceFormula
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Assembly

open WeilConjectures.Etale WeilConjectures.TraceFormula

universe u v

set_option backward.isDefEq.respectTransparency.types false

lemma exists_compat_seq' {T : ℕ → Type v} [∀ ν, Finite (T ν)] [∀ ν, Nonempty (T ν)]
    (g : ∀ ν, T (ν + 1) → T ν) : ∃ t : ∀ ν, T ν, ∀ ν, g ν (t (ν + 1)) = t ν := by
  let F : ℕᵒᵖ ⥤ Type v := Functor.ofOpSequence (C := Type v) (X := T) fun ν ↦ TypeCat.ofHom (g ν)
  have hfin : ∀ j : ℕᵒᵖ, Finite (F.obj j) := fun j ↦ (inferInstance : Finite (T j.unop))
  have hne : ∀ j : ℕᵒᵖ, Nonempty (F.obj j) := fun j ↦ (inferInstance : Nonempty (T j.unop))
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system F
  refine ⟨fun ν ↦ s (Opposite.op ν), fun ν ↦ ?_⟩
  have := hs (homOfLE (Nat.le_add_right ν 1)).op
  rw [Functor.ofOpSequence_map_homOfLE_succ] at this
  exact this

section Weil

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {Y : Scheme.{0}} (f : Y ⟶ Spec (.of k)) (ℓ : ℕ) [Fact ℓ.Prime]

end Weil

end WeilConjectures.TraceFormula.Assembly
end

end

section

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.TraceFormula

variable (ℓ : ℕ) [Fact ℓ.Prime]

namespace Padic

lemma ellZ_ne_zero : (ℓ : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero

variable {ℓ}

variable {X : Scheme.{0}} {g : X ⟶ X} {N : ℕ}

lemma hint_ker (M : PerfectModel ℓ X g N) (j ν : ℕ) (x : Hint ℓ X j) (hx : x.1 ν = 0) :
    ∃ w : Hint ℓ X j, x = ((ℓ : ℤ_[ℓ]) ^ (ν + 1)) • w := by
  obtain ⟨w, hw⟩ := WeilConjectures.TraceFormula.LevelSystem.exists_eq_pow_smul_of_toLevel_eq_zero M.S ν j (M.hintEquiv j x)
    (by rw [M.toLim_hintEquiv, hx, map_zero])
  exact ⟨(M.hintEquiv j).symm w, by rw [← map_smul, ← hw, LinearEquiv.symm_apply_apply]⟩

lemma hint_finite (M : PerfectModel ℓ X g N) (j : ℕ) : Module.Finite ℤ_[ℓ] (Hint ℓ X j) := by
  have : Module.Finite ℤ_[ℓ] (M.S.Cz.cyc j) := Module.IsNoetherian.finite _ _
  have : Module.Finite ℤ_[ℓ] (M.S.Cz.H j) :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  exact Module.Finite.equiv (M.hintEquiv j).symm

lemma hfin_finite (M : PerfectModel ℓ X g N) (ν i : ℕ) : Finite (Hfin ℓ X ν i) := by
  have : Finite ((M.S.C ν).cyc i) := Subtype.finite
  have : Finite ((M.S.C ν).H i) := Finite.of_surjective _ ((M.S.C ν).cls_surjective i)
  exact Finite.of_equiv _ (M.e ν i).symm.toEquiv

lemma mem_torsion_of_levels (M : PerfectModel ℓ X g N) (j : ℕ) (y : Hint ℓ X j)
    (hy : ∀ c, ∃ ν, c ≤ ν ∧ (ℓ ^ (ν - c) : ℕ) • y.1 ν = 0) :
    y ∈ Submodule.torsion ℤ_[ℓ] (Hint ℓ X j) := by
  have := hint_finite M j
  set T := Submodule.torsion ℤ_[ℓ] (Hint ℓ X j)
  have hℓm : (ℓ : ℤ_[ℓ]) ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  have hmem : ∀ c : ℕ, T.mkQ y ∈
      (IsLocalRing.maximalIdeal ℤ_[ℓ]) ^ c • (⊤ : Submodule ℤ_[ℓ] (Hint ℓ X j ⧸ T)) := by
    intro c
    obtain ⟨ν, hcν, h0⟩ := hy c
    obtain ⟨w, hw⟩ := hint_ker M j ν (((ℓ : ℤ_[ℓ]) ^ (ν - c)) • y) (by
      rw [Submodule.coe_smul, Pi.smul_apply, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
      exact h0)
    have hT : y - ((ℓ : ℤ_[ℓ]) ^ (c + 1)) • w ∈ T := by
      rw [Submodule.mem_torsion_iff]
      refine ⟨⟨(ℓ : ℤ_[ℓ]) ^ (ν - c),
        mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ (ellZ_ne_zero ℓ))⟩, ?_⟩
      rw [Submonoid.smul_def]
      change ((ℓ : ℤ_[ℓ]) ^ (ν - c)) • (y - ((ℓ : ℤ_[ℓ]) ^ (c + 1)) • w) = 0
      rw [smul_sub, hw, smul_smul, ← pow_add, sub_eq_zero,
        show ν - c + (c + 1) = ν + 1 by omega]
    have hq : T.mkQ y = ((ℓ : ℤ_[ℓ]) ^ c) • ((ℓ : ℤ_[ℓ]) • T.mkQ w) := by
      rw [smul_smul, ← pow_succ, ← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hT
    rw [hq]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hℓm c) Submodule.mem_top
  have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := Hint ℓ X j ⧸ T)
    (IsLocalRing.maximalIdeal ℤ_[ℓ]) (IsLocalRing.maximalIdeal.isMaximal ℤ_[ℓ]).ne_top
  have h1 : T.mkQ y ∈ (⨅ c : ℕ, (IsLocalRing.maximalIdeal ℤ_[ℓ]) ^ c •
      (⊤ : Submodule ℤ_[ℓ] (Hint ℓ X j ⧸ T))) := Submodule.mem_iInf _ |>.mpr hmem
  rw [hK, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
  exact h1

variable (pairQ : ∀ ν i, Hfin ℓ X ν i →+ Hfin ℓ X ν (N - i) →+ QlZl ℓ)

variable {pairQ} (hlev : HLev pairQ)

lemma pairRat_tmul {i : ℕ} (hi : i ≤ N) (a b : ℚ_[ℓ]) (x : Hint ℓ X i) (y : Hint ℓ X (N - i)) :
    pairRat hlev hi (a ⊗ₜ x) (b ⊗ₜ y) =
      a * (b * algebraMap ℤ_[ℓ] ℚ_[ℓ] (B hlev hi x y)) := by
  simp [pairRat, Blin, LinearMap.liftBaseChange_tmul, smul_eq_mul]

lemma smul_ne_of_eq {k k' : ℕ} (h : k = k') {p : QlZl ℓ} (hp : ℓ ^ k • p ≠ 0) :
    ℓ ^ k' • p ≠ 0 := h ▸ hp

variable (hperf : ∀ ν i, i ≤ N → Function.Bijective (fun y ↦ (pairQ ν i).flip y))

include hperf in

lemma B_right_torsion (M : PerfectModel ℓ X g N) {i : ℕ} (hi : i ≤ N) (y : Hint ℓ X (N - i))
    (hy : ∀ x, B hlev hi x y = 0) : y ∈ Submodule.torsion ℤ_[ℓ] (Hint ℓ X (N - i)) := by
  by_contra hT
  have hO : ∃ c, ∀ ν, c ≤ ν → (ℓ ^ (ν - c) : ℕ) • y.1 ν ≠ 0 := by
    by_contra h
    push Not at h
    exact hT (mem_torsion_of_levels M (N - i) y h)
  obtain ⟨c, hc⟩ := hO
  let T : ℕ → Type 1 := fun ν ↦
    {x : Hfin ℓ X ν i // c ≤ ν → (ℓ ^ (ν - c) : ℕ) • pairQ ν i x (y.1 ν) ≠ 0}
  have : ∀ ν, Finite (T ν) := fun ν ↦ by
    have : Finite (Hfin ℓ X ν i) := hfin_finite M ν i
    exact Subtype.finite
  have : ∀ ν, Nonempty (T ν) := fun ν ↦ by
    by_cases hcν : c ≤ ν
    · have h1 := hc ν hcν
      have h2 : (pairQ ν i).flip ((ℓ ^ (ν - c) : ℕ) • y.1 ν) ≠ 0 := by
        intro h
        exact h1 ((hperf ν i hi).1 (show (pairQ ν i).flip ((ℓ ^ (ν - c) : ℕ) • y.1 ν) =
          (pairQ ν i).flip 0 by rw [map_zero]; exact h))
      obtain ⟨x, hx⟩ : ∃ x, (pairQ ν i).flip ((ℓ ^ (ν - c) : ℕ) • y.1 ν) x ≠ 0 := by
        by_contra hh
        push Not at hh
        exact h2 (AddMonoidHom.ext hh)
      rw [AddMonoidHom.flip_apply, map_nsmul] at hx
      exact ⟨⟨x, fun _ ↦ hx⟩⟩
    · exact ⟨⟨0, fun h ↦ absurd h hcν⟩⟩
  let gT : ∀ ν, T (ν + 1) → T ν := fun ν x' ↦ ⟨redH ℓ X ν i x'.1, fun hcν ↦ by
    have h := x'.2 (Nat.le_succ_of_le hcν)
    rw [← y.2 ν, hlev ν i hi, smul_smul, ← pow_succ]
    exact smul_ne_of_eq (by omega) h⟩
  obtain ⟨t, ht⟩ := Assembly.exists_compat_seq' gT
  let x : Hint ℓ X i := ⟨fun ν ↦ (t ν).1, fun ν ↦ congrArg Subtype.val (ht ν)⟩
  have h1 := phi_B hlev hi x y c
  rw [hy x, map_zero] at h1
  have key : ∀ p : QlZl ℓ, p = 0 → (ℓ ^ (c - c) : ℕ) • p = 0 := fun p hp ↦ by rw [hp, smul_zero]
  exact (t c).2 le_rfl (key _ h1.symm)

include hperf in
/-- The pairing $H^i(X,\mathbb Q_\ell)\times H^{N-i}(X,\mathbb Q_\ell)\to\mathbb Q_\ell$ induced by perfect finite-level pairings has zero right kernel -/
theorem _root_.solution (M : PerfectModel ℓ X g N) {i : ℕ} (hi : i ≤ N) :
    Function.Injective (pairRat hlev hi).flip := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hloc : IsLocalizedModule (nonZeroDivisors ℤ_[ℓ])
      (TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] (Hint ℓ X (N - i)) 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ_[ℓ]) ℚ_[ℓ] _).mpr
      (TensorProduct.isBaseChange _ _ _)
  obtain ⟨⟨y, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ_[ℓ])
    (TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] (Hint ℓ X (N - i)) 1) w
  have hs' : (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] y = (algebraMap ℤ_[ℓ] ℚ_[ℓ] s) • w := by
    rw [algebraMap_smul, ← Submonoid.smul_def]
    exact hs.symm
  have hB : ∀ x, B hlev hi x y = 0 := fun x ↦ by
    have h := LinearMap.congr_fun hw (1 ⊗ₜ x)
    rw [LinearMap.flip_apply, LinearMap.zero_apply] at h
    have h2 : pairRat hlev hi (1 ⊗ₜ x) (1 ⊗ₜ y) = 0 := by
      rw [hs', map_smul, h, smul_zero]
    rw [pairRat_tmul, one_mul, one_mul] at h2
    exact (IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ]) (h2.trans (map_zero _).symm)
  have hy := B_right_torsion hlev hperf M hi y hB
  rw [Submodule.mem_torsion_iff] at hy
  obtain ⟨a, ha⟩ := hy
  rw [Submonoid.smul_def] at ha
  have h1 : (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] y = 0 := by
    have h3 : (algebraMap ℤ_[ℓ] ℚ_[ℓ] a) • ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] y) = 0 := by
      rw [algebraMap_smul, ← TensorProduct.tmul_smul, ha, TensorProduct.tmul_zero]
    exact (smul_eq_zero.mp h3).resolve_left
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors a.2)
  rw [h1] at hs'
  exact (smul_eq_zero.mp hs'.symm).resolve_left
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2)

end Padic

end WeilConjectures.PoincareDuality
end

end
