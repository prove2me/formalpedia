-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_isStandardSmooth_one_chart
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:34:22.506185+00:00
-- url     : https://prove2.me/submissions/42b8e4fd-f747-4df8-94cd-1e8342cf8d15

import Mathlib
import Definitions.hex_c1.hex_5b.Def_WeilConjectures_TraceFormula_FinitenessRadGenSpread

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_isStandardSmooth_one_chart`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Polynomial TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false

section PolyBC

variable (L : Type) [Field L] (C : Type) [CommRing C] [Algebra L C] [Algebra L[X] C]
  [IsScalarTower L L[X] C] (E : Type) [Field E] [Algebra L E]

end PolyBC

section CL

variable (B0 : Type) [CommRing B0] [IsDomain B0] (C0 : Type) [CommRing C0] [IsDomain C0]
  [Algebra B0[X] C0] [Algebra.Etale B0[X] C0]

variable (g0 : B0[X])
  (hu : IsUnit (algebraMap B0[X] C0 g0))

end CL

section GenEquiv

variable (B0 : Type)
  [CommRing B0]
  [IsDomain B0]
  (C0 : Type)
  [CommRing C0]
  [Algebra B0[X] C0]

end GenEquiv

section ChartSmooth

attribute [local instance] Polynomial.algebra

variable {R' K' T : Type} [CommRing R'] [IsDomain R'] [Field K'] [Algebra R' K']
  [IsFractionRing R' K'] [CommRing T] [IsDomain T] [Algebra R'[X] T] [Algebra R' T]
  [IsScalarTower R' R'[X] T] [Algebra.Etale R'[X] T]

/-- Standard smooth charts at generic points -/
theorem _root_.solution (g : R'[X])
    (hgi : ∀ t : T, ∃ k : ℕ, IsIntegral R'[X] (algebraMap R'[X] T g ^ k * t))
    (hg0 : algebraMap R'[X] T g ≠ 0)
    [Algebra.FinitePresentation R' (integralClosure R'[X] T)]
    (hsm : Algebra.Smooth K' (K'[X] ⊗[R'[X]] integralClosure R'[X] T))
    (y : Ideal (integralClosure R'[X] T)) [y.IsPrime]
    (hy : y.comap (algebraMap R' (integralClosure R'[X] T)) = ⊥) :
    ∃ r ∉ y, Algebra.IsStandardSmoothOfRelativeDimension 1 R' (Localization.Away r) := by
  letI : Algebra (integralClosure R'[X] T) (K'[X] ⊗[R'[X]] integralClosure R'[X] T) :=
    Algebra.TensorProduct.rightAlgebra
  let M := (nonZeroDivisors R').map (Polynomial.C : R' →+* R'[X])
  have : IsLocalization M K'[X] := Polynomial.isLocalization _ K'
  have : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure R'[X] T) M)
      (K'[X] ⊗[R'[X]] integralClosure R'[X] T) :=
    IsLocalization.tensorRight (S := integralClosure R'[X] T) K'[X] M
  have : IsScalarTower R' (integralClosure R'[X] T) (K'[X] ⊗[R'[X]] integralClosure R'[X] T) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      change algebraMap R' K'[X] x ⊗ₜ (1 : integralClosure R'[X] T) =
        (1 : K'[X]) ⊗ₜ algebraMap R' (integralClosure R'[X] T) x
      rw [IsScalarTower.algebraMap_apply R' R'[X] (integralClosure R'[X] T),
        IsScalarTower.algebraMap_apply R' R'[X] K'[X], Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one (algebraMap R' R'[X] x), TensorProduct.smul_tmul]
  have : Algebra.FormallySmooth K' (K'[X] ⊗[R'[X]] integralClosure R'[X] T) := inferInstance
  have hdisj : Disjoint ((Algebra.algebraMapSubmonoid (integralClosure R'[X] T) M :
      Submonoid _) : Set (integralClosure R'[X] T)) y := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩ hmem
    have : b ∈ y.comap (algebraMap R' (integralClosure R'[X] T)) := by
      rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply R' R'[X] (integralClosure R'[X] T)]
      exact hmem
    rw [hy, Ideal.mem_bot] at this
    exact nonZeroDivisors.ne_zero hb this
  have hsa := isSmoothAt_of_formallySmooth_localization (R' := R') (K' := K')
    (S := K'[X] ⊗[R'[X]] integralClosure R'[X] T)
    (Algebra.algebraMapSubmonoid (integralClosure R'[X] T) M) y hdisj
  obtain ⟨r, hr, hstd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth R' y
  refine ⟨r, hr, ?_⟩
  have hr0 : (r : T) ≠ 0 := fun h ↦ hr (by
    rw [show r = 0 from Subtype.ext h]
    exact y.zero_mem)
  have hu : IsUnit ((algebraMap T (FractionRing T)).comp
      (integralClosure R'[X] T).val.toRingHom r) := by
    rw [isUnit_iff_ne_zero, RingHom.comp_apply, Ne, ← map_zero (algebraMap T _),
      (IsFractionRing.injective T (FractionRing T)).eq_iff]
    exact hr0
  letI : Algebra (Localization.Away r) (FractionRing T) :=
    (IsLocalization.Away.lift r hu).toAlgebra
  have hcomp : ∀ n : integralClosure R'[X] T, algebraMap (Localization.Away r) (FractionRing T)
      (algebraMap _ (Localization.Away r) n) = algebraMap T (FractionRing T) n := fun n ↦
    IsLocalization.Away.lift_eq r hu n
  have := isFractionRing_away_integralClosure g hgi hg0 r hcomp
  have : Algebra.FormallyEtale (Localization.Away r) (FractionRing T) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Localization.Away r))
  have : Nontrivial (Localization.Away r) :=
    (algebraMap (Localization.Away r) (FractionRing T)).domain_nontrivial
  have : IsScalarTower R' (Localization.Away r) (FractionRing T) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [IsScalarTower.algebraMap_apply R' (integralClosure R'[X] T) (Localization.Away r), hcomp,
        IsScalarTower.algebraMap_apply R' T (FractionRing T)]
      rfl
  have : Algebra.FormallyEtale T (FractionRing T) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors T)
  have : Algebra.FormallyEtale R'[X] (FractionRing T) := Algebra.FormallyEtale.comp R'[X] T _
  exact isStandardSmoothOfRelativeDimension_one (F := FractionRing T)

end ChartSmooth

end WeilConjectures.TraceFormula.Finiteness
end

end
