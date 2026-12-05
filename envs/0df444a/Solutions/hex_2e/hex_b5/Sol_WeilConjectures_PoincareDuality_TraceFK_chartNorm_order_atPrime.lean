-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartNorm_order_atPrime
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:55:23.217308+00:00
-- url     : https://prove2.me/submissions/096ba5c1-9cd4-4a92-a16f-1aea20557756

import Mathlib.Data.ENat.BigOperators
import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DedekindDomain.Instances
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Localization.AtPrime.Extension
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Definitions.hex_02.hex_d2.Def_WeilConjectures_PoincareDuality_TraceFKChartNormFraction
import Theorems.hex_c3.hex_c3.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNorm_order_atPrime_of_localization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartNorm_order_atPrime`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Ideal IsDedekindDomain
open scoped nonZeroDivisors

namespace WeilConjectures.PoincareDuality.TraceFK

variable {A B K L : Type*} [CommRing A] [IsDedekindDomain A]
  [CommRing B] [IsDedekindDomain B] [Algebra A B] [Module.Finite A B]
  [Module.IsTorsionFree A B]
  [Field K] [Field L] [Algebra K L] [Algebra A K] [IsFractionRing A K]
  [Algebra B L] [IsFractionRing B L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L]

/-- Orders of norms in an extension of Dedekind domains -/
theorem _root_.solution (p : HeightOneSpectrum A) (x : Lˣ) :
    finiteExtensionOrder p (Units.map (Algebra.norm K (S := L)) x) =
      ∑ᶠ q : {q : HeightOneSpectrum B // q.asIdeal.LiesOver p.asIdeal},
        (q.1.asIdeal.inertiaDeg A : ℤ) * finiteExtensionOrder q.1 x := by
  let M := p.asIdeal.primeCompl
  let N := Algebra.algebraMapSubmonoid B M
  let R := Localization.AtPrime p.asIdeal
  let T := Localization N
  have hM : M ≤ A⁰ := p.asIdeal.primeCompl_le_nonZeroDivisors
  have hN : N ≤ B⁰ :=
    algebraMapSubmonoid_le_nonZeroDivisors_of_faithfulSMul B hM
  let : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A p.ne_bot R
  let : IsDedekindDomain T := IsLocalization.isDedekindDomain B hN T
  have : Module.Finite R T := Module.Finite.of_isLocalization A B M
  have : Module.IsTorsionFree R T := Module.IsTorsionFree.of_isLocalization A B hM
  have : Module.Free R T := Module.free_of_finite_type_torsion_free'
  let : Algebra R K := IsLocalization.localizationAlgebraOfSubmonoidLe R K M A⁰ hM
  let : Algebra T L := IsLocalization.localizationAlgebraOfSubmonoidLe T L N B⁰ hN
  have : IsScalarTower A R K :=
    IsLocalization.localization_isScalarTower_of_submonoid_le R K M A⁰ hM
  have : IsScalarTower B T L :=
    IsLocalization.localization_isScalarTower_of_submonoid_le T L N B⁰ hN
  have : IsFractionRing R K := IsFractionRing.isFractionRing_of_isLocalization M R K hM
  have : IsFractionRing T L := IsFractionRing.isFractionRing_of_isLocalization N T L hN
  let : Algebra R L := Algebra.compHom L (algebraMap R K)
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A R L := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    rw [Algebra.compHom_algebraMap_eq, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply A R K,
      ← IsScalarTower.algebraMap_apply A K L]
  have : IsScalarTower R T L := by
    apply IsScalarTower.of_algebraMap_eq'
    apply IsLocalization.ringHom_ext M
    ext a
    simp only [RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply A R L, ← IsScalarTower.algebraMap_apply A R T,
      IsScalarTower.algebraMap_apply A B T, ← IsScalarTower.algebraMap_apply B T L,
      ← IsScalarTower.algebraMap_apply A B L]
  have : IsLocalization (Algebra.algebraMapSubmonoid T R⁰) L :=
    chartFraction_isLocalization (A := R)
  exact chartNorm_order_atPrime_of_localization (R := R) (T := T) p hN x

end WeilConjectures.PoincareDuality.TraceFK
end

end
