-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.finiteExtensionOrder_mul
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:14:39.804003+00:00
-- url     : https://prove2.me/submissions/792b274d-c1ee-4afe-8188-cb1005eed185

import Mathlib.Data.ENat.BigOperators
import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Definitions.hex_7c.hex_5d.Def_WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrder

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.finiteExtensionOrder_mul`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open scoped WithZero

namespace WeilConjectures.PoincareDuality.TraceFK

open Ideal IsDedekindDomain IsLocalRing Module

/-- The order at a height-one prime is additive -/
theorem _root_.solution
    {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K]
    (v : HeightOneSpectrum A) (x y : Kˣ) :
    finiteExtensionOrder v (x * y) =
      finiteExtensionOrder v x + finiteExtensionOrder v y := by
  let val := v.valuation K
  have hx : val (x : K) ≠ 0 := (Valuation.ne_zero_iff _).2 x.ne_zero
  have hy : val (y : K) ≠ 0 := (Valuation.ne_zero_iff _).2 y.ne_zero
  have hmap : val ((x * y : Kˣ) : K) = val (x : K) * val (y : K) := by
    exact val.map_mul _ _
  have hlog : WithZero.log (val ((x * y : Kˣ) : K)) =
      WithZero.log (val (x : K)) + WithZero.log (val (y : K)) := by
    rw [hmap]
    exact WithZero.log_mul hx hy
  change -WithZero.log (val ((x * y : Kˣ) : K)) =
    -WithZero.log (val (x : K)) + -WithZero.log (val (y : K))
  rw [hlog]
  abel

end WeilConjectures.PoincareDuality.TraceFK
end

end
