-- Prove2me | Definitions.hex_5f.hex_b2.Def_RNotesQseries_Pending_ASD_EtaProducts
-- name    : RNotesQseries_Pending_ASD_EtaProducts
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:34:29.599492+00:00
-- url     : https://prove2.me/theorems/5fb22d87-324e-5414-8c82-d15e766ff05d
-- title:
--   q-series library module Pending.ASD_EtaProducts (rnote support copy)
-- statement:
--   Support module `Pending.ASD_EtaProducts` of the Lean formalization of Chan, *An Invitation to $q$-Series*, copied verbatim except that the namespace `QseriesFormalization` is renamed to `RNotesQseries`. It supplies lemmas used by the formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I. It declares 8 names.
-- source:
--   H.-C. Chan, An Invitation to q-Series, World Scientific 2011; Lean module QseriesFormalization.Pending.ASD_EtaProducts of the qseries formalization, branch upgrade/lean-4.33 at 25b7e545d93bae73a6567e8998b231f301f0546a.

import Mathlib.RingTheory.PowerSeries.Expand
import Definitions.hex_ec.hex_b2.Def_RNotesQseries_Pending_JTP_FormalPS_Pentagonal
import Definitions.hex_66.hex_f4.Def_RNotesQseries_Pending_Chapter17_ASD_Mod5_Full

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# ASD eta-product formal identities

This file records the modulus-25 eta-product identities obtained from the
closed mod-5 formal Jacobi triple product identities by the substitution
`X ↦ X^5`.
-/

namespace RNotesQseries
namespace Pending
namespace ASDEtaProducts

open PowerSeries
open scoped Topology PowerSeries PowerSeries.WithPiTopology

open JTPFormalPSPentagonal
open RNotesQseries.PartIV.Ch19

/-! ## Expanding AP products -/

theorem continuous_expand (R : Type*) [CommRing R] [TopologicalSpace R]
    (s : ℕ) (hs : s ≠ 0) :
    Continuous (PowerSeries.expand s hs : R⟦X⟧ → R⟦X⟧) := by
  rw [continuous_iff_continuousAt]
  intro φ
  rw [ContinuousAt, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  simp_rw [PowerSeries.coeff_expand s hs]
  by_cases hdiv : s ∣ n
  · simpa [hdiv] using (PowerSeries.WithPiTopology.continuous_coeff R (n / s)).tendsto φ
  · simpa [hdiv] using tendsto_const_nhds

/-- Expanding a single AP factor performs the substitution `X ↦ X^s`. -/
theorem expand_apFactorPS (R : Type*) [CommRing R]
    (s : ℕ) (hs : s ≠ 0) (r m n : ℕ) :
    PowerSeries.expand s hs (apFactorPS R r m n) =
      apFactorPS R (s * r) (s * m) n := by
  rw [apFactorPS, apFactorPS, map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
  congr 1
  ring

/-- Expanding `(X^r;X^m)_∞` gives `(X^(sr);X^(sm))_∞`. -/
theorem expand_qPochAPPS (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (s r m : ℕ) (hs : s ≠ 0) (hm : 0 < m) :
    PowerSeries.expand s hs (qPochAPPS R r m) =
      qPochAPPS R (s * r) (s * m) := by
  unfold qPochAPPS
  rw [(multipliable_apFactorPS R r m hm).map_tprod
    (PowerSeries.expand s hs) (continuous_expand R s hs)]
  exact tprod_congr fun n => expand_apFactorPS R s hs r m n

/-! ## Hirschhorn §3.6.5: the mod-25 F/G eta products -/

/-- Hirschhorn's `F(q^5) = (q^10,q^15,q^25;q^25)_∞`. -/
noncomputable def asd5FProductPS
    (R : Type*) [CommRing R] [TopologicalSpace R] : R⟦X⟧ :=
  qPochAPPS R 10 25 * qPochAPPS R 15 25 * qPochAPPS R 25 25



/--
The theta side of `F(q^5)`: the mod-5 `pentagonal023` theta series after
`X ↦ X^5`, i.e. `∑ (-1)^k X^((25k^2 - 5k)/2)`.
-/
noncomputable def asd5FSeriesPS (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.expand 5 (by decide) (pentagonal023SeriesPS R)



@[simp] theorem coeff_asd5FSeriesPS (R : Type*) [CommRing R] (n : ℕ) :
    (asd5FSeriesPS R).coeff n =
      if 5 ∣ n then pentagonal023Coeff R (n / 5) else 0 := by
  rw [asd5FSeriesPS, PowerSeries.coeff_expand]
  by_cases hdiv : 5 ∣ n <;> simp [hdiv]



theorem expand_pentagonalProduct023PS
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    PowerSeries.expand 5 (by decide) (pentagonalProduct023PS R) =
      asd5FProductPS R := by
  unfold pentagonalProduct023PS asd5FProductPS
  rw [map_mul, map_mul]
  rw [expand_qPochAPPS R 5 2 5 (by decide) (by norm_num),
    expand_qPochAPPS R 5 3 5 (by decide) (by norm_num),
    expand_qPochAPPS R 5 5 5 (by decide) (by norm_num)]



/-- Formal `F(q^5)` eta-product identity over `ℂ`. -/
theorem asd5FProductPS_eq_asd5FSeriesPS_complex :
    asd5FProductPS ℂ = asd5FSeriesPS ℂ := by
  rw [← expand_pentagonalProduct023PS ℂ]
  unfold asd5FSeriesPS
  rw [pentagonalProduct023PS_eq_pentagonal023SeriesPS_complex]



/-! ## Integral and mod-5 forms of the two JTP product identities -/

























/-!
## Section-to-eta bridge, conditional on the remaining A-section identifications

The hard coefficient-level gap left by this file is the identification
`A 0 = F(q^5)` and `A 1 = -3qG(q^5)` in `ZMod 5`.  The following lemmas
show that once those two identifications are supplied, the section-form ASD
congruences from `Chapter17_ASD_Mod5_Full` immediately rewrite to the
eta-product form.
-/



open RNotesQseries.Pending.ASDMod5
open RNotesQseries.Pending.ASDMod5Full
open RNotesQseries.PartIV.Ch17

























































































/-! ### UNCONDITIONAL ASD mod-5 η-quotient congruences (Hirschhorn 3.6.7)

The `A 0 = F`, `A 1 = -3qG` identifications are now theorems
(`A0_eq_asd5FProductPS_zmod5`, `A1_eq_asd5GShiftedProductPS_zmod5`), so the
conditional forms above become unconditional. -/









end ASDEtaProducts
end Pending
end RNotesQseries


