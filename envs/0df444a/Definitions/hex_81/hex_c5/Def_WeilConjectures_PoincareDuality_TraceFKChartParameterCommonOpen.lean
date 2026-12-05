-- Prove2me | Definitions.hex_81.hex_c5.Def_WeilConjectures_PoincareDuality_TraceFKChartParameterCommonOpen
-- name    : WeilConjectures_PoincareDuality_TraceFKChartParameterCommonOpen
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:42.865164+00:00
-- url     : https://prove2.me/theorems/81c5a48b-a0cc-5776-9351-e9071fec4424
-- title:
--   Finitely many germs at a prime are realized on a common principal open
-- statement:
--   For a prime $\mathfrak p$ of a ring $R$ and $s\notin\mathfrak p$, `chartAwayToStalk` is the map $R[1/s]\to R_{\mathfrak p}$. Given finitely many elements $u_i\in R_{\mathfrak p}$, there are $s\notin\mathfrak p$ and $v_i\in R[1/s]$ mapping to them, with $v_i=v_j$ whenever $u_i=u_j$.
-- source:
--   SGA 4, exposé XVIII, 2.5–2.6, as cited in the source file; not checked in the PDF in this pass. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Integer

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finitely many germs at a prime are realized on a common principal open -/

noncomputable section

namespace WeilConjectures.PoincareDuality.TraceFK

variable {R : Type*} [CommRing R]

private theorem primeComplement_contains_powers (p : PrimeSpectrum R)
    {s : R} (hs : s ∉ p.asIdeal) : Submonoid.powers s ≤ p.asIdeal.primeCompl :=
  Submonoid.powers_le.mpr hs

/-- The map `R[1/s] → R_p` for `s ∉ p`. -/
def chartAwayToStalk (p : PrimeSpectrum R) (s : R) (hs : s ∉ p.asIdeal) :
    Localization.Away s →+* Localization.AtPrime p.asIdeal :=
  IsLocalization.lift (M := Submonoid.powers s) (fun y ↦
    IsLocalization.map_units (Localization.AtPrime p.asIdeal)
      (⟨y.val, primeComplement_contains_powers p hs y.property⟩ : p.asIdeal.primeCompl))

theorem exists_commonOpen_parameterLifts (p : PrimeSpectrum R) {ι : Type*} [Finite ι]
    (u : ι → Localization.AtPrime p.asIdeal) :
    ∃ (s : R) (hs : s ∉ p.asIdeal) (v : ι → Localization.Away s),
      (∀ i, chartAwayToStalk p s hs (v i) = u i) ∧
      ∀ i j, u i = u j → v i = v j := by
  let L := Localization.AtPrime p.asIdeal
  let I := Set.range u
  have : Finite I := Set.finite_range u |>.to_subtype
  obtain ⟨s, h⟩ := IsLocalization.exist_integer_multiples_of_finite p.asIdeal.primeCompl
    (fun i : I ↦ (i.val : L))
  choose a ha using h
  let t : Submonoid.powers (s : R) := ⟨s, Submonoid.mem_powers _⟩
  let w (i : I) := IsLocalization.mk' (Localization.Away (s : R)) (a i) t
  let ind (i : ι) : I := ⟨u i, Set.mem_range_self i⟩
  refine ⟨s, s.property, w ∘ ind, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · change chartAwayToStalk p s s.property (w (ind i)) = u i
    apply (IsLocalization.lift_mk'_spec (M := Submonoid.powers (s : R))
      (S := Localization.Away (s : R)) (g := algebraMap R L) _ (a (ind i)) (u i) t).2
    exact (ha (ind i)).trans (Algebra.smul_def _ _)
  · exact congrArg w (Subtype.ext hij)

end WeilConjectures.PoincareDuality.TraceFK


