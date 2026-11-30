-- Prove2me | solution 1 for Zeta23.PrimeSide.setIntegral_compl_sqI_majK2_le
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-08-18T04:47:55.466204+00:00
-- url     : https://prove2.me/submissions/69f44f5b-11cb-4df9-ab10-db2ff403c140

import Mathlib
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Definitions.hex_b7.hex_aa.Def_Zeta23_Defs
import Definitions.hex_e6.hex_1b.Def_Zeta23_FromPNTPlus_EulerMaclaurin
import Definitions.hex_a9.hex_e6.Def_Zeta23_FromPNTPlus_Mertens
import Definitions.hex_4b.hex_a4.Def_Zeta23_Hypotheses
import Definitions.hex_d0.hex_98.Def_Zeta23_PrimeSideA_Basic
import Definitions.hex_39.hex_c5.Def_Zeta23_PrimeSideA_Defs
import Definitions.hex_a0.hex_c3.Def_Zeta23_PrimeSideA_EndsCore
import Definitions.hex_20.hex_0a.Def_Zeta23_PrimeSideA_EndsE2
import Definitions.hex_71.hex_9d.Def_Zeta23_PrimeSideA_EndsNu
import Theorems.hex_7c.hex_1a.Thm_Zeta23_PrimeSide_Setting_tau_mem
import Theorems.hex_51.hex_70.Thm_Zeta23_PrimeSide_integrable_psiA_shift_mul_nu

-- from Zeta23.PrimeSideA.Basic
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Part of the Zeta23 formalization of
  "More than two thirds of the zeros of the Riemann zeta function lie on the critical line".
-/


-- Contains: LocalHyps, EventuallyAt, the 𝓜-bilinearity/sup-bound lemmas, the large-T regime
-- lemmas, and all per-grid-point lemmas for [prop:trace].

/-!
# Prime side, part A — paper §5 [sec:prime]:  [prop:trace], [lem:ends], [eq:Msplit], [prop:mumu], [prop:cross]

Seam with `PrimeSideB.lean` ([prop:PP], [thm:traces]): see the header of
`Zeta23/PrimeSideA/Defs.lean`.  Everything here is ζ-free: the zeros never
appear in §5 ("In this section the zeros play no role", §5); `N(T,2T)` enters [prop:trace]
only through [eq:muints] + [eq:RvM], which we take as hypotheses on an abstract real `N`.

## Shape of the results
All error terms are explicit inequalities, uniform in `T`:
  `∃ C, EventuallyAt cϱ lam (fun p F => |lhs p F − main p F| ≤ C * err p)`
where `EventuallyAt cϱ lam P` means: there is `T₀` such that `P p F` holds for every parameter set
`p` with `p.lam = lam`, `T₀ ≤ p.T` and every taper datum `F` satisfying `LocalHyps cϱ p F`.
So `C` and `T₀` may depend on `c_ϱ`, on the constants inside H-Γ/H-cheb, and on `λ` — the paper
has `C` depending on ϱ only and `T₀ = T₀(λ)` (§5.5); ours is the (weaker, sufficient at fixed λ)
reading.  This is a deviation from the paper.

## Hypotheses consumed (all proved elsewhere in the repository; none is a Lean axiom)
* `Zeta23.GammaFacts` (H-Γ [eq:mufacts]+[eq:muints]) and `Zeta23.ChebyshevMertens` (H-cheb
  [lem:cheb]) — Zeta23/Hypotheses.lean, verbatim (fields of `PaperInputs`).
* `LocalHyps cϱ p F` — taper/test-family facts [eq:psidef], [eq:abdef], [eq:gbounds], [eq:Phi2FT],
                      `∫φ̂² = 2πaL`, `Φ(0) = aL`, `∫Φ² = 2πbL`;
                      [lem:poisson] (★); [eq:PiPfacts] for Π_X;
                      parameter regime [eq:wrange], `0<λ≤1`.
-/

noncomputable section

open MeasureTheory Real Set Finset
open scoped BigOperators ArithmeticFunction

namespace Zeta23
namespace PrimeSide

/-! ## Hypothesis packages

H-Γ and H-cheb are Zeta23/Hypotheses.lean's `Zeta23.GammaFacts` and `Zeta23.ChebyshevMertens` (about the
concrete `Zeta23.mu` and Λ-sums), taken verbatim.  The taper/test-family facts are packaged here: -/




/-! ### Bilinearity and symmetry of 𝓜[·,·] (§5.4: "a symmetric bilinear form (Φ² is even)") -/

section MformLemmas
variable {Φ : ℝ → ℝ} {T : ℝ}








end MformLemmas


/-! ### The "insert sup bounds" estimate for 𝓜[·,·]  (§5.4) -/

section SupBound
variable {Φ : ℝ → ℝ} {T : ℝ}



end SupBound


/-! ### The large-T regime: elementary consequences of the hypotheses -/

section Regime
variable {cϱ : ℝ} {p : Setting} {F : LocalFun}












/-! ### Window-generic core of the taper hypotheses (paper §7.1 [subsec:MT])

"Nothing in Sections 4–5 used that φ is flat-topped" — except the [eq:gbounds] plateau lower
bound and the [eq:abdef] lower bound on b.  LocalHypsCore is LocalHyps minus exactly those two
facts, with the window-generic replacements g_nonneg and b_ge_half (both hold for the
Montgomery–Taylor window of [thm:D], which does not satisfy LocalHyps).  Surviving field names
are identical to LocalHyps'.  The window-generic §5 results can be re-typed over this
structure; the structure itself is purely additive. -/






/-! Core copies of the LocalHyps helper lemmas (same names under the Core namespace). -/













lemma LocalHypsCoreW.eight_le_L {cϱ : ℝ} {p : Setting} {F : LocalFun}
    (hF : LocalHypsCoreW cϱ p F) : 8 ≤ p.L := by
  linarith [hF.one_le_w, hF.w_le]

lemma LocalHypsCoreW.L_pos {cϱ : ℝ} {p : Setting} {F : LocalFun}
    (hF : LocalHypsCoreW cϱ p F) : 0 < p.L := by
  linarith [hF.eight_le_L]








end Regime

/-! ### Elementary lemmas for [prop:trace] -/

section TraceLemmas




variable {cϱ : ℝ} {p : Setting} {F : LocalFun}




end TraceLemmas

/-! ### Analytic lemmas for [prop:trace]: growth and increments of μ, decay of Π_X -/

section TraceAnalytic
variable {cϱ : ℝ} {p : Setting} {F : LocalFun}






















end TraceAnalytic

end PrimeSide
end Zeta23
end
end

-- from Zeta23.PrimeSideA.EndsCore
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23 — prime side, [lem:ends] "End effects" (§5, §5.3 of the paper), with [eq:Kdef],
[eq:trG2int], [eq:Kbounds].

TARGET (consumed by thm:traces):
  theorem lem_ends (hΓ : GammaFacts) (hcheb : ChebyshevMertens) (hlam : 0 < lam ∧ lam ≤ 1) :
    ∃ C : ℝ, EventuallyAt cϱ lam (fun p F =>
      |trGt2A p F - MtotalA p F| ≤ C * (p.L * p.l * Real.log p.l * (p.l ^ 2 + p.X)))

PAPER (§5.3, verbatim): "For T ≥ T₀,  tr G̃² = 𝓜 + O(L l log l (l² + X)),
  𝓜 := ∬_{I×I} Φ(τ−τ')² ν_X(τ) ν_X(τ') dτ dτ'."

ROUTE (paper's, §5.3, with two simplifications that only change absolute constants):
* [eq:trG2int]  L² tr G̃² = Σ_{k,l<d} G_{kl}² = ∬_{ℝ²} K(τ,τ')² ν(τ)ν(τ') dτdτ',
  K(τ,τ') := Σ_{0≤k<d} φ̂(τ−τ_k)φ̂(τ'−τ_k) [eq:Kdef]  — here a product of two integrals and a
  FINITE sum, so no Fubini beyond ∫(f)·∫(g) = ∬ f⊗g.
* K_∞ := Σ_{k∈ℤ} φ̂(τ−τ_k)φ̂(τ'−τ_k) = L Φ(τ−τ') by [lem:poisson] (LocalHyps.poisson), so
  ∬_{I×I} K_∞² νν' = L² 𝓜, and  L²(tr G̃² − 𝓜)·L² … precisely:
  Σ G² − L²𝓜·… = 𝓔₁ + 𝓔₂,  𝓔₁ := ∬_{I×I}(K² − K_∞²)νν',  𝓔₂ := ∬_{ℝ²∖I×I} K²νν'.
* [eq:Kbounds]  |K|, |K_∞| ≤ L² (paper: aL²; a ≤ 1);  |K_out| = |K_∞ − K| handled by the
  weighted AM–GM  |Σ_{k∉[0,d)} a_k b_k| ≤ ½(s ρ(τ) + ρ(τ')/s), ρ(τ) := Σ_{k∉[0,d)} φ̂(τ−τ_k)²
  = aL² − Σ_{k<d} φ̂(τ−τ_k)² (Poisson diagonal — a FINITE expression), with s := g(τ')/g(τ),
  g := (1 + dist(·,∂I))⁻².  This replaces the paper's (∫_I ψ_k)²-sum (§5.3) and gives
  |𝓔₁| ≤ 2L²B²(∫_I ρ/g)(∫_I g) ≪ L²B²·L·l ≤ L³B² l log l  — within the lemma's error (the paper
  gets L³B² log L here; the slack l is free since 𝓔₂ is the dominant term anyway).
* 𝓔₂ exactly as the paper (§5.3): |𝓔₂| ≤ 2L² Σ_{k<d}(∫_{I^c}ψ_k|ν|)(∫_ℝ ψ_k|ν|),
  second factor ≤ 3Ψ₀B, Σ_k first factor = ∫_{I^c}|ν|σ ≪ BLl via the grid bound
  σ(τ) ≤ ψ(Δ) + h⁻¹∫_Δ^∞ψ, σ ≤ d ψ(Δ); for the far range we use log⁺x ≤ 2√x instead of
  integrating logarithms (constants only).
* [eq:Bdef] |ν_X(τ)| ≤ B + log⁺(|τ|/4T), B = l + 4√X: Zeta23/PiFacts.lean
  (from H-Γ + H-cheb); B² ≤ 2l² + 32X.
All constants C may depend on c_ϱ and λ (PrimeSideA convention); T₀ likewise.

FILE LAYOUT:
  EndsCore.lean (this file) — defs, continuity/integrability, [eq:trG2int],
     decomposition, ψ toolkit, [eq:Kbounds] pointwise;
  EndsE1.lean — calE1_bound;   EndsE2.lean (1-D estimates N1/N2 in EndsNu.lean,
     weights in EndsWeighted.lean) — calE2_bound;
  Ends.lean — assembly lem_ends' / lem_ends (proved from the two bounds).
-/

noncomputable section

open MeasureTheory Real Set Finset
open scoped BigOperators

namespace Zeta23
namespace PrimeSide

/-! The ψ majorant `psiA cϱ p r = min(L, 2/|r|, c_ϱ/(w r²))` [eq:psidef] and the [eq:psiints]
facts (psi_integrable, psi_sq_integrable, integral_psi_Ioi_le, integral_psi_sq_le, phiHat_le_psi,
Phi_le_psi) are in Zeta23/PrimeSideA (`LocalHyps`). -/



variable {cϱ : ℝ} (p : Setting) (F : LocalFun) (ν : ℝ → ℝ)

/-! ν-GENERIC LAYER (for Theorem E): every object below that involves the density is
stated for an ABSTRACT `ν : ℝ → ℝ` (hypotheses: `Continuous ν` and `NuBound p B ν` for a free
`B ≥ 0`); ζ is the instantiation `ν := Zeta23.nuX p.X`, `B := Bconst p` (bridges by `rfl`). -/





/-! ## [eq:Kdef] -/




/-! All double integrals below are integrals over `ℝ × ℝ` w.r.t. `volume` (= `volume.prod
volume`), restricted to `I ×ˢ I` or its complement where indicated — the same spelling as
`Mform` in Zeta23/PrimeSideA/Defs.lean. -/






variable {p F ν}

section Structure
variable {B : ℝ}
/-! ## [eq:trG2int] and the decomposition -/







/-! ### Integrability ("the interchange being justified by absolute convergence", §5.3) -/


















end Structure

section PsiToolkit
/-! ## ψ toolkit  (generic facts about `psiA cϱ p` = min(L, 2/|r|, c/(w r²)) [eq:psidef]).
Statements are consumed by EndsE1/EndsE2. -/
variable {cϱ : ℝ} {p : Setting} {F : LocalFun}

theorem psiA_of_ne_zero {r : ℝ} (hr : r ≠ 0) :
    psiA cϱ p r = min p.L (min (2 / |r|) (cϱ / (p.w * r ^ 2))) := by
  simp [psiA, hr]






theorem psiA_nonneg (hL : 0 ≤ p.L) (hc : 0 ≤ cϱ) (hw : 0 < p.w) (r : ℝ) : 0 ≤ psiA cϱ p r := by
  by_cases hr : r = 0
  · simp [psiA, hr, hL]
  · rw [psiA_of_ne_zero hr]
    refine le_min hL (le_min (by positivity) (by positivity))
















end PsiToolkit

section Kbounds
/-! ## [eq:Kbounds] pointwise (§5.3) -/
variable {cϱ : ℝ} {p : Setting} {F : LocalFun}









/-! ### K_out pointwise (weighted AM–GM), for 𝓔₁ -/





end Kbounds


end PrimeSide
end Zeta23
end
end

-- from Zeta23.PrimeSideA.EndsE2
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23 — [lem:ends], bound for 𝓔₂ (§5.3).  Statement consumed by
Zeta23/PrimeSideA/Ends.lean.
Substrate: Zeta23/PrimeSideA/EndsWeighted.lean; 1-D estimates N1/N2 from
Zeta23/PrimeSideA/EndsNu.lean.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Real Set

namespace Zeta23
namespace PrimeSide

section Assembly

variable {cϱ : ℝ} {p : Setting} {F : LocalFun} {ν : ℝ → ℝ} {B : ℝ}







end Assembly

section Bounds
variable (cϱ lam : ℝ)






end Bounds

end PrimeSide
end Zeta23
end
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Real Set
open Zeta23
open PrimeSide
variable {cϱ : ℝ} {p : Setting} {F : LocalFun} {ν : ℝ → ℝ} {B : ℝ}

theorem solution (hνc : Continuous ν) (hF : LocalHypsCoreW cϱ p F)
    (hν : NuBound p B ν) (hB1 : 1 ≤ B) (hT1 : 1 ≤ p.T) {M1 M2 : ℝ} (hM1nn : 0 ≤ M1)
    (hN1 : ∀ a ∈ Icc p.T (2 * p.T), ∫ τ : ℝ, psiA cϱ p (τ - a) * |ν τ| ≤ M1)
    (hN2 : ∫ τ in (p.I)ᶜ, (∑ k ∈ Finset.range p.d, psiA cϱ p (τ - p.tau k)) * |ν τ| ≤ M2) :
    ∫ q in (sqI p)ᶜ, majK2 cϱ p ν q ≤ 2 * (p.L ^ 2 * M1 * M2) := by
  have hT0 : (0 : ℝ) < p.T := by linarith
  have hL0 : (0 : ℝ) < p.L := hF.L_pos
  have hw1 : (1 : ℝ) ≤ p.w := hF.one_le_w
  have hc4 : (4 : ℝ) ≤ cϱ := hF.four_le_cϱ
  -- grid points lie in [T, 2T]
  have htau : ∀ k ∈ Finset.range p.d, (p.tau k : ℝ) ∈ Icc p.T (2 * p.T) := by
    intro k hk
    have := Setting.tau_mem p hL0 hT0.le hk
    exact ⟨this.1, this.2⟩
  -- per-k integrability of the 1-D weights
  have hwk : ∀ k ∈ Finset.range p.d,
      Integrable (fun τ : ℝ => psiA cϱ p (τ - p.tau k) * |ν τ|) :=
    fun k hk => integrable_psiA_shift_mul_nu hνc hF hν hB1 hT1 (htau k hk)
  have hsum_int : Integrable (fun τ : ℝ =>
      (∑ k ∈ Finset.range p.d, psiA cϱ p (τ - p.tau k)) * |ν τ|) := by
    have := integrable_finsetSum (Finset.range p.d) hwk
    refine this.congr (Filter.Eventually.of_forall fun τ => ?_)
    simp only [Finset.sum_mul]
  have hψnn : ∀ (τ : ℝ) (k : ℕ), 0 ≤ psiA cϱ p (τ - p.tau k) :=
    fun τ k => psiA_nonneg hL0.le (by linarith) (by linarith) _
  -- global integrability of the majorant (finite sum of products of 1-D integrable weights)
  have hMnn : ∀ q : ℝ × ℝ, 0 ≤ majK2 cϱ p ν q := fun q =>
    mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ =>
      mul_nonneg (hψnn q.1 k) (hψnn q.2 k))) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have habs : Integrable (fun q : ℝ × ℝ => majK2 cϱ p ν q) := by
    have h : Integrable (fun q : ℝ × ℝ => ∑ k ∈ Finset.range p.d,
        (p.L ^ 2 * (psiA cϱ p (q.1 - p.tau k) * |ν q.1|)) * (psiA cϱ p (q.2 - p.tau k) * |ν q.2|)) := by
      refine integrable_finsetSum _ fun k hk => ?_
      exact ((hwk k hk).const_mul (p.L ^ 2)).mul_prod (hwk k hk)
    refine h.congr (Filter.Eventually.of_forall fun q => ?_)
    simp only [majK2]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  -- Step B: complement of the square inside the union of two strips
  set S₁ : Set (ℝ × ℝ) := ((p.I)ᶜ) ×ˢ (univ : Set ℝ) with hS₁
  set S₂ : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ ((p.I)ᶜ) with hS₂
  have hmI : MeasurableSet ((p.I)ᶜ) := measurableSet_Icc.compl
  have hmS₁ : MeasurableSet S₁ := hmI.prod MeasurableSet.univ
  have hmS₂ : MeasurableSet S₂ := MeasurableSet.univ.prod hmI
  have hsub : (sqI p)ᶜ ⊆ S₁ ∪ S₂ := by
    rintro ⟨τ, τ'⟩ hq
    rw [Set.mem_compl_iff] at hq
    unfold sqI at hq
    rw [Set.mem_prod] at hq
    push Not at hq
    by_cases h1 : τ ∈ p.I
    · exact Or.inr ⟨trivial, hq h1⟩
    · exact Or.inl ⟨h1, trivial⟩
  have hB : ∫ q in (sqI p)ᶜ, majK2 cϱ p ν q
      ≤ (∫ q in S₁, majK2 cϱ p ν q) + ∫ q in S₂, majK2 cϱ p ν q := by
    have h1 : ∫ q in (sqI p)ᶜ, majK2 cϱ p ν q ≤ ∫ q in S₁ ∪ S₂, majK2 cϱ p ν q :=
      setIntegral_mono_set habs.integrableOn
        (Filter.Eventually.of_forall fun q => hMnn q)
        hsub.eventuallyLE
    refine h1.trans ?_
    rw [← Set.union_diff_self]
    rw [setIntegral_union disjoint_sdiff_self_right (hmS₂.diff hmS₁)
      habs.integrableOn habs.integrableOn]
    have hmono : ∫ q in S₂ \ S₁, majK2 cϱ p ν q ≤ ∫ q in S₂, majK2 cϱ p ν q :=
      setIntegral_mono_set habs.integrableOn
        (Filter.Eventually.of_forall fun q => hMnn q)
        ((Set.diff_subset : S₂ \ S₁ ⊆ S₂).eventuallyLE)
    linarith
  -- Step C: iterated-integral bound over S₁ (constrained first coordinate)
  have hrestrict1 : (volume : Measure (ℝ × ℝ)).restrict S₁
      = (volume.restrict ((p.I)ᶜ)).prod volume := by
    rw [hS₁, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hint1 : Integrable (fun q : ℝ × ℝ => majK2 cϱ p ν q)
      ((volume.restrict ((p.I)ᶜ)).prod volume) := by
    rw [← hrestrict1]; exact habs.integrableOn
  have hiter1 : ∫ q in S₁, majK2 cϱ p ν q
      = ∫ τ in (p.I)ᶜ, ∫ τ', majK2 cϱ p ν (τ, τ') := by
    rw [show (∫ q in S₁, majK2 cϱ p ν q)
        = ∫ q, majK2 cϱ p ν q ∂((volume : Measure (ℝ × ℝ)).restrict S₁) from rfl,
      hrestrict1, integral_prod _ hint1]
  have hprod_bound : ∀ τ τ' : ℝ, majK2 cϱ p ν (τ, τ')
      ≤ ∑ k ∈ Finset.range p.d, (p.L ^ 2 * psiA cϱ p (τ - p.tau k) * |ν τ|)
          * (psiA cϱ p (τ' - p.tau k) * |ν τ'|) := by
    intro τ τ'
    refine le_of_eq ?_
    simp only [majK2]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hterm_nn : ∀ (τ : ℝ) (k : ℕ), 0 ≤ p.L ^ 2 * psiA cϱ p (τ - p.tau k) * |ν τ| :=
    fun τ k => mul_nonneg (mul_nonneg (by positivity) (hψnn τ k)) (abs_nonneg _)
  have hmaj_int : ∀ τ : ℝ, Integrable (fun τ' : ℝ =>
      ∑ k ∈ Finset.range p.d, (p.L ^ 2 * psiA cϱ p (τ - p.tau k) * |ν τ|)
        * (psiA cϱ p (τ' - p.tau k) * |ν τ'|)) :=
    fun τ => integrable_finsetSum _ (fun k hk => (hwk k hk).const_mul _)
  have hinner1 : ∀ τ : ℝ, (∫ τ', majK2 cϱ p ν (τ, τ'))
      ≤ p.L ^ 2 * M1 * ((∑ k ∈ Finset.range p.d, psiA cϱ p (τ - p.tau k)) * |ν τ|) := by
    intro τ
    have h1 : (∫ τ', majK2 cϱ p ν (τ, τ')) ≤ ∫ τ', ∑ k ∈ Finset.range p.d,
        (p.L ^ 2 * psiA cϱ p (τ - p.tau k) * |ν τ|)
          * (psiA cϱ p (τ' - p.tau k) * |ν τ'|) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun τ' => hMnn (τ, τ'))
        (hmaj_int τ) (Filter.Eventually.of_forall fun τ' => hprod_bound τ τ')
    refine h1.trans ?_
    rw [integral_finsetSum _ (fun k hk => (hwk k hk).const_mul _)]
    have h2 : ∀ k ∈ Finset.range p.d,
        (∫ τ', (p.L ^ 2 * psiA cϱ p (τ - p.tau k) * |ν τ|)
          * (psiA cϱ p (τ' - p.tau k) * |ν τ'|))
        ≤ (p.L ^ 2 * psiA cϱ p (τ - p.tau k) * |ν τ|) * M1 := by
      intro k hk
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hN1 _ (htau k hk)) (hterm_nn τ k)
    refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have houter1 : ∫ q in S₁, majK2 cϱ p ν q
      ≤ p.L ^ 2 * M1 * M2 := by
    rw [hiter1]
    have h1 : ∫ τ in (p.I)ᶜ, (∫ τ', majK2 cϱ p ν (τ, τ'))
        ≤ ∫ τ in (p.I)ᶜ, p.L ^ 2 * M1
            * ((∑ k ∈ Finset.range p.d, psiA cϱ p (τ - p.tau k)) * |ν τ|) :=
      integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun τ => integral_nonneg fun τ' => hMnn (τ, τ'))
        (hsum_int.integrableOn.const_mul _)
        (Filter.Eventually.of_forall fun τ => hinner1 τ)
    refine h1.trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hN2 (mul_nonneg (by positivity : (0:ℝ) ≤ p.L ^ 2) hM1nn)
  -- Step D: S₂ is the swap image of S₁ and the majorant is swap-symmetric
  have houter2 : ∫ q in S₂, majK2 cϱ p ν q ≤ p.L ^ 2 * M1 * M2 := by
    have hsymm : ∀ q : ℝ × ℝ, majK2 cϱ p ν (Prod.swap q) = majK2 cϱ p ν q := by
      intro q
      simp only [majK2, Prod.fst_swap, Prod.snd_swap]
      rw [mul_comm |ν q.2|]
      congr 2
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hpre : Prod.swap ⁻¹' S₁ = S₂ := by
      ext ⟨a, b⟩; simp [hS₁, hS₂]
    have hmp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
      have h := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
      rwa [← Measure.volume_eq_prod] at h
    have hme : MeasurableEmbedding (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
      (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding
    have key := hmp.setIntegral_preimage_emb hme (majK2 cϱ p ν) S₁
    rw [hpre] at key
    simp only [hsymm] at key
    rw [key]
    exact houter1
  -- combine and fold constants
  have htotal : ∫ q in (sqI p)ᶜ, majK2 cϱ p ν q ≤ 2 * (p.L ^ 2 * M1
      * M2) := by
    have := hB.trans (add_le_add houter1 houter2)
    linarith
  exact htotal
