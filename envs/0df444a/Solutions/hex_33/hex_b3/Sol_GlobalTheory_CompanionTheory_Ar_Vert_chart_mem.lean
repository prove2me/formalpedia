-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Vert.chart_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:39:47.197822+00:00
-- url     : https://prove2.me/submissions/fd333f54-e0a2-4da5-b74a-cd974d65dacf

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsVerticalBound
import Theorems.hex_49.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_Vert_mem_of_denominators
import Theorems.hex_02.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_Vert_natCast_notMem
import Theorems.hex_f0.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_Vert_exists_ratio

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Vert
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Vert
theorem _root_.solution (y : (Σ k, ι k) → Ω) (hS : IsMultiHomogIdeal (mCoordIdeal y)) [CharZero Ω] {a : K → ℤ} {u : Ω}
    (hu : u ≠ 0) (H : GenUnit y a u) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) :
    u * (∏ k, y ⟨k, c k⟩ ^ (-(a k))) ∈ satQ (chartRingZ y c).toSubring ∧
      (u * ∏ k, y ⟨k, c k⟩ ^ (-(a k)))⁻¹ ∈ satQ (chartRingZ y c).toSubring := by
  set S := (chartRingZ y c).toSubring with hSdef
  set t := u * ∏ k, y ⟨k, c k⟩ ^ (-(a k)) with ht
  have hx : ∀ p : Σ k, ι k, y p / y ⟨p.1, c p.1⟩ ∈ satQ S := fun p =>
    ⟨1, one_pos, by
      have h : y p / y ⟨p.1, c p.1⟩ ∈ chartRingZ y c := Algebra.subset_adjoin ⟨p, rfl⟩
      simpa [hSdef] using h⟩
  have key : ∀ M : Ideal (satQ S), M.IsMaximal → ∃ b e : satQ S, b ∉ M ∧ e ∉ M ∧ (e : Ω) = t * b := by
    intro M hM
    letI := Ideal.Quotient.field M
    haveI : CharZero (satQ S ⧸ M) := charZero_of_inj_zero fun n hn => by
      by_contra h0
      apply natCast_notMem S M hM n h0
      have h1 : Ideal.Quotient.mk M (n : satQ S) = 0 := by
        rw [map_natCast]
        exact hn
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    obtain ⟨b, e, hb, he, hbe⟩ := exists_ratio y hS H c hc hx (satQ S ⧸ M) (Ideal.Quotient.mk M)
    exact ⟨b, e, fun h => hb (Ideal.Quotient.eq_zero_iff_mem.mpr h),
      fun h => he (Ideal.Quotient.eq_zero_iff_mem.mpr h), hbe⟩
  have ht0 : t ≠ 0 := mul_ne_zero hu (Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hc k))
  constructor
  · refine mem_of_denominators _ _ fun M hM => ?_
    obtain ⟨b, e, hb, -, hbe⟩ := key M hM
    refine ⟨b, hb, ?_⟩
    rw [mul_comm, ← hbe]
    exact e.2
  · refine mem_of_denominators _ _ fun M hM => ?_
    obtain ⟨b, e, -, he, hbe⟩ := key M hM
    refine ⟨e, he, ?_⟩
    rw [hbe, mul_comm t, mul_assoc, mul_inv_cancel₀ ht0, mul_one]
    exact b.2
end GlobalTheory.CompanionTheory.Ar.Vert
