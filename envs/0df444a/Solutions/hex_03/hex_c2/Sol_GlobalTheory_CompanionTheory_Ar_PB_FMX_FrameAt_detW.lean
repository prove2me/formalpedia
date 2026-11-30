-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.detW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:14:22.991918+00:00
-- url     : https://prove2.me/submissions/1396c638-2df8-4ac7-9d96-8acebc143bb4

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_95.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameChangeByUnitMatrix
import Definitions.hex_0a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameMinorValuation
import Theorems.hex_f8.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_twist_prod
import Theorems.hex_6c.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_detFac_eq
import Theorems.hex_58.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_aW_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
open AlgebraicGeometry CategoryTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
variable {Ψ : Type} [Fintype Ψ] {p q : ℕ} {Ω : Type} [Field Ω] {n : Ψ ⊕ Ψ → ℕ}
  {A : ∀ s, Matrix (Fin (n s)) (Fin (rk Ψ p q s)) Ω}
  {K₀ : Type} [Fintype K₀] {J₀ : K₀ → Type} [∀ k, Fintype (J₀ k)] {x₀ : (Σ k, J₀ k) → Ω} {m : Ψ ⊕ Ψ → ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
theorem _root_.solution {R : Subring Ω} {F : FrameD n J₀ Ω p q} (hF : FrameIds A x₀ m F) (hR : BaseGood A x₀ R F) (τ : Ψ) :
    ∃ v : Ω, v ≠ 0 ∧ v ∈ R ∧ v⁻¹ ∈ R ∧
      (wBlock (F.T τ)).det = chartX x₀ F ^ (p * m (.inl τ)) * aW A x₀ F τ * v := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · refine ⟨1, one_ne_zero, R.one_mem, by simpa using R.one_mem, ?_⟩
    simp [aW]
  let r : Ψ × Fin (p + q) := (τ, ⟨p - 1, by omega⟩)
  have hr : (r.2 : ℕ) + 1 = p := by show p - 1 + 1 = p; omega
  have hn : blkF Ψ p q K₀ r = none := if_neg fun e => e.1 hr
  obtain ⟨h0, h1, h2⟩ := hR.2.2 r hn
  refine ⟨F.υ r, h0, h1, h2, ?_⟩
  have h := hF.2.2.2 r hn
  have hw : wtOf m r = p * m (.inl τ) := by
    have a1 : rkW r.2 = p := by unfold rkW; omega
    have a2 : rkO r.2 = 0 := by unfold rkO; omega
    unfold wtOf
    rw [a1, a2, zero_mul, add_zero]
  have ho : (if (r.2 : ℕ) + 1 = p + q then (omBlock (F.T r.1)).det else 1) = 1 := by
    split_ifs with e
    · have hq : q = 0 := by omega
      haveI : IsEmpty (Fin q) := by rw [hq]; infer_instance
      exact Matrix.det_isEmpty
    · rfl
  rw [mul_one, detFac_eq, ho, mul_one, if_pos hr.ge, twist_prod, aW_eq F r hr.ge, dif_neg (fun e => by omega), mul_one,
    hw] at h
  exact h
end GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
