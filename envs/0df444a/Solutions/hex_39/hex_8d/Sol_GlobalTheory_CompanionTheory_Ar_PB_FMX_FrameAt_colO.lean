-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.colO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:52:31.037331+00:00
-- url     : https://prove2.me/submissions/6c575bdb-1356-428b-8c97-2f4137b2e31b

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_95.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameChangeByUnitMatrix
import Definitions.hex_0a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameMinorValuation
import Theorems.hex_f8.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_twist_prod
import Theorems.hex_07.hex_d7.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_step_col
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_ColFac_rescale
import Theorems.hex_df.hex_e3.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_ColFac_line
import Theorems.hex_6c.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_detFac_eq
import Theorems.hex_58.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_aW_eq
import Theorems.hex_c3.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_chartX_ne
import Theorems.hex_b8.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_zO_ne
import Theorems.hex_93.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_aW_ne
import Theorems.hex_8f.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_xv_line
import Theorems.hex_03.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_detW
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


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
theorem _root_.solution {R : Subring Ω} {F : FrameD n J₀ Ω p q} (hF : FrameIds A x₀ m F) (hR : BaseGood A x₀ R F) (τ : Ψ)
    (hq : 0 < q) : ColFac R (A (.inr τ) * (F.T τ).submatrix (posOf p q (.inr τ)) (posOf p q (.inr τ)))
      (chartX x₀ F ^ m (.inr τ)) := by
  obtain ⟨v, h0, hvR, hvi, e⟩ := detW hF hR τ (m := m)
  let r : Ψ × Fin (p + q) := (τ, ⟨p, by omega⟩)
  have hw : wtOf m r = p * m (.inl τ) + m (.inr τ) := by
    have a1 : rkW r.2 = p := by show min (p + 1) p = p; omega
    have a2 : rkO r.2 = 1 := by show p + 1 - min (p + 1) p = 1; omega
    unfold wtOf
    rw [a1, a2, one_mul]
  have hle : p ≤ (r.2 : ℕ) + 1 := by show p ≤ p + 1; omega
  have hc : chartX x₀ F ^ (p * m (.inl τ)) * aW A x₀ F τ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (chartX_ne hR)) (aW_ne hR τ)
  by_cases h2 : 2 ≤ q
  · have e2 : ¬ (r.2 : ℕ) + 1 = p + q := by show ¬ p + 1 = p + q; omega
    have hpr : IsProperStep (p + q) p r.2 := ⟨by show p + 1 ≠ p; omega, e2⟩
    have hst : stepOf Ψ p q r = ⟨.inr τ, ⟨0, hq⟩⟩ := by
      unfold stepOf
      rw [dif_neg (by show ¬ p < p; omega)]
      simp [r]
    have h := step_col A x₀ m R F hF hR r (.inr τ) ⟨0, hq⟩ rfl hst hpr
    rw [twist_prod, detFac_eq, if_pos hle, if_neg e2, aW_eq F r hle, dif_neg (fun e => e2 e.2), hw, mul_one, mul_one,
      show r.1 = τ from rfl, e, pow_add] at h
    refine ColFac.rescale hc h0 hvR hvi ?_
    convert h using 1
    ring
  · have hq1 : q = 1 := by omega
    have e2 : (r.2 : ℕ) + 1 = p + q := by show p + 1 = p + q; omega
    have hn : blkF Ψ p q K₀ r = none := if_neg fun e => e.2 e2
    obtain ⟨u0, uR, ui⟩ := hR.2.2 r hn
    have h := hF.2.2.2 r hn
    rw [mul_one, detFac_eq, if_pos hle, if_pos e2, twist_prod, aW_eq F r hle, dif_pos ⟨hq, e2⟩, hw,
      show r.1 = τ from rfl, e, pow_add] at h
    let t : StepIx Ψ p q := ⟨.inr τ, ⟨q - 1, by show q - 1 < q; omega⟩⟩
    have ht : (t.2 : ℕ) = 0 := by show q - 1 = 0; omega
    let a : Fin ((t.2 : ℕ) + 1) := ⟨0, by omega⟩
    let J : Fin ((t.2 : ℕ) + 1) → Fin (n (.inr τ)) := F.c (fullO τ hq)
    have hz : ∀ i : Fin ((t.2 : ℕ) + 1) → Fin (n (.inr τ)),
        xb A x₀ ⟨fullO τ hq, i⟩ = A (.inr τ) (i a) ⟨0, hq⟩ := fun i => xv_line t ht i a
    refine ColFac.line hq1 (A (.inr τ)) _ ⟨0, hq⟩ (J a) ?_ ?_
      (mul_ne_zero u0 (inv_ne_zero h0)) (R.mul_mem uR hvi) ?_ ?_
    · exact fun e0 => zO_ne hR τ hq ((hz J).trans e0)
    · intro j
      have := (hR.1 (fullO τ hq)).2 (fun _ => j)
      rwa [hz (fun _ => j), show xb A x₀ ⟨fullO τ hq, F.c (fullO τ hq)⟩ = A (.inr τ) (J a) ⟨0, hq⟩ from hz J] at this
    · rw [mul_inv, inv_inv]
      exact R.mul_mem ui hvR
    · have hd : (omBlock (F.T τ)).det = omBlock (F.T τ) ⟨0, hq⟩ ⟨0, hq⟩ :=
        Matrix.det_eq_elem_of_card_eq_one (by simp [hq1]) _
      have hzz : A (.inr τ) (J a) ⟨0, hq⟩ = zO A x₀ F τ hq := (hz J).symm
      show omBlock (F.T τ) ⟨0, hq⟩ ⟨0, hq⟩ * A (.inr τ) (J a) ⟨0, hq⟩ = _
      rw [← hd, hzz]
      have hzn := zO_ne hR τ hq
      have h' : v * (omBlock (F.T τ)).det =
          chartX x₀ F ^ m (.inr τ) * (zO A x₀ F τ hq)⁻¹ * F.υ r :=
        mul_left_cancel₀ hc (by linear_combination h)
      field_simp
      field_simp at h'
      linear_combination h'
end GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
