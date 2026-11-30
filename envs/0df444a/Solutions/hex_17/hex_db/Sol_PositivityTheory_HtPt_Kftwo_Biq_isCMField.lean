-- Prove2me | solution 1 for PositivityTheory.HtPt.Kftwo.Biq.isCMField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:28:07.724749+00:00
-- url     : https://prove2.me/submissions/d491a3c9-3e25-4725-a5ad-b0d48326c27b

import Mathlib
import Definitions.hex_26.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoHostA
import Theorems.hex_c2.hex_d0.Thm_PositivityTheory_HtPt_Kftwo_Biq_numberField
import Theorems.hex_e1.hex_94.Thm_PositivityTheory_HtPt_Kftwo_Biq_conj_i
import Theorems.hex_f8.hex_a5.Thm_PositivityTheory_HtPt_Kftwo_Biq_conj_eq
import Theorems.hex_87.hex_8c.Thm_PositivityTheory_HtPt_Kftwo_Biq_mem_real
import Theorems.hex_a7.hex_b4.Thm_PositivityTheory_HtPt_Kftwo_Biq_i_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Kftwo
open PositivityTheory.HtPt.Kftwo.Biq
variable {F : Type} [Field F] [CharZero F] {m : ℕ} (B : Biq F m)
include B
namespace PositivityTheory.HtPt.Kftwo.Biq
theorem _root_.solution (hm : 0 < m) : IsCMField F := by
  have := B.numberField
  have hT : IsTotallyComplex F := ⟨fun v => by
    rw [← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_iff]
    intro h
    have h1 := RingHom.congr_fun h B.i
    rw [ComplexEmbedding.conjugate_coe_eq, B.conj_i] at h1
    exact B.i_ne_zero (v.embedding.injective (by rw [map_zero]; linear_combination (-1 / 2 : ℂ) * h1))⟩
  have hc : ∀ x, B.σ (B.τ (B.σ (B.τ x))) = x := fun x => by
    obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := inferInstance
    apply φ.injective
    rw [B.conj_eq hm, B.conj_eq hm, Complex.conj_conj]
  have hli : LinearIndependent (maximalRealSubfield F) ![(1 : F), B.i] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := inferInstance
    have h0 : (s : F) + t * B.i = 0 := by simpa [Subfield.smul_def] using h
    have h1 := congrArg φ h0
    have h2 := congrArg (starRingEnd ℂ) h1
    have hs := (mem_maximalRealSubfield_iff _).1 s.2 φ
    have ht := (mem_maximalRealSubfield_iff _).1 t.2 φ
    rw [RCLike.star_def] at hs ht
    simp only [map_add, map_mul, map_zero, hs, ht, B.conj_i] at h1 h2
    have e1 : (s : F) = 0 := φ.injective (by rw [map_zero]; linear_combination (1 / 2 : ℂ) * (h1 + h2))
    rw [e1, zero_add] at h0
    exact ⟨Subtype.ext e1, Subtype.ext ((mul_eq_zero.1 h0).resolve_right B.i_ne_zero)⟩
  have hsp : ⊤ ≤ Submodule.span (maximalRealSubfield F) (Set.range ![(1 : F), B.i]) := fun x _ => by
    rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair]
    refine ⟨⟨(x + B.σ (B.τ x)) / 2, B.mem_real hm ?_⟩, ⟨(B.σ (B.τ x) - x) * B.i / 2, B.mem_real hm ?_⟩, ?_⟩
    · simp only [map_div₀, map_add, map_ofNat, hc]; ring
    · simp only [map_div₀, map_sub, map_mul, map_ofNat, hc, B.τi, B.σi]; ring
    · simp only [Subfield.smul_def, smul_eq_mul]
      linear_combination ((B.σ (B.τ x) - x) / 2) * B.i_sq
  have : Algebra.IsQuadraticExtension (maximalRealSubfield F) F :=
    { finrank_eq_two' := by simpa using Module.finrank_eq_card_basis (Module.Basis.mk hli hsp) }
  exact {}
end PositivityTheory.HtPt.Kftwo.Biq
