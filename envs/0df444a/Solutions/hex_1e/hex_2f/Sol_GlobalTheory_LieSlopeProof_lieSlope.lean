-- Prove2me | solution 1 for GlobalTheory.LieSlopeProof.lieSlope
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:09:09.068704+00:00
-- url     : https://prove2.me/submissions/80135a8e-1813-403c-b0de-aedd63e84a99

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_87.hex_08.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjInvIff_a2aa89bece1d147f
import Definitions.hex_dc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogHeightBoundFromInequalityStatement
import Definitions.hex_ff.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBaseChangeStatement
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
import Definitions.hex_db.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetSlopeDegreeInequalityStatement
import Definitions.hex_dd.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AverageEmbeddingsFieldExtensionStatement
import Definitions.hex_04.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetBoundLogAverageLeStatement
import Definitions.hex_d1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeBaseChangeLineDegreeStatement
import Definitions.hex_63.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineDegreeLowerBoundStatement
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_59.hex_09.Def_ReciprocityTheory_GeometryOfNumbers_MatrixArithmetic_WeakMatSt
import Definitions.hex_13.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumRangeCastId
import Theorems.hex_44.hex_8a.Thm_GlobalTheory_LieSlopeProof_line_bound
import Theorems.hex_27.hex_bb.Thm_GlobalTheory_T_exists_line_degree_lower_bound
import Theorems.hex_9d.hex_84.Thm_GlobalTheory_T_semi_fibration_lie_lattice_full
import Theorems.hex_a0.hex_b2.Thm_ReciprocityTheory_GeometryOfNumbersTheory_HadamardFrameExtension_deg_bot
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
open GlobalTheory GlobalTheory.LieSlopeProof
theorem solution : GlobalTheory.Published.MatrixLemma → GlobalTheory.Published.AbsoluteSiegel → SecJets4 → LieSlope := by
  intro hM hS hJ g
  choose C hC using line_bound hM hJ
  set C0 : ℝ := ∑ g' ∈ Finset.range (g + 1), |C g'| with hC0
  have hC00 : 0 ≤ C0 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogg : 0 ≤ Real.log g := Real.log_natCast_nonneg _
  set X := C0 + Real.log g / 2 + 1 with hX
  have hX0 : 0 ≤ X := by positivity
  refine ⟨1 + X / Real.log 2, by positivity, ?_⟩
  intro K _ _ F hg h hh
  obtain ⟨hfull, -, hconj, -⟩ := GlobalTheory.T.semi_fibration_lie_lattice_full K F
  refine ⟨hfull, ?_⟩
  intro W hW
  set ℓ := Real.log (2 + max (F.falt h) 0) with hℓ
  have hℓ2 : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) (by linarith [le_max_right (F.falt h) 0])
  rcases Nat.eq_zero_or_pos (latRank K W) with h0 | hpos
  · have hWb : W = ⊥ := by
      have h1 : Submodule.span K (W : Set (Fin F.P₀.g → K)) = ⊥ := Submodule.finrank_eq_zero.1 h0
      rw [eq_bot_iff]
      intro w hw
      have : w ∈ Submodule.span K (W : Set (Fin F.P₀.g → K)) := Submodule.subset_span hw
      rw [h1] at this
      simpa using this
    rw [h0, hWb, HadamardFrameExtension.deg_bot]
    simp
  · obtain ⟨K', _, _, _, h', x, hbc, hx, hdeg⟩ := GlobalTheory.T.exists_line_degree_lower_bound hS K F.P₀.g h F.lieLat W hfull (hconj h hh) hW hpos
    have hig : latRank K W ≤ F.P₀.g := by
      unfold latRank
      exact (Submodule.finrank_le _).trans (by simp)
    have hgpos : 0 < F.P₀.g := lt_of_lt_of_le hpos hig
    have hs := hC F.P₀.g K F rfl hgpos h hh K' h' x hbc hx
    have hCle : C F.P₀.g ≤ C0 := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun g' => |C g'|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hg)))
    have hlogi : Real.log (latRank K W) ≤ Real.log g :=
      Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hig.trans hg)
    have hi : (0 : ℝ) < latRank K W := by exact_mod_cast hpos
    have hA : deg h W / latRank K W ≤ ℓ + X := by rw [hX]; linarith
    have hXℓ : X ≤ X / Real.log 2 * ℓ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]; nlinarith
    rw [div_le_iff₀ hi] at hA
    calc deg h W ≤ (ℓ + X) * latRank K W := hA
      _ ≤ latRank K W * ((1 + X / Real.log 2) * ℓ) := by nlinarith
