-- Prove2me | solution 1 for PositivityTheory.Xgp.W.exists_local_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:57:41.044217+00:00
-- url     : https://prove2.me/submissions/bb703323-386d-472e-9c94-149a9dbede3c

import Mathlib
import Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
import Definitions.hex_1b.hex_fe.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorUpdateColLin
import Theorems.hex_0f.hex_34.Thm_PositivityTheory_Xgp_W_minor_self_of_lower
import Theorems.hex_e9.hex_5b.Thm_PositivityTheory_Xgp_W_exists_rows
import Theorems.hex_63.hex_b7.Thm_PositivityTheory_Xgp_W_exists_step_of_lt
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_38.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_det_mem
import Theorems.hex_ba.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_minorIJ_mem
import Theorems.hex_b9.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_exists_upper
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_71.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minorIJ_mul
import Theorems.hex_66.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minors_main
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_e4.hex_c4.Thm_GlobalTheory_T_block_diag_valuation_normalization
import Theorems.hex_f5.hex_f8.Thm_PositivityTheory_Xgp_W_HasVal_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {N j : ℕ}
namespace PositivityTheory.Xgp.W
theorem _root_.solution {L : Type} [Field L] (O : Subring L) [IsLocalRing O] (hj : j ≤ N)
    (h : Matrix (Fin N) (Fin N) L) (hb : IsBlockDiag j h) (hd : h.det ≠ 0)
    (hP : ∀ i, IsProperStep N j i → ∃ η : L, η ≠ 0 ∧ (∀ I, η * minorIJ h I (stepCols N j i) ∈ O) ∧
      ∃ I, η * minorIJ h I (stepCols N j i) ≠ 0 ∧ (η * minorIJ h I (stepCols N j i))⁻¹ ∈ O) :
    ∃ b : Matrix (Fin N) (Fin N) L, IsBlockDiag j b ∧ b.BlockTriangular id ∧ (∀ a, b a a ≠ 0) ∧
      (∀ a c, (h * b) a c ∈ O) ∧ ∀ a c, (h * b)⁻¹ a c ∈ O := by
  obtain ⟨V, hV⟩ := (LocalSubring.mk O).exists_le_valuationSubring
  obtain ⟨hOV, hloc⟩ := hV
  have hOV' : ∀ s ∈ O, s ∈ V := fun s hs => hOV hs
  have dom : ∀ s ∈ O, s ≠ 0 → s⁻¹ ∈ V → s⁻¹ ∈ O := fun s hs h0 hi => by
    have hu : IsUnit (Subring.inclusion hOV ⟨s, hs⟩) :=
      IsUnit.of_mul_eq_one ⟨s⁻¹, hi⟩ (Subtype.ext (mul_inv_cancel₀ h0))
    obtain ⟨t, ht⟩ := (hloc.1 _ hu).exists_right_inv
    have ht' : s * (t : L) = 1 := congrArg Subtype.val ht
    rw [inv_eq_of_mul_eq_one_right ht']
    exact t.2
  obtain ⟨b₀, hb₀, hb₀t, hb₀d, hmem, hdet, hinv⟩ := GlobalTheory.T.block_diag_valuation_normalization L V N j h hb hd
  let Hv : Matrix (Fin N) (Fin N) V := Matrix.of fun a c => ⟨(h * b₀) a c, hmem a c⟩
  have hHv : Hv.map V.subtype = h * b₀ := by ext a c; rfl
  have hHvb : IsBlockDiag j Hv := fun a c e => Subtype.ext ((hb.mul hb₀) a c e)
  have hunit : IsUnit Hv.det := by
    have hdetc : ((Hv.det : V) : L) = (h * b₀).det := by
      have := RingHom.map_det V.subtype Hv
      rw [RingHom.mapMatrix_apply, hHv] at this
      exact this
    refine IsUnit.of_mul_eq_one (⟨_, hinv⟩ : V) (Subtype.ext ?_)
    change ((Hv.det : V) : L) * _ = 1
    rw [hdetc, mul_inv_cancel₀ hdet]
  obtain ⟨ρ, hρ, hρd⟩ := exists_rows (Hv.map (IsLocalRing.residue V)) (hHvb.map _) (by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (hunit.map _).ne_zero)
  obtain ⟨B, hB, hBt, hlo⟩ := IsBlockDiag.exists_upper (j := j) (G := Hv.submatrix ρ id)
    (fun a c e => hHvb _ _ fun e' => e ((hρ a).symm.trans e')) fun c => by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det]
      exact hρd c
  let B' := B.map V.subtype
  let E : Matrix (Fin N) (Fin N) L := (1 : Matrix (Fin N) (Fin N) L).submatrix ρ id
  have hE : ∀ A : Matrix (Fin N) (Fin N) L, E * A = A.submatrix ρ id := fun A => by
    rw [show E * A = (1 * A).submatrix ρ id from by ext; rfl, one_mul]
  have hEO : ∀ a c, E a c ∈ O := fun a c => by
    show (1 : Matrix (Fin N) (Fin N) L) (ρ a) c ∈ O
    rw [Matrix.one_apply]; split_ifs
    exacts [O.one_mem, O.zero_mem]
  let H := h * (b₀ * B')
  have hHV : H = (Hv * B).map V.subtype := by rw [Matrix.map_mul, hHv, Matrix.mul_assoc]
  have hLo : IsLowerUni (E * H) := by
    have := hlo.map V.subtype
    rw [hE, hHV]
    exact this
  have hdEH : E.det * H.det = 1 := by rw [← det_mul, hLo.det]
  have hbb : IsBlockDiag j (b₀ * B') := hb₀.mul (hB.map _)
  have hbt : (b₀ * B').BlockTriangular id := hb₀t.mul (hBt.map _)
  have hbd : ∀ a, (b₀ * B') a a ≠ 0 := fun a h0 => by
    have h2 : ∏ i, (b₀ * B') i i = 0 := Finset.prod_eq_zero (Finset.mem_univ a) h0
    rw [det_mul, det_of_upperTriangular hbt, h2, mul_zero, mul_zero] at hdEH
    exact zero_ne_one hdEH
  have hEb : IsBlockDiag j E := fun a c e => isBlockDiag_one _ _ fun e' => e ((hρ a).symm.trans e')
  have hLoO : ∀ r c, (E * H) r c ∈ O := by
    intro r c
    rcases lt_trichotomy r c with e | e | e
    · rw [hLo.2 _ _ e]; exact O.zero_mem
    · rw [e, hLo.1]; exact O.one_mem
    by_cases hs : ((r : ℕ) < N - j ↔ (c : ℕ) < N - j)
    swap
    · rw [(hEb.mul (hb.mul hbb)) r c hs]; exact O.zero_mem
    obtain ⟨i, hi, hc, hmax⟩ := exists_step_of_lt hj e hs
    obtain ⟨η, hη, hO, I₀, hI₀, hI₀'⟩ := hP i hi
    set S := stepCols N j i
    let θ : L := (∏ c ∈ S, (b₀ * B') c c) / η
    have hθ : ∀ I, minorIJ H I S = θ * (η * minorIJ h I S) := fun I => by
      rw [(minors_main L N j i hj).2.2.1 h _ I hbb hbt]
      simp only [θ, S]
      field_simp
    have hA : ∀ A : Matrix (Fin N) (Fin N) L, (∀ a c, A a c ∈ O) → ∃ o ∈ O, minorIJ (A * H) S S = θ * o :=
      fun A hA => ⟨∑ I, minorIJ A S I * (η * minorIJ h I S),
        sum_mem fun I _ => O.mul_mem (CPts.minorIJ_mem O hA _ _) (hO I), by
          rw [minorIJ_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun I _ => by rw [hθ]; ring⟩
    have hθV : θ ∈ V := by
      have h1 : minorIJ H I₀ S ∈ V.toSubring := CPts.minorIJ_mem _ (fun a c => by rw [hHV]; exact ((Hv * B) a c).2) _ _
      rw [show θ = minorIJ H I₀ S * (η * minorIJ h I₀ S)⁻¹ by rw [hθ, mul_inv_cancel_right₀ hI₀]]
      exact V.mul_mem _ _ h1 (hOV' _ hI₀')
    have hθO : θ ∈ O := by
      obtain ⟨o, ho, e1⟩ := hA E hEO
      rw [minor_self_of_lower _ _ fun a _ c _ l => hLo.2 _ _ l, Finset.prod_eq_one fun c _ => hLo.1 c] at e1
      have e2 : o⁻¹ = θ := inv_eq_of_mul_eq_one_left e1.symm
      rw [← e2] at hθV ⊢
      exact dom o ho (right_ne_zero_of_mul_eq_one e1.symm) hθV
    obtain ⟨o, ho, e1⟩ := hA (E.updateRow c (E r)) fun a c' => by
      rw [updateRow_apply]; split_ifs <;> exact hEO _ _
    have e3 : E.updateRow c (E r) * H = (E * H).updateRow c ((E * H) r) := by
      ext a c'
      by_cases e : a = c
      · subst e; simp [Matrix.mul_apply]
      · simp [Matrix.mul_apply, updateRow_ne e]
    rw [e3, minor_self_of_lower _ _ fun a ha c' hc' l => by
      rw [updateRow_ne (fun e : a = c => absurd (hmax c' hc') (not_le.2 (e ▸ l))), hLo.2 _ _ l],
      Finset.prod_eq_single c (fun a _ ha => by rw [updateRow_ne ha, hLo.1]) (fun h => absurd hc h),
      updateRow_self] at e1
    rw [e1]
    exact O.mul_mem hθO ho
  have invO : ∀ A : Matrix (Fin N) (Fin N) L, (∀ a c, A a c ∈ O) → A.det⁻¹ ∈ O → ∀ a c, A⁻¹ a c ∈ O := by
    intro A hA hdA a c
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
    refine O.mul_mem hdA (CPts.det_mem O fun x y => ?_)
    rw [updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]; split_ifs
      exacts [O.one_mem, O.zero_mem]
    · exact hA _ _
  have hEd : E.det ≠ 0 := left_ne_zero_of_mul_eq_one hdEH
  have hEi : E.det⁻¹ ∈ O := dom _ (CPts.det_mem O hEO) hEd (by
    rw [inv_eq_of_mul_eq_one_right hdEH]
    exact CPts.det_mem V.toSubring fun a c => by rw [hHV]; exact ((Hv * B) a c).2)
  have hHO : ∀ a c, H a c ∈ O := fun a c => by
    rw [← Matrix.nonsing_inv_mul_cancel_left E H hEd.isUnit, Matrix.mul_apply]
    exact sum_mem fun x _ => O.mul_mem (invO E hEO hEi _ _) (hLoO _ _)
  refine ⟨b₀ * B', hbb, hbt, hbd, hHO, invO H hHO ?_⟩
  rw [inv_eq_of_mul_eq_one_left hdEH]
  exact CPts.det_mem O hEO
end PositivityTheory.Xgp.W
