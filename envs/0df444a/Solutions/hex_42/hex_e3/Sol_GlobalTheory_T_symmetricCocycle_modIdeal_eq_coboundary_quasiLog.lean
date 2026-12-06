-- Prove2me | solution 1 for GlobalTheory.T.symmetricCocycle_modIdeal_eq_coboundary_quasiLog
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:37:48.210796+00:00
-- url     : https://prove2.me/submissions/50834944-8b20-4817-8d9a-3d252ed28f2e

import Mathlib
import Definitions.hex_7c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricCocycleModIdealEqCoboundaryQuasiLog
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_b7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricCocycleModIdealEqCoboundaryQuasiLogStatement
import Theorems.hex_4b.hex_76.Thm_GlobalTheory_CocLift_formalGroupLawCoboundaryTwo_smul
import Theorems.hex_7a.hex_bd.Thm_GlobalTheory_CocLift_map_formalGroupLawCoboundaryTwo
import Theorems.hex_d1.hex_52.Thm_GlobalTheory_CocLift_map_swap
import Theorems.hex_01.hex_de.Thm_GlobalTheory_CocLift_swap_smul
import Theorems.hex_cf.hex_67.Thm_GlobalTheory_SymCob_degree_mono
import Theorems.hex_98.hex_4a.Thm_GlobalTheory_SymCob_degree_sumElim
import Theorems.hex_91.hex_d3.Thm_GlobalTheory_SymCob_din_sub
import Theorems.hex_e5.hex_15.Thm_GlobalTheory_SymCob_inL_eq
import Theorems.hex_ef.hex_df.Thm_GlobalTheory_SymCob_inR_eq
import Theorems.hex_27.hex_83.Thm_GlobalTheory_SymCob_in_iff
import Theorems.hex_f4.hex_28.Thm_GlobalTheory_SymCob_in_sub
import Theorems.hex_69.hex_2c.Thm_GlobalTheory_SymCob_mem_NS
import Theorems.hex_83.hex_e5.Thm_GlobalTheory_SymCob_prod_choose_pred
import Theorems.hex_42.hex_6c.Thm_GlobalTheory_SymCob_up_const
import Theorems.hex_9f.hex_7a.Thm_GlobalTheory_T_cob2_cob1_eq_zero_of_isLaw
import Theorems.hex_62.hex_e6.Thm_GlobalTheory_T_coboundary_degree_part_cocycle_mod_ideal
import Theorems.hex_13.hex_64.Thm_GlobalTheory_T_coeff_cob1_homog_lift_binomial
import Theorems.hex_51.hex_c0.Thm_GlobalTheory_T_coeff_edges_mem_of_coboundaryTwo_coeffsInIdeal
import Theorems.hex_4c.hex_44.Thm_GlobalTheory_T_coeff_subst_mapToFractions_mem_submodule
import Theorems.hex_8d.hex_49.Thm_GlobalTheory_T_coeff_sumElim_powerSeriesSwapVariableGroups
import Theorems.hex_a9.hex_b7.Thm_GlobalTheory_T_diffCoeffsInIdeal_subst_of_constantCoeff_zero
import Theorems.hex_52.hex_f1.Thm_GlobalTheory_T_exists_eq_prod_choose_smul_of_choose_relation
import Theorems.hex_e0.hex_c4.Thm_GlobalTheory_T_formalGroupLawCoboundary_swap_sub_rules
import Theorems.hex_6a.hex_0c.Thm_GlobalTheory_T_formalGroupLawCoboundary_symmCocycle_mod
import Theorems.hex_a8.hex_20.Thm_GlobalTheory_T_swapVariableGroups_formalGroupLawCoboundaryOne_comm
import Theorems.hex_96.hex_b3.Thm_P2M_GlobalTheory_SymCob_degree_add__1f359447c4bc
import Theorems.hex_8a.hex_13.Thm_P2M_GlobalTheory_T_coeff_subst_eq_zero_of_degree_lt__9c6a194a806b
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SymCob
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q]
theorem coeff_cob1_low_degree_vanish {d : ℕ} {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B}
    (hμ : ∀ i, constantCoeff (μ i) = 0) (f : MvPowerSeries (Fin d) Q) (M : ℕ)
    (hf : ∀ β : Fin d →₀ ℕ, β.degree < M → coeff β f = 0) (α : Fin d ⊕ Fin d →₀ ℕ)
    (hα : α.degree < M) : coeff α (cob1 (up Q μ) f) = 0 := by
  have h1 := GlobalTheory.T.coeff_subst_eq_zero_of_degree_lt' Q (Fin d) (Fin d ⊕ Fin d) (up Q μ) f M (up_const hμ) hf α hα
  have h2 := GlobalTheory.T.coeff_subst_eq_zero_of_degree_lt' Q (Fin d) (Fin d ⊕ Fin d) (fun i => X (Sum.inl i)) f M
    (fun i => constantCoeff_X _) hf α hα
  have h3 := GlobalTheory.T.coeff_subst_eq_zero_of_degree_lt' Q (Fin d) (Fin d ⊕ Fin d) (fun i => X (Sum.inr i)) f M
    (fun i => constantCoeff_X _) hf α hα
  unfold cob1 inL inR
  rw [map_sub, map_sub, h1, h2, h3, sub_zero, sub_zero]
end GlobalTheory.SymCob
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SymCob
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q]
theorem build {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {θ : B →+* O} (hF : IsFrame p Q θ)
    {d : ℕ} {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B} (hμ : IsLift θ μ) {N J : Ideal B}
    (hNJ : N ≤ J) {m : ℕ} (hm : 2 ≤ m) {c : MvPowerSeries (Fin d ⊕ Fin d) Q}
    (hV : ∀ α, coeff α c ∈ (V p J : Submodule B Q)) (h2 : In N (cob2 (up Q μ) c))
    (hs : In N (swap c - c)) (hlow : ∀ α : Fin d ⊕ Fin d →₀ ℕ, α.degree < m → coeff α c ∈ (NS N : Submodule B Q)) :
    ∃ h : MvPowerSeries (Fin d) Q, (∀ α : Fin d →₀ ℕ, α.degree ≠ m → coeff α h = 0) ∧
      (∀ α, coeff α h ∈ (V p J : Submodule B Q)) ∧ (DIn N c → DIn N h) ∧
      ∀ a e : Fin d →₀ ℕ, a ≠ 0 → e ≠ 0 → (a + e).degree = m →
        coeff (Finsupp.sumElim a e) c - (∏ i, Nat.choose ((a + e) i) (a i) : Q) * coeff (a + e) h ∈
          (NS N : Submodule B Q) := by
  set VJ : Submodule B Q := V p J
  set K : Submodule B VJ := (NS N : Submodule B Q).comap VJ.subtype
  have hK : ∀ x y : VJ, (Submodule.Quotient.mk x : VJ ⧸ K) = Submodule.Quotient.mk y ↔
      (x : Q) - y ∈ (NS N : Submodule B Q) := by
    intro x y; rw [Submodule.Quotient.eq]; rfl
  have hns : ∀ (k : ℕ) (x : VJ), k • (Submodule.Quotient.mk x : VJ ⧸ K) = Submodule.Quotient.mk (k • x) :=
    fun k x => (map_nsmul K.mkQ k x).symm
  have hcoe : ∀ (k : ℕ) (x : VJ), ((k • x : VJ) : Q) = (k : Q) * x := by
    intro k x; rw [Submodule.coe_smul_of_tower, nsmul_eq_mul]
  have hdiv : ∀ x : VJ ⧸ K, ∃ x', p • x' = x := by
    intro x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective K x
    obtain ⟨k, b, hb, e⟩ := v.2
    have hp := hF.unit_p
    refine ⟨Submodule.Quotient.mk ⟨(hp.unit⁻¹ : Qˣ) * v, k + 1, b, hb, ?_⟩, ?_⟩
    · rw [← e, pow_succ]
      calc (p : Q) ^ k * (p : Q) * ((hp.unit⁻¹ : Qˣ) * v)
          = (p : Q) ^ k * (((p : Q) * (hp.unit⁻¹ : Qˣ)) * v) := by ring
        _ = (p : Q) ^ k * v := by rw [show (p : Q) * (hp.unit⁻¹ : Qˣ) = 1 from hp.mul_val_inv, one_mul]
    · rw [hns]; congr 1; apply Subtype.ext; rw [hcoe]
      show (p : Q) * ((hp.unit⁻¹ : Qˣ) * v) = v
      rw [← mul_assoc, hp.mul_val_inv, one_mul]
  have hbij : ∀ n : ℕ, Nat.Coprime n p → Function.Bijective fun x : VJ ⧸ K => n • x := by
    intro n hn
    have hu := hF.unit_coprime n hn
    refine Function.bijective_iff_has_inverse.2 ⟨fun x => (hu.unit⁻¹ : Bˣ) • x, ?_, ?_⟩
    · intro x
      show (hu.unit⁻¹ : Bˣ) • (n • x) = x
      rw [← Nat.cast_smul_eq_nsmul B, Units.smul_def, smul_smul]
      rw [show ((hu.unit⁻¹ : Bˣ) : B) * (n : B) = 1 from hu.val_inv_mul, one_smul]
    · intro x
      show n • ((hu.unit⁻¹ : Bˣ) • x) = x
      rw [← Nat.cast_smul_eq_nsmul B, Units.smul_def, smul_smul]
      rw [show (n : B) * ((hu.unit⁻¹ : Bˣ) : B) = 1 from hu.mul_val_inv, one_smul]
  have hlow' : ∀ α : Fin d ⊕ Fin d →₀ ℕ, α.degree < m → ∃ b ∈ N, coeff α c = algebraMap B Q b := by
    intro α hα; exact mem_NS.1 (hlow α hα)
  have hrel := GlobalTheory.T.coboundary_degree_part_cocycle_mod_ideal B O Q θ d μ hμ N m c hlow' h2
  have key : ∀ n : Fin d →₀ ℕ, ∃ q : VJ, n.degree = m → ∀ a, a ≤ n → a ≠ 0 → a ≠ n →
      coeff (Finsupp.sumElim a (n - a)) c - (∏ i, Nat.choose (n i) (a i) : Q) * q ∈ (NS N : Submodule B Q) := by
    intro n
    by_cases hn : n.degree = m
    swap
    · exact ⟨0, fun h => absurd h hn⟩
    let cn : (Fin d →₀ ℕ) → VJ ⧸ K := fun a =>
      Submodule.Quotient.mk ⟨coeff (Finsupp.sumElim a (n - a)) c, hV _⟩
    have hsym : ∀ a, a ≤ n → cn a = cn (n - a) := by
      intro a ha
      show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      rw [hK]
      simp only [tsub_tsub_cancel_of_le ha]
      have := (in_iff.1 hs) (Finsupp.sumElim (n - a) a)
      rwa [map_sub, GlobalTheory.T.coeff_sumElim_powerSeriesSwapVariableGroups] at this
    have hr : ∀ a b, a ≠ 0 → b ≠ 0 → a + b ≤ n → a + b ≠ n →
        (∏ i, Nat.choose ((a + b : Fin d →₀ ℕ) i) (a i)) • cn (a + b) =
          (∏ i, Nat.choose ((n - a : Fin d →₀ ℕ) i) (b i)) • cn a := by
      intro a b ha hb hab hab'
      simp only [cn, hns]
      rw [hK, hcoe, hcoe]
      obtain ⟨r, hr, e⟩ := hrel n hn a b ha hb hab hab'
      push_cast
      exact mem_NS.2 ⟨r, hr, e⟩
    obtain ⟨g, hg⟩ := GlobalTheory.T.exists_eq_prod_choose_smul_of_choose_relation p (VJ ⧸ K) hdiv hbij d n cn hsym hr
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective K g
    refine ⟨q, fun _ a ha ha0 han => ?_⟩
    have h1 := hg a ha ha0 han
    simp only [cn, hns] at h1
    rw [hK, hcoe] at h1
    push_cast at h1
    exact h1
  choose qf hqf using key
  let h : MvPowerSeries (Fin d) Q := fun α => if α.degree = m then (qf α : Q) else 0
  have hh : ∀ α, coeff α h = if α.degree = m then (qf α : Q) else 0 := fun α => by
    rw [coeff_apply]
  refine ⟨h, fun α hα => by rw [hh, if_neg hα], fun α => ?_, fun hc => ?_, fun a e ha he hae => ?_⟩
  · rw [hh]; split_ifs
    · exact (qf α).2
    · exact VJ.zero_mem
  · intro α i
    by_cases hα : α.degree = m
    swap
    · exact ⟨0, N.zero_mem, by rw [hh, if_neg hα, mul_zero, map_zero]⟩
    by_cases hi : α i = 0
    · exact ⟨0, N.zero_mem, by rw [hi, Nat.cast_zero, zero_mul, map_zero]⟩
    have hle1 : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.2 (by omega)
    set a := α - Finsupp.single i 1 with ha_def
    have ha : a ≤ α := tsub_le_self
    have ha0 : a ≠ 0 := by
      intro h0
      have h3 := degree_mono (tsub_eq_zero_iff_le.1 h0)
      have h4 : (Finsupp.single i 1 : Fin d →₀ ℕ).degree = 1 := by
        simp [Finsupp.degree_eq_sum, Finsupp.single_apply]
      omega
    have han : a ≠ α := by
      intro h0
      have := congrArg (fun f : Fin d →₀ ℕ => f i) h0
      simp only [ha_def, Finsupp.tsub_apply, Finsupp.single_eq_same] at this
      omega
    have hq := hqf α hα a ha ha0 han
    rw [tsub_tsub_cancel_of_le hle1] at hq
    have hprod : (∏ j, Nat.choose (α j) (a j) : Q) = (α i : Q) := by
      rw [← Nat.cast_prod, prod_choose_pred α i hi]
    rw [hprod] at hq
    obtain ⟨b, hb, eb⟩ := hc (Finsupp.sumElim a (Finsupp.single i 1)) (Sum.inr i)
    simp only [Finsupp.sumElim_inr, Finsupp.single_eq_same, Nat.cast_one, one_mul] at eb
    have hmem : (α i : Q) * coeff α h ∈ (NS N : Submodule B Q) := by
      have e2 : (α i : Q) * coeff α h = coeff (Finsupp.sumElim a (Finsupp.single i 1)) c -
          (coeff (Finsupp.sumElim a (Finsupp.single i 1)) c - (α i : Q) * (qf α : Q)) := by
        rw [hh, if_pos hα]; ring
      rw [e2]
      exact Submodule.sub_mem _ (mem_NS.2 ⟨b, hb, eb⟩) hq
    obtain ⟨b', hb', e'⟩ := mem_NS.1 hmem
    exact ⟨b', hb', e'⟩
  · have hne : a ≠ a + e := by
      intro h0; exact he (by simpa using h0.symm)
    have hq := hqf (a + e) hae a le_self_add ha hne
    rw [add_tsub_cancel_left] at hq
    rw [hh, if_pos hae]
    exact hq
end GlobalTheory.SymCob
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SymCob
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q]
theorem coeff_cob1_mem_submodule {d : ℕ} {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B}
    (hμ : ∀ i, constantCoeff (μ i) = 0) (S : Submodule B Q) (f : MvPowerSeries (Fin d) Q)
    (hf : ∀ α, coeff α f ∈ S) (α : Fin d ⊕ Fin d →₀ ℕ) : coeff α (cob1 (up Q μ) f) ∈ S := by
  have h1 := GlobalTheory.T.coeff_subst_mapToFractions_mem_submodule B Q (Fin d) (Fin d ⊕ Fin d) S f μ hμ hf α
  have h2 := GlobalTheory.T.coeff_subst_mapToFractions_mem_submodule B Q (Fin d) (Fin d ⊕ Fin d) S f _ (fun i => constantCoeff_X (Sum.inl i)) hf α
  have h3 := GlobalTheory.T.coeff_subst_mapToFractions_mem_submodule B Q (Fin d) (Fin d ⊕ Fin d) S f _ (fun i => constantCoeff_X (Sum.inr i)) hf α
  unfold cob1
  rw [inL_eq (B := B), inR_eq (B := B), map_sub, map_sub]
  exact S.sub_mem (S.sub_mem h1 h2) h3
end GlobalTheory.SymCob
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SymCob
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q]
theorem dIn_cob1_of_isFrame_of_dIn {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {θ : B →+* O} (hF : IsFrame p Q θ)
    {d : ℕ} {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B}
    (hμ : ∀ i, constantCoeff (μ i) = 0) {N : Ideal B} {f : MvPowerSeries (Fin d) Q}
    (hf : DIn N f) : DIn N (cob1 (up Q μ) f) := by
  have h1 := (GlobalTheory.T.diffCoeffsInIdeal_subst_of_constantCoeff_zero p B O Q θ hF (Fin d) (Fin d ⊕ Fin d) N f μ hf hμ).1
  have h2 := (GlobalTheory.T.diffCoeffsInIdeal_subst_of_constantCoeff_zero p B O Q θ hF (Fin d) (Fin d ⊕ Fin d) N f _ hf
    (fun i => constantCoeff_X (Sum.inl i))).1
  have h3 := (GlobalTheory.T.diffCoeffsInIdeal_subst_of_constantCoeff_zero p B O Q θ hF (Fin d) (Fin d ⊕ Fin d) N f _ hf
    (fun i => constantCoeff_X (Sum.inr i))).1
  unfold cob1
  rw [inL_eq (B := B), inR_eq (B := B)]
  exact din_sub (din_sub h1 h2) h3
end GlobalTheory.SymCob
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SymCob
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q]
theorem exists_sumElim {d : ℕ} (α : Fin d ⊕ Fin d →₀ ℕ) : ∃ a e : Fin d →₀ ℕ, α = Finsupp.sumElim a e := by
  obtain ⟨⟨a, e⟩, h⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective α
  exact ⟨a, e, by rw [← h, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply]⟩
end GlobalTheory.SymCob
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SymCob
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q]
theorem maint {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {θ : B →+* O} (hF : IsFrame p Q θ)
    {d : ℕ} {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B} (hμ : IsLift θ μ) {N J : Ideal B}
    {m : ℕ} (hm : m ≠ 0) {c : MvPowerSeries (Fin d ⊕ Fin d) Q} {h : MvPowerSeries (Fin d) Q}
    (hor : IsLaw μ ∨ (DIn N c ∧ DIn N h)) (h0 : constantCoeff c = 0)
    (hV : ∀ α, coeff α c ∈ (V p J : Submodule B Q)) (h2 : In N (cob2 (up Q μ) c))
    (hs : In N (swap c - c)) (hlow : ∀ α : Fin d ⊕ Fin d →₀ ℕ, α.degree < m → coeff α c ∈ (NS N : Submodule B Q))
    (hhom : ∀ α : Fin d →₀ ℕ, α.degree ≠ m → coeff α h = 0) (hhV : ∀ α, coeff α h ∈ (V p J : Submodule B Q))
    (hcong : ∀ a e : Fin d →₀ ℕ, a ≠ 0 → e ≠ 0 → (a + e).degree = m →
      coeff (Finsupp.sumElim a e) c - (∏ i, Nat.choose ((a + e) i) (a i) : Q) * coeff (a + e) h ∈
        (NS N : Submodule B Q)) :
    (IsLaw μ ∨ DIn N (c - cob1 (up Q μ) h)) ∧ constantCoeff (c - cob1 (up Q μ) h) = 0 ∧
      (∀ α, coeff α (c - cob1 (up Q μ) h) ∈ (V p J : Submodule B Q)) ∧
      In N (cob2 (up Q μ) (c - cob1 (up Q μ) h)) ∧
      In N (swap (c - cob1 (up Q μ) h) - (c - cob1 (up Q μ) h)) ∧
      ∀ α : Fin d ⊕ Fin d →₀ ℕ, α.degree < m + 1 → coeff α (c - cob1 (up Q μ) h) ∈ (NS N : Submodule B Q) := by
  have hμQ := up_const (Q := Q) hμ.const
  have hlin := GlobalTheory.T.formalGroupLawCoboundary_swap_sub_rules Q d (up Q μ) hμQ
  have hsw := GlobalTheory.T.swapVariableGroups_formalGroupLawCoboundaryOne_comm B Q d μ hμ.const hμ.comm h
  have hco := GlobalTheory.T.coeff_cob1_homog_lift_binomial B O Q θ d μ hμ m h hm hhom
  have hedge := GlobalTheory.T.coeff_edges_mem_of_coboundaryTwo_coeffsInIdeal B O Q θ d μ hμ N c h0 h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hor with hl | ⟨hc, hh⟩
    · exact Or.inl hl
    · exact Or.inr (din_sub hc (dIn_cob1_of_isFrame_of_dIn hF hμ.const hh))
  · have := hco 0 0 (by simp)
    have hz : Finsupp.sumElim (0 : Fin d →₀ ℕ) (0 : Fin d →₀ ℕ) = 0 := by ext x; cases x <;> simp
    simp only [hz, add_zero, ne_eq, not_true_eq_false, false_and, if_false] at this
    rw [← coeff_zero_eq_constantCoeff_apply, map_sub, this, coeff_zero_eq_constantCoeff_apply, h0, sub_zero]
  · intro α; rw [map_sub]
    exact Submodule.sub_mem _ (hV α) (coeff_cob1_mem_submodule hμ.const _ h hhV α)
  · rw [(hlin c (cob1 (up Q μ) h) 0 0).1]
    rcases hor with hl | ⟨hc, hh⟩
    · rw [GlobalTheory.T.cob2_cob1_eq_zero_of_isLaw B Q d μ hl h, sub_zero]; exact h2
    · have h3 := (GlobalTheory.T.formalGroupLawCoboundary_symmCocycle_mod p B O Q θ hF d μ hμ N h hh).1
      refine in_sub h2 ?_
      intro α
      obtain ⟨b, hb, e⟩ := h3 α
      have hle : RingHom.ker θ * N ≤ N := Ideal.mul_le_inf.trans inf_le_right
      exact ⟨b, hle hb, e⟩
  · rw [(hlin c (cob1 (up Q μ) h) 0 0).2.1, hsw]
    have : swap c - cob1 (up Q μ) h - (c - cob1 (up Q μ) h) = swap c - c := by abel
    rw [this]; exact hs
  · intro α hα
    obtain ⟨a, e, rfl⟩ := exists_sumElim α
    rw [degree_sumElim] at hα
    have hco' := hco a e (by omega)
    rw [map_sub, hco']
    rcases Nat.lt_or_ge (a + e).degree m with hlt | hge
    · have : coeff (a + e) h = 0 := hhom _ (by omega)
      rw [this, mul_zero, ite_self, sub_zero]
      exact hlow _ (by rw [degree_sumElim]; exact hlt)
    · have heq : (a + e).degree = m := by omega
      by_cases hae : a ≠ 0 ∧ e ≠ 0
      · rw [if_pos hae]; exact hcong a e hae.1 hae.2 heq
      · rw [if_neg hae, sub_zero]
        rcases not_and_or.1 hae with ha | he
        · rw [not_not.1 ha]
          obtain ⟨b, hb, eb⟩ := (hedge e).2
          exact mem_NS.2 ⟨b, hb, eb⟩
        · rw [not_not.1 he]
          obtain ⟨b, hb, eb⟩ := (hedge a).1
          exact mem_NS.2 ⟨b, hb, eb⟩
end GlobalTheory.SymCob
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SymCob
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q]
theorem step {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {θ : B →+* O} (hF : IsFrame p Q θ)
    {d : ℕ} {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B} (hμ : IsLift θ μ) {N J : Ideal B}
    (hNJ : N ≤ J) {m : ℕ} (hm : m ≠ 0) {c : MvPowerSeries (Fin d ⊕ Fin d) Q}
    (hc : Inv p μ N J m c) :
    ∃ h : MvPowerSeries (Fin d) Q, (∀ α : Fin d →₀ ℕ, (α.degree < 2 ∨ α.degree ≠ m) → coeff α h = 0) ∧
      (∀ α, coeff α h ∈ (V p J : Submodule B Q)) ∧ Inv p μ N J (m + 1) (c - cob1 (up Q μ) h) := by
  obtain ⟨hor, h0, hV, h2, hs, hlow⟩ := hc
  by_cases hm2 : 2 ≤ m
  · obtain ⟨h, hhom, hhV, hdin, hcong⟩ := build hF hμ hNJ hm2 hV h2 hs hlow
    refine ⟨h, fun α hα => hhom α (by omega), hhV, ?_⟩
    have hor' : IsLaw μ ∨ (DIn N c ∧ DIn N h) := by
      rcases hor with hl | hd
      · exact Or.inl hl
      · exact Or.inr ⟨hd, hdin hd⟩
    exact maint hF hμ hm hor' h0 hV h2 hs hlow hhom hhV hcong
  · refine ⟨0, fun α _ => by simp, fun α => by simp, ?_⟩
    have hor' : IsLaw μ ∨ (DIn N c ∧ DIn N (0 : MvPowerSeries (Fin d) Q)) := by
      rcases hor with hl | hd
      · exact Or.inl hl
      · exact Or.inr ⟨hd, fun α i => ⟨0, N.zero_mem, by simp⟩⟩
    refine maint hF hμ hm hor' h0 hV h2 hs hlow (fun α _ => by simp) (fun α => by simp) ?_
    intro a e ha he hae
    have h1 : a.degree ≠ 0 := fun h => ha ((Finsupp.degree_eq_zero_iff a).1 h)
    have h3 : e.degree ≠ 0 := fun h => he ((Finsupp.degree_eq_zero_iff e).1 h)
    rw [degree_add'] at hae
    omega
end GlobalTheory.SymCob
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory.SymCob
theorem GlobalTheory.symmetric_cocycle_is_coboundary_mod : ∀ (p : ℕ) [Fact p.Prime] (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] (θ : B →+* O), IsFrame p Q θ → ∀ (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B), IsLift θ μ → ∀ (N J : Ideal B), N ≤ J → ∀ c : MvPowerSeries (Fin d ⊕ Fin d) Q, (IsLaw μ ∨ DIn N c) → constantCoeff c = 0 → (∀ α, ∃ k : ℕ, ∃ b ∈ J, (p : Q) ^ k * coeff α c = algebraMap B Q b) → In N (cob2 (up Q μ) c) → In N (swap c - c) → ∃ g : MvPowerSeries (Fin d) Q, constantCoeff g = 0 ∧ lin g = 0 ∧ (∀ α, ∃ k : ℕ, ∃ b ∈ J, (p : Q) ^ k * coeff α g = algebraMap B Q b) ∧ In N (c - cob1 (up Q μ) g) := by
  intro p _ B O Q _ _ _ _ θ hF d μ hμ N J hNJ c hor h0 hVc h2 hs
  have hV : ∀ α, coeff α c ∈ (V p J : Submodule B Q) := hVc
  have step' : ∀ (k : ℕ) (c' : MvPowerSeries (Fin d ⊕ Fin d) Q), ∃ h : MvPowerSeries (Fin d) Q,
      Inv p μ N J (k + 1) c' → (∀ α : Fin d →₀ ℕ, (α.degree < 2 ∨ α.degree ≠ k + 1) → coeff α h = 0) ∧
        (∀ α, coeff α h ∈ (V p J : Submodule B Q)) ∧ Inv p μ N J (k + 1 + 1) (c' - cob1 (up Q μ) h) := by
    intro k c'
    by_cases hP : Inv p μ N J (k + 1) c'
    · obtain ⟨h, h1, h2, h3⟩ := step hF hμ hNJ (Nat.succ_ne_zero k) hP
      exact ⟨h, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hP⟩
  choose H hH using step'
  let s : ℕ → MvPowerSeries (Fin d ⊕ Fin d) Q := fun k =>
    Nat.rec c (fun k sk => sk - cob1 (up Q μ) (H k sk)) k
  have hsS : ∀ k, s (k + 1) = s k - cob1 (up Q μ) (H k (s k)) := fun k => rfl
  have hP : ∀ k, Inv p μ N J (k + 1) (s k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨hor, h0, hV, h2, hs, fun α hα => ?_⟩
      have : α = 0 := (Finsupp.degree_eq_zero_iff α).1 (by omega)
      subst this
      show coeff 0 c ∈ _
      rw [coeff_zero_eq_constantCoeff_apply, h0]; exact Submodule.zero_mem _
    | succ k ih => rw [hsS]; exact (hH k (s k) ih).2.2
  let piece : ℕ → MvPowerSeries (Fin d) Q := fun k => H k (s k)
  have hpz : ∀ k, ∀ α : Fin d →₀ ℕ, (α.degree < 2 ∨ α.degree ≠ k + 1) → coeff α (piece k) = 0 :=
    fun k => (hH k (s k) (hP k)).1
  have hpV : ∀ k α, coeff α (piece k) ∈ (V p J : Submodule B Q) := fun k => (hH k (s k) (hP k)).2.1
  have hμQ := up_const (Q := Q) hμ.const
  have hc0 : cob1 (up Q μ) (0 : MvPowerSeries (Fin d) Q) = 0 := by
    have := formalCoboundary_smul hμQ (0 : Q) (0 : MvPowerSeries (Fin d) Q)
    simpa using this
  let G : ℕ → MvPowerSeries (Fin d) Q := fun k => ∑ j ∈ Finset.range k, piece j
  have hsG : ∀ k, s k = c - cob1 (up Q μ) (G k) := by
    intro k
    induction k with
    | zero => show c = c - cob1 (up Q μ) (∑ j ∈ Finset.range 0, piece j); rw [Finset.sum_range_zero, hc0, sub_zero]
    | succ k ih =>
      rw [hsS]
      change s k - cob1 (up Q μ) (piece k) = c - cob1 (up Q μ) (∑ j ∈ Finset.range (k + 1), piece j)
      rw [ih]
      rw [Finset.sum_range_succ, formalCoboundary_add hμQ]
      abel
  let g : MvPowerSeries (Fin d) Q := fun α => ∑ j ∈ Finset.range α.degree, coeff α (piece j)
  have hg : ∀ α, coeff α g = ∑ j ∈ Finset.range α.degree, coeff α (piece j) := fun α => by
    rw [coeff_apply]
  have hgG : ∀ k (α : Fin d →₀ ℕ), α.degree ≤ k → coeff α g = coeff α (G k) := by
    intro k α hk
    rw [hg]
    show _ = coeff α (∑ j ∈ Finset.range k, piece j)
    rw [map_sum]
    refine Finset.sum_subset (Finset.range_mono hk) fun j _ hj => hpz j α (Or.inr ?_)
    rw [Finset.mem_range, not_lt] at hj
    omega
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, hg]; simp
  · funext i
    show coeff (Finsupp.single i 1) g = 0
    rw [hg]
    have hd : (Finsupp.single i 1 : Fin d →₀ ℕ).degree = 1 := by
      simp [Finsupp.degree_eq_sum, Finsupp.single_apply]
    rw [hd, Finset.sum_range_one]
    exact hpz 0 _ (Or.inl (by omega))
  · intro α
    show coeff α g ∈ (V p J : Submodule B Q)
    rw [hg]
    exact Submodule.sum_mem _ fun j _ => hpV j α
  · rw [in_iff]
    intro α
    have hdiff : coeff α (cob1 (up Q μ) (g - G α.degree)) = 0 := by
      refine coeff_cob1_low_degree_vanish hμ.const _ (α.degree + 1) (fun β hβ => ?_) α (by omega)
      rw [map_sub, hgG α.degree β (by omega), sub_self]
    rw [(GlobalTheory.T.formalGroupLawCoboundary_swap_sub_rules Q d (up Q μ) hμQ 0 0 g (G α.degree)).2.2, map_sub, sub_eq_zero] at hdiff
    rw [map_sub, hdiff, ← map_sub, ← hsG]
    exact (hP α.degree).2.2.2.2.2 α (by omega)
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.swap_sub_in_of_cob2_in : ∀ (p : ℕ) [Fact p.Prime] (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] (θ : B →+* O), IsFrame p Q θ → ∀ (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B), IsLift θ μ → ∀ (N J : Ideal B), N ≤ J → ∀ c : MvPowerSeries (Fin d ⊕ Fin d) Q, (IsLaw μ ∨ DIn N c) → constantCoeff c = 0 → (∀ α, ∃ k : ℕ, ∃ b ∈ J, (p : Q) ^ k * coeff α c = algebraMap B Q b) → In N (cob2 (up Q μ) c) → In N (swap c - c) → ∃ g : MvPowerSeries (Fin d) Q, constantCoeff g = 0 ∧ lin g = 0 ∧ (∀ α, ∃ k : ℕ, ∃ b ∈ J, (p : Q) ^ k * coeff α g = algebraMap B Q b) ∧ In N (c - cob1 (up Q μ) g) := by
  first | exact @GlobalTheory.symmetric_cocycle_is_coboundary_mod | exact GlobalTheory.symmetric_cocycle_is_coboundary_mod | (intros; apply GlobalTheory.symmetric_cocycle_is_coboundary_mod <;> assumption)
end
section
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
namespace GlobalTheory.CocLift
theorem cocycle_lift : ∀ (p : ℕ) [Fact p.Prime] (O C : Type) [CommRing O] [CommRing C] [Algebra O C], IsFrame p C (RingHom.id O) → ∀ (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) O), IsLaw μ → ∀ (a : O), a ∣ p → ∀ c : MvPowerSeries (Fin d ⊕ Fin d) O, constantCoeff c = 0 → (∀ α, a ∣ coeff α (cob2 μ c)) → (∀ α, a ∣ coeff α (swap c - c)) → ∃ g : MvPowerSeries (Fin d) C, QL μ ⊤ g ∧ lin g = 0 ∧ In (Ideal.span {a}) (cob1 (up C μ) g - map (algebraMap O C) c) := by
  intro p _ O C _ _ _ hF d μ hμ a ha c hc0 hcob hsw
  set A : C := algebraMap O C a with hA
  have hAu : IsUnit A := by
    obtain ⟨b, hb⟩ := ha
    have : (p : C) = A * algebraMap O C b := by rw [hA, ← map_mul, ← hb, map_natCast]
    exact isUnit_of_mul_isUnit_left (this ▸ hF.unit_p)
  obtain ⟨u, hu⟩ := hAu
  set ai : C := ↑u⁻¹ with hai
  have hAai : A * ai = 1 := by rw [hai, ← hu, Units.mul_inv]
  have hμc : ∀ i, constantCoeff (up C μ i) = 0 := fun i => by
    simp [up, hμ.const i]
  set c' : MvPowerSeries (Fin d ⊕ Fin d) C := ai • map (algebraMap O C) c with hc'
  have hlift : IsLift (RingHom.id O) μ := by
    refine ⟨hμ.const, hμ.unit, hμ.comm, ?_⟩
    have : (fun i => map (RingHom.id O) (μ i)) = μ := by
      funext i; ext α; simp [coeff_map]
    rw [this]; exact hμ
  have hc'0 : constantCoeff c' = 0 := by
    simp [hc', hc0]
  have hden : ∀ α, ∃ k : ℕ, ∃ b ∈ (⊤ : Ideal O), (p : C) ^ k * coeff α c' = algebraMap O C b := by
    intro α
    obtain ⟨k, b, hb⟩ := hF.denom (coeff α c')
    exact ⟨k, b, Submodule.mem_top, hb⟩
  have hcob' : In (⊤ : Ideal O) (cob2 (up C μ) c') := by
    intro α
    obtain ⟨b, hb⟩ := hcob α
    refine ⟨b, Submodule.mem_top, ?_⟩
    have h1 : cob2 (up C μ) c' = ai • map (algebraMap O C) (cob2 μ c) := by
      rw [hc', formalGroupLawCoboundaryTwo_smul _ hμc, map_formalGroupLawCoboundaryTwo _ _ hμ.const]; rfl
    rw [h1, coeff_smul, coeff_map, hb, map_mul, ← mul_assoc, mul_comm ai, hAai, one_mul]
  have hsw' : In (⊤ : Ideal O) (swap c' - c') := by
    intro α
    obtain ⟨b, hb⟩ := hsw α
    refine ⟨b, Submodule.mem_top, ?_⟩
    have h1 : swap c' - c' = ai • map (algebraMap O C) (swap c - c) := by
      rw [hc', swap_smul, map_sub, map_swap, smul_sub]
    rw [h1, coeff_smul, coeff_map, hb, map_mul, ← mul_assoc, mul_comm ai, hAai, one_mul]
  obtain ⟨g', hg0, hglin, -, hgIn⟩ := GlobalTheory.T.swap_sub_in_of_cob2_in p O O C (RingHom.id O) hF d μ hlift ⊤ ⊤ le_rfl c'
    (Or.inl hμ) hc'0 hden hcob' hsw'
  have hcob1 : cob1 (up C μ) (A • g') = A • cob1 (up C μ) g' := formalCoboundary_smul hμc A g'
  have hlin : lin (A • g') = 0 := by
    funext i
    have := congrFun hglin i
    simp only [lin, coeff_smul, Pi.zero_apply] at this ⊢
    rw [this, mul_zero]
  refine ⟨A • g', ⟨?_, ?_, ?_⟩, hlin, ?_⟩
  · simp [hg0]
  · intro i; exact ⟨0, Submodule.mem_top, by rw [hlin, map_zero]; rfl⟩
  · intro α
    obtain ⟨b, -, hb⟩ := hgIn α
    refine ⟨coeff α c - a * b, Submodule.mem_top, ?_⟩
    have e : coeff α (cob1 (up C μ) g') = coeff α c' - algebraMap O C b := by
      rw [← hb, map_sub]; ring
    rw [hcob1, coeff_smul, e, hc', coeff_smul, coeff_map, map_sub, map_mul]
    linear_combination (algebraMap O C (coeff α c)) * hAai
  · intro α
    obtain ⟨b, -, hb⟩ := hgIn α
    refine ⟨a * (-b), Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self a), ?_⟩
    have e : coeff α (cob1 (up C μ) g') = coeff α c' - algebraMap O C b := by
      rw [← hb, map_sub]; ring
    rw [map_sub, hcob1, coeff_smul, e, hc', coeff_smul, coeff_map, map_mul, map_neg]
    linear_combination (algebraMap O C (coeff α c)) * hAai
end GlobalTheory.CocLift
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000
theorem solution : ∀ (p : ℕ) [Fact p.Prime] (O C : Type) [CommRing O] [CommRing C] [Algebra O C], IsFrame p C (RingHom.id O) → ∀ (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) O), IsLaw μ → ∀ (a : O), a ∣ p → ∀ c : MvPowerSeries (Fin d ⊕ Fin d) O, constantCoeff c = 0 → (∀ α, a ∣ coeff α (cob2 μ c)) → (∀ α, a ∣ coeff α (swap c - c)) → ∃ g : MvPowerSeries (Fin d) C, QL μ ⊤ g ∧ lin g = 0 ∧ In (Ideal.span {a}) (cob1 (up C μ) g - map (algebraMap O C) c) := by
  first | exact @GlobalTheory.CocLift.cocycle_lift | exact GlobalTheory.CocLift.cocycle_lift | (intros; apply GlobalTheory.CocLift.cocycle_lift <;> assumption)
