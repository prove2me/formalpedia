-- Prove2me | solution 1 for GlobalTheory.T.chart_lattice_dimension_upper
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:23:32.913843+00:00
-- url     : https://prove2.me/submissions/a23bebc5-6328-40da-adf5-a2bb73d0f87c

import Mathlib
import Definitions.hex_4e.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLatticeDimensionUpper
import Definitions.hex_9c.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefSectionsAsymptotic
import Definitions.hex_7d.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftSectionBound
import Definitions.hex_ea.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFujitaOne
import Definitions.hex_6b.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_Imports
import Definitions.hex_f9.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AmpleSt
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_f5.hex_bb.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KTwins
import Definitions.hex_e6.hex_5c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KleimanInputUniverseZero
import Definitions.hex_f4.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLatticeDimensionUpperStatement
import Definitions.hex_61.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_Objects
import Theorems.hex_8c.hex_f7.Thm_GlobalTheory_CompanionTheory_ChartSections_finrank_chartLatQ_mono
import Theorems.hex_f7.hex_81.Thm_GlobalTheory_CompanionTheory_GenericFibre_finiteDimensional_chartLatQ
import Theorems.hex_50.hex_e1.Thm_GlobalTheory_CompanionTheory_NefSections_eval_le_top_add
import Theorems.hex_52.hex_ab.Thm_GlobalTheory_CompanionTheory_NefSections_exists_rat_multilinear_le
import Theorems.hex_9b.hex_15.Thm_GlobalTheory_CompanionTheory_NefSections_real_step
import Theorems.hex_0e.hex_31.Thm_GlobalTheory_CompanionTheory_NefSections_secOver_eq_chartLatQ
import Theorems.hex_03.hex_e0.Thm_GlobalTheory_CompanionTheory_NefSections_twist_le
import Theorems.hex_f8.hex_08.Thm_P2M_GroundTheory_Heights__Heights_Bridge_isMultiProjPrime_iff_45652a79ccb6
import Theorems.hex_c6.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_relDim_eq_natCast_iff_cb89d927b72d
import Theorems.hex_d0.hex_29.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_full_4432b4029401
import Theorems.hex_43.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_coord_ne_zero_of_not_mem_7111526e5e72
import Theorems.hex_b3.hex_34.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_genIdeal_eq_65dfd2d0e700
import Theorems.hex_e9.hex_84.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefPlusAmpleDegree_nefOnF_of_nefOnGenericDeg_f1663164e24a
import Theorems.hex_38.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isProjVarF_map_of_isArithVar_8e4f09670e35
import Theorems.hex_ab.hex_32.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BundleOfDeg_full_327da50055ec
import Theorems.hex_b6.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelDim_proof_63f25e2b2deb
import Theorems.hex_cf.hex_49.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreBase_proof_5320619fb753
import Theorems.hex_e5.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreDim_proof_ceb3df1451df
import Theorems.hex_a1.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNef_proof_3d75b7dc6f44
import Theorems.hex_bc.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_proof_5bbd8a919487
import Theorems.hex_f4.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreTwist_proof_98c359fe71a6
import Theorems.hex_b0.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isMultiProjPrime_mIdealOver_86581a543f69
import Theorems.hex_61.hex_1b.Thm_PositivityTheory_HtPt_Kra_kleiman_input_universe_zero
import Theorems.hex_b1.hex_6b.Thm_PositivityTheory_HtPt_Ktw_a18
import Theorems.hex_0f.hex_c8.Thm_PositivityTheory_HtPt_Ktw_a37
import Theorems.hex_6d.hex_49.Thm_PositivityTheory_HtPt_Ktw_a66
import Theorems.hex_dd.hex_62.Thm_PositivityTheory_HtPt_Ktw_a74
import Theorems.hex_b3.hex_58.Thm_PositivityTheory_HtPt_Ktw_k_twins
import Theorems.hex_92.hex_7a.Thm_PositivityTheory_HtPt_Siub_exists_multilinear
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
noncomputable section
universe u v w
section Lemmas
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
end Lemmas
end
end GroundTheory.Heights₂.Heights.Kleiman
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
noncomputable section
universe u v w
section Lemmas
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
end Lemmas
end
end GroundTheory.Heights₂.Heights.Kleiman
end
section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel Filter Topology
namespace GlobalTheory.CompanionTheory.NefSections
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2
theorem finrank_secOver_nsmul_le (F : Type) [Field F] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra F Ω] (y : (Σ k, ι k) → Ω) (k₀ : K) (d : ℕ) (ν : K → ℤ)
    (hmod : IsModelWithBase F y k₀)
    (hdim : FieldNumbers.relDim (mIdealOver F y) = ((d + 1 : ℕ) : WithBot (WithTop ℤ)))
    (hva : VeryAmple F y ν) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (Module.finrank F (secOver F y (n • ν)) : ℝ) ≤
      (NumbersDVR.intNum F (mIdealOver F y) (fun _ : Fin (d + 1) => ν) : ℝ) * (n : ℝ) ^ (d + 1) /
        ((d + 1).factorial : ℝ) + C * (n : ℝ) ^ d := by
  have hpos : 0 < Fintype.card (ι k₀) := by
    obtain ⟨i, -⟩ := hmod.1 k₀
    exact Fintype.card_pos_iff.2 ⟨i⟩
  obtain ⟨N, hN'⟩ : ∃ N, Fintype.card (ι k₀) = N + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  obtain ⟨e⟩ : Nonempty (ι k₀ ≃ Fin (N + 1)) := ⟨(Fintype.equivFin _).trans (finCongr hN')⟩
  obtain ⟨Q, hQ⟩ := Kleiman.SectionsOverLocalization.BundleOfDeg.full F K ι Ω y k₀ N e hmod ν
  have hsub := (Kleiman.SectionsOverLocalization.ModelDim.proof F K ι Ω y k₀ N e _ rfl hmod (d + 1)).2 hdim
  have hvaQ := (PositivityTheory.HtPt.Ktw.a74 F K ι Ω y k₀ N e _ rfl hmod Q ν hQ).2 hva
  obtain ⟨-, P, hdeg, hlead, hev⟩ := PositivityTheory.HtPt.Ktw.a37 F Ω N _ (d + 1) Q hsub hvaQ
  have hnum := PositivityTheory.HtPt.Ktw.a18 F K ι Ω y k₀ N e _ rfl hmod (d + 1) (fun _ => Q) (fun _ => ν) (fun _ => hQ) hsub
  obtain ⟨C, hC⟩ := eval_le_top_add P d hdeg
  refine ⟨C, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hsec : (Q.toSubSystem.pow n).secs = secOver F y (n • ν) := by
    have h := PositivityTheory.HtPt.Ktw.a66 F K ι Ω y k₀ N e _ rfl hmod Q ν hQ n 0
    rw [Kleiman.twistMul, Kleiman.SubSystem.twist_twistSys_zero] at h
    rw [h]
    simp
  rw [← hsec]
  have h1 : (Module.finrank F (Q.toSubSystem.pow n).secs : ℝ) = ((P.eval (n : ℚ) : ℚ) : ℝ) := by
    exact_mod_cast congrArg (fun q : ℚ => (q : ℝ)) hn
  rw [h1]
  have hfac : ((d + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hco : ((P.coeff (d + 1) : ℚ) : ℝ) =
      (NumbersDVR.intNum F (mIdealOver F y) (fun _ : Fin (d + 1) => ν) : ℝ) / ((d + 1).factorial : ℝ) := by
    have : P.coeff (d + 1) = (NumbersDVR.intNum F (mIdealOver F y) (fun _ : Fin (d + 1) => ν) : ℚ) /
        ((d + 1).factorial : ℚ) := by
      rw [eq_div_iff hfac, hlead, hnum]
    rw [this]; push_cast; rfl
  have := hC n hn1
  rw [hco] at this
  calc _ ≤ _ := this
    _ = _ := by ring
end GlobalTheory.CompanionTheory.NefSections
end
section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel Filter Topology
namespace GlobalTheory.CompanionTheory.NefSections
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem finrank_chartLatQ_nsmul_add_le : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    [CharZero Ω] (y : (Σ k, ι k) → Ω) (D : ℕ) (a b : K → ℤ), 1 ≤ D → IsArithVar (mCoordIdeal y) (D + 1) →
    Birational y → NefOnGenericDeg (mCoordIdeal y) a → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (Module.finrank ℚ (chartLatQ y ((n : ℤ) • a + b) 1) : ℝ) ≤
        ((genDeg (mCoordIdeal y) D a : ℝ) + ε) * (n : ℝ) ^ D / (D.factorial : ℝ) := by
  intro K _ ι _ Ω _ _ y D a b hD hV _ hN ε hε
  classical
  have : Nonempty K := hV.1
  obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
  have hI : genIdeal y = mIdealOver ℚ y := LiftBirationalNef.genIdeal_eq y
  have hP := isProjVarF_map_of_isArithVar hV
  have hnz : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0 := fun k =>
    (hV.2.1.2.2 k).imp fun i hi => LiftBirationalNef.coord_ne_zero_of_not_mem hi
  have hdim : FieldNumbers.relDim (mIdealOver ℚ y) = ((d + 1 : ℕ) : WithBot (WithTop ℤ)) :=
    hI ▸ (FieldNumbers.CutRegular.relDim_eq_natCast_iff _ (d + 1)).2 hP.2
  have hnef : IsNef ℚ y a := fun W hW hle hW1 =>
    NefPlusAmpleDegree.nefOnF_of_nefOnGenericDeg hN W
      ⟨(Bridge.isMultiProjPrime_iff W).mp hW, (FieldNumbers.CutRegular.relDim_eq_natCast_iff W 1).1 hW1⟩
      (hI.le.trans hle)
  obtain ⟨hNP, hKl, -⟩ := PositivityTheory.HtPt.Ktw.k_twins PositivityTheory.HtPt.Kra.kleiman_input_universe_zero
  have hGdef : genDeg (mCoordIdeal y) (d + 1) a =
      NumbersDVR.intNum ℚ (mIdealOver ℚ y) (fun _ : Fin (d + 1) => a) := by
    rw [← hI]; rfl
  have hG0 : 0 ≤ genDeg (mCoordIdeal y) (d + 1) a := by
    rw [hGdef]; exact hNP ℚ K ι Ω y (d + 1) (fun _ => a) hnz hdim (fun _ => hnef)
  have hmod := (SegreBase.proof ℚ K ι Ω y hnz).1
  have hdim' : FieldNumbers.relDim (mIdealOver ℚ (segreJoin y)) = ((d + 1 : ℕ) : WithBot (WithTop ℤ)) :=
    (SegreDim.proof ℚ K ι Ω y hnz).trans hdim
  have hnef' : IsNef ℚ (segreJoin y) (pullDeg a) :=
    (SegreNef.proof SegreDim.proof SegreNum.proof ℚ K ι Ω y hnz a).2 hnef
  have hPr := isMultiProjPrime_mIdealOver (S := ℚ) (segreJoin y) hmod.1
  obtain ⟨f, hf⟩ := PositivityTheory.HtPt.Siub.exists_multilinear (M := Unit ⊕ K → ℤ) (n := d + 1)
    (fun v => NumbersDVR.intNum ℚ (mIdealOver ℚ (segreJoin y)) v)
    (FieldNumbers.IntNumAdd.full ℚ _ _ (mIdealOver ℚ (segreJoin y)) hPr.multiHomog hPr.relevant (d + 1) hdim')
  have hfa : f (fun _ => pullDeg a) = genDeg (mCoordIdeal y) (d + 1) a := by
    rw [hf, hGdef]
    exact SegreNum.proof ℚ K ι Ω y hnz (d + 1) (fun _ => a)
  obtain ⟨ε', hε'0, hε'⟩ : ∃ ε' : ℚ, 0 < ε' ∧ 2 * (ε' : ℝ) ≤ ε := by
    obtain ⟨q, hq0, hq⟩ := exists_rat_btwn (half_pos hε)
    exact ⟨q, by exact_mod_cast hq0, by linarith⟩
  obtain ⟨t, ht, hbd⟩ := exists_rat_multilinear_le f (pullDeg a) (baseDeg (Sum.inl ())) ε' hε'0
  obtain ⟨a₀, m, ha₀, hm, hva⟩ := hKl (d + 1) ℚ (Unit ⊕ K) _ Ω (segreJoin y) (Sum.inl ()) hmod hdim'
    (pullDeg a) hnef' t ht
  have hmpos : 0 < m := by
    have ha' : (0 : ℚ) < a₀ := by exact_mod_cast ha₀
    have : (0 : ℚ) < m := by rw [hm]; exact mul_pos ha' ht
    exact_mod_cast this
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hmpos.le
  have hq : 1 ≤ q := by exact_mod_cast hmpos
  obtain ⟨C, hC⟩ := finrank_secOver_nsmul_le ℚ (Unit ⊕ K) _ Ω (segreJoin y) (Sum.inl ()) d _ hmod hdim' hva
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hC
  obtain ⟨B, hB⟩ := twist_le a b a₀
  have hsec : ∀ n : ℕ, secOver ℚ (segreJoin y) (n • (a₀ • pullDeg a + (q : ℤ) • baseDeg (Sum.inl ()))) =
      chartLatQ y (((n * a₀ : ℕ) : ℤ) • a + fun _ => ((n * q : ℕ) : ℤ)) 1 := by
    intro n
    rw [← secOver_eq_chartLatQ, ← SegreTwist.proof ℚ K ι Ω y hnz]
    congr 1
    funext k
    rcases k with k | k <;> simp [pullDeg, baseDeg, Pi.single_apply] <;> ring
  have hfc : (0 : ℝ) < ((d + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hXq : ((f (fun _ => a₀ • pullDeg a + (q : ℤ) • baseDeg (Sum.inl ())) : ℤ) : ℝ) ≤
      (a₀ : ℝ) ^ (d + 1) * ((genDeg (mCoordIdeal y) (d + 1) a : ℝ) + (ε' : ℝ)) := by
    have h := hbd a₀ q ha₀ hm
    rw [hfa] at h
    exact_mod_cast h
  have hε'R : (0 : ℝ) < ε' := by exact_mod_cast hε'0
  obtain ⟨T₀, hT₀⟩ := exists_nat_ge (|C| * ((d + 1).factorial : ℝ) / (ε' : ℝ))
  filter_upwards [eventually_ge_atTop (a₀ * (max n₀ B + 1)), eventually_ge_atTop T₀] with τ hτ hτ₀
  have hdiv : max n₀ B + 1 ≤ τ / a₀ := (Nat.le_div_iff_mul_le ha₀).2 (by rwa [mul_comm] at hτ)
  have hn₁ : n₀ ≤ τ / a₀ := by omega
  have hB₁ : B ≤ τ / a₀ := by omega
  have h1τ : 1 ≤ τ := by
    have : 1 ≤ τ / a₀ := by omega
    exact le_trans this (Nat.div_le_self _ _)
  have hmono := GlobalTheory.CompanionTheory.ChartSections.finrank_chartLatQ_mono K ι Ω y _ _ hnz (hB τ q ha₀ hq hB₁)
    (GlobalTheory.CompanionTheory.GenericFibre.finiteDimensional_chartLatQ K ι Ω y (d + 1) _ hV)
  have hup := hn₀ (τ / a₀) hn₁
  rw [hsec, ← hf] at hup
  have hmonoR : (Module.finrank ℚ (chartLatQ y ((τ : ℤ) • a + b) 1) : ℝ) ≤
      (Module.finrank ℚ (chartLatQ y (((τ / a₀ * a₀ : ℕ) : ℤ) • a + fun _ => ((τ / a₀ * q : ℕ) : ℤ)) 1) : ℝ) := by
    exact_mod_cast hmono
  refine real_step d hfc (by exact_mod_cast hG0) hε'R hε' (A := (a₀ : ℝ)) (nR := ((τ / a₀ : ℕ) : ℝ)) (T := (τ : ℝ))
    (C := C) (by exact_mod_cast ha₀) (by positivity) ?_ hXq ?_ (by exact_mod_cast h1τ) (hmonoR.trans hup)
  · have : a₀ * (τ / a₀) ≤ τ := Nat.mul_div_le τ a₀
    exact_mod_cast this
  · have h1 : |C| * ((d + 1).factorial : ℝ) / (ε' : ℝ) ≤ τ := hT₀.trans (by exact_mod_cast hτ₀)
    rw [div_le_iff₀ hε'R] at h1
    linarith
end GlobalTheory.CompanionTheory.NefSections
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel Filter Topology
set_option maxHeartbeats 1000000
theorem solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω) (D : ℕ) (a b : K → ℤ), 1 ≤ D → IsArithVar (mCoordIdeal y) (D + 1) → Birational y → NefOnGenericDeg (mCoordIdeal y) a → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (Module.finrank ℚ (chartLatQ y ((n : ℤ) • a + b) 1) : ℝ) ≤ ((genDeg (mCoordIdeal y) D a : ℝ) + ε) * (n : ℝ) ^ D / (D.factorial : ℝ) := by
  first | exact @GlobalTheory.CompanionTheory.NefSections.finrank_chartLatQ_nsmul_add_le | exact GlobalTheory.CompanionTheory.NefSections.finrank_chartLatQ_nsmul_add_le | (intros; apply GlobalTheory.CompanionTheory.NefSections.finrank_chartLatQ_nsmul_add_le <;> assumption)
