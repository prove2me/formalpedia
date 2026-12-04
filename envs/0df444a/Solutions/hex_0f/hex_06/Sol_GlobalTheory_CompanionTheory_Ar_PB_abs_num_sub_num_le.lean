-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.abs_num_sub_num_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:16:30.31755+00:00
-- url     : https://prove2.me/submissions/52d3b240-1a95-4fae-91ef-4dc9c59c8eb5

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_35.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionVerticalPerturbationBoundStatement
import Definitions.hex_9a.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PtsIntegralLogNormRatEqBaseStatement
import Definitions.hex_63.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationPotentialDegreeCompatibilityStatement
import Definitions.hex_d7.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogNormIntegralVerticalInvarianceStatement
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_ee.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationHeightIndependence
import Theorems.hex_0e.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_PB_CoeffWord_abs_le_expand
import Theorems.hex_f2.hex_cc.Thm_GlobalTheory_CompanionTheory_Ar_PB_CoeffWord_abs_sub_le_telescope
import Theorems.hex_45.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_PB_CoeffWord_abs_pts_le
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_f7.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_resExists
import Theorems.hex_31.hex_b5.Thm_GlobalTheory_T_intersection_vertical_perturbation_bound
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_50.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isSmoothHerm_tensor_0e83f230e265
import Theorems.hex_b0.hex_68.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_isSmoothHerm_tensor_0936e44f2d46
import Theorems.hex_7c.hex_94.Thm_P2M_GroundTheory_Heights__Heights_Inter_IsPullHerm_tensor_388239f11d06
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_c8.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSmoothHerm_tensor
import Theorems.hex_0a.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_resExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open CoeffWord
namespace GlobalTheory.CompanionTheory.Ar.PB
theorem _root_.solution : Inputs → ∀ (D : ℕ) (σ : Type) [Fintype σ] (S : AnSys D σ) (thH : LocPot S.X),
    IsPotential S.A thH → ∃ C₂ : ℝ, ∀ (II : IntersectionSystem), IsFullIntersectionSystem II →
    ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (Re Re' : Realis S P)
      (T : Finset ℕ) (α : ℕ → ℝ) (H : HermLine ι), Re'.deg = Re.deg → (∀ p ∈ T, p.Prime ∧ 0 ≤ α p) →
      IsSmoothHerm H → SamePot Re.R.A Set.univ (potOf Re.R H) (thH.pullback Re.π Re.holo.1) →
      (∀ a t, 0 < t → t ≤ S.t₀ → VertClose P T α (Re.line a t) (Re'.line a t)) →
      (∀ p ∈ T, NefAt P p H.a ∧ ∀ a, NefAt P p ((Re.ref a).a + H.a) ∧ NefAt P p ((Re'.ref a).a + H.a)) →
      ∀ t, 0 < t → t ≤ S.t₀ → ∀ w, |Re.num II t w - Re'.num II t w| ≤ C₂ * ∑ p ∈ T, α p * Real.log p := by
  intro hI D σ _ S thH hth
  refine ⟨((D : ℝ) + 1) * 2 ^ D * wordBound S thH, ?_⟩
  intro II hII K _ ι _ P Re Re' T α H hdeg hTp hHs hHp hV hN t ht0 ht1 w
  have hP := Re.arith
  have hE : ResExistsStatement := hI.resExists
  have hSg0 : 0 ≤ ∑ p ∈ T, α p * Real.log p :=
    Finset.sum_nonneg fun p hp => mul_nonneg (hTp p hp).2 (Real.log_natCast_nonneg p)
  have hA : ∀ j, IsSmoothHerm (Re.line (w j) t) := fun j => Re.line_smooth _ _ ht0 ht1
  have hB : ∀ j, IsSmoothHerm (Re'.line (w j) t) := fun j => Re'.line_smooth _ _ ht0 ht1
  have main : |II K ι P (D + 1) (fun j => Re.line (w j) t) - II K ι P (D + 1) (fun j => Re'.line (w j) t)| ≤
      ((D : ℝ) + 1) * (2 ^ D * ((∑ p ∈ T, α p * Real.log p) * (Re.deg * wordBound S thH))) := by
    refine abs_sub_le_telescope II hII hP _ _ hA hB _ fun k E hEE => ?_
    have hEs : ∀ i, IsSmoothHerm (E i) := by
      intro i
      obtain ⟨r, h | h⟩ := hEE i <;> rw [h]
      · exact hA r
      · exact hB r
    refine abs_le_expand (fun C => C.tensor H) H IsSmoothHerm
      (fun L => II K ι P (D + 1) (Fin.snoc L (Re.line (w k) t)) -
        II K ι P (D + 1) (Fin.snoc L (Re'.line (w k) t))) ?_
      (fun C hC => isSmoothHerm_tensor hC hHs) hHs E hEs _ ?_
    · intro L i C hL hC
      have hs : ∀ (Z : HermLine ι), IsSmoothHerm Z →
          ∀ j, IsSmoothHerm ((Fin.snoc L Z : Fin (D + 1) → HermLine ι) j) := by
        intro Z hZ j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simpa using hZ
        · simpa using hL i
      have m1 := hII.2.1 K ι P (D + 1) (Fin.snoc L (Re.line (w k) t)) i.castSucc C H hP (hs _ (hA k)) hC hHs
      have m2 := hII.2.1 K ι P (D + 1) (Fin.snoc L (Re'.line (w k) t)) i.castSucc C H hP (hs _ (hB k)) hC hHs
      simp only [Fin.snoc_update]
      rw [m1, m2]
      ring
    · intro L hL
      have hE' : ∀ i, L i = H ∨ ∃ a, L i = (Re.line a t).tensor H ∨ L i = (Re'.line a t).tensor H := by
        intro i
        rcases hL i with h | h
        · exact Or.inl h
        · obtain ⟨r, e | e⟩ := hEE i
          · exact Or.inr ⟨w r, Or.inl (by rw [h, e])⟩
          · exact Or.inr ⟨w r, Or.inr (by rw [h, e])⟩
      have hLs : ∀ j, IsSmoothHerm (L j) := by
        intro j
        rcases hL j with h | h <;> rw [h]
        · exact hHs
        · exact isSmoothHerm_tensor (hEs j) hHs
      have hnef : ∀ p ∈ T, ∀ j, NefAt P p (L j).a := by
        intro p hp j
        rcases hE' j with h | ⟨a, h | h⟩ <;> rw [h]
        · exact (hN p hp).1
        · show NefAt P p ((Re.line a t).a + H.a)
          rw [Re.line_deg]
          exact ((hN p hp).2 a).1
        · show NefAt P p ((Re'.line a t).a + H.a)
          rw [Re'.line_deg]
          exact ((hN p hp).2 a).2
      refine (GlobalTheory.T.intersection_vertical_perturbation_bound hI II hII K ι P D L _ _ T α hP hLs (hA k) (hB k) hTp (hV _ t ht0 ht1) hnef).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hSg0
      exact (le_abs_self _).trans (abs_pts_le hE Re Re' hth hHs hHp hV ht0 ht1 L hE')
  have hd : (0 : ℝ) < Re.deg := Nat.cast_pos.2 Re.deg_pos
  rw [Realis.num, Realis.num, hdeg, ← sub_div, abs_div, Nat.abs_cast, div_le_iff₀ hd]
  refine main.trans (le_of_eq ?_)
  ring
end GlobalTheory.CompanionTheory.Ar.PB
