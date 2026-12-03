-- Prove2me | solution 1 for GlobalTheory.ThetaDet.cone_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:06:00.687358+00:00
-- url     : https://prove2.me/submissions/d7ae2952-49dc-417c-ac08-496022ec305f

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_88.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_VanishingIdealConePrimeHomogeneous
import Definitions.hex_53.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsHomogenisation
import Definitions.hex_17.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HilbEqFinrankQuotPiece
import Definitions.hex_87.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfValHomEq
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Definitions.hex_4d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIndepSections
import Definitions.hex_d3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_DegreeFormsDimensionAbelianConeLe
import Definitions.hex_77.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_MemVanishingIdealOfFormVanishingTorsionStatement
import Definitions.hex_9c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsIsoOfEqualCoordinateConesStatement
import Definitions.hex_0c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsClosedImmersionOfSpanLinePowerSectionsStatement
import Definitions.hex_fd.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_HomogeneousCoordsOfIsValueAtFrameStatement
import Definitions.hex_00.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ThetaFamilyOriginGermOfMultiplicationStatement
import Definitions.hex_c0.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LbIsoPullOfHomPreservingCoordinatesStatement
import Definitions.hex_8f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ThetaPtSupportMeetsEveryCosetStatement
import Definitions.hex_70.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LevelBasisEqOfSameThetaPtStatement
import Definitions.hex_f2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelThetaPtOfPolarisedIsoStatement
import Definitions.hex_20.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ThetaPointDeterminesPolarisedLevel
import Theorems.hex_38.hex_9d.Thm_GlobalTheory_AbelianFormCount_hilb_cone_le
import Theorems.hex_99.hex_30.Thm_GlobalTheory_T_mem_vanishingIdeal_of_form_vanishing_torsion
import Theorems.hex_40.hex_58.Thm_GlobalTheory_TorsionZero_top_le_iff
import Theorems.hex_ee.hex_d6.Thm_GlobalTheory_ZH_ConeClosed_mem_cone_of_vanishing
import Theorems.hex_0f.hex_31.Thm_GlobalTheory_ZH_ConePrime_isPrime_vanishingIdeal_cone
import Theorems.hex_47.hex_be.Thm_GlobalTheory_ZH_CrdCalc_crd_isUnit_iff
import Theorems.hex_e7.hex_82.Thm_GlobalTheory_ZH_CrdCalc_top_le_iff
import Theorems.hex_f3.hex_20.Thm_GlobalTheory_ZH_eval_eq_zero_of_hilb_le
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_9d.hex_28.Thm_GlobalTheory_polAV_isIntegral_of_isAlgClosed
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ThetaDet
namespace GlobalTheory.ThetaDet
theorem _root_.solution (h : Out.Laws) {K : Type} [Field K] [IsAlgClosed K] (P P' : Out.PolAV (Sp K)) {g N k : ℕ}
    (hg : P.g = g) (hg' : P'.g = g) (hN : 4 ≤ N) (hk : (k : K) ≠ 0) (hb : N ^ g * g.factorial < k) {J : Type}
    [Fintype J] {s : J → (lbPow P.L N).Sec} {s' : J → (lbPow P'.L N).Sec}
    (hs : ImmBy P.A.hom _ s Set.univ) (hs' : ImmBy P'.A.hom _ s' Set.univ)
    (hx : ∀ x : Out.baseOver (Sp K) ⟶ P'.A, x ^ k = 1 →
      ∃ v : J → K, Crd (lbPow P'.L N) s' (x.left : Sp K ⟶ P'.A.left) v ∧ v ∈ cone P.A.hom _ s) :
    cone P'.A.hom _ s' ⊆ cone P.A.hom _ s := by
  intro w hw
  have hLB : (lbPow P.L N).IsLB := isLB_lbPow P.isLB N
  have hsm : SmoothOfRelativeDimension g P.A.hom := by
    rw [← hg]
    exact P.smoothDim
  obtain ⟨hpr, hhom, hX, hdim⟩ := ZH.ConePrime.isPrime_vanishingIdeal_cone K P.A.left P.A.hom (lbPow P.L N) J s
    Set.univ hLB hs (polAV_isIntegral_of_isAlgClosed K P) g hsm
  have hnz : ∃ i ∈ (Set.univ : Set J), w i ≠ 0 := by
    obtain ⟨x, -, hxw⟩ := hw
    have h1 : ⊤ ≤ x ⁻¹ᵁ (⨆ i ∈ (Set.univ : Set J), Out.nonzeroLocus (s' i)) := by
      rw [hs'.1]
      simp
    simp only [Set.mem_univ, iSup_pos] at h1
    have h2 := (ZH.CrdCalc.top_le_iff x _).1 h1
    rw [TopologicalSpace.Opens.mem_iSup] at h2
    obtain ⟨i, hi⟩ := h2
    exact ⟨i, Set.mem_univ _, ((ZH.CrdCalc.crd_isUnit_iff i hxw).2 ((ZH.CrdCalc.top_le_iff x _).2 hi)).ne_zero⟩
  refine ZH.ConeClosed.mem_cone_of_vanishing K P.A.left P.A.hom (lbPow P.L N) J s Set.univ hLB hs w hnz ?_
  intro Pf hPf
  refine ZH.eval_eq_zero_of_hilb_le K J _ g N hpr hhom hX hdim ?_ w ?_ Pf hPf
  · intro d hd
    have := AbelianFormCount.hilb_cone_le h K P N J s d (by omega) hd
    rwa [hg] at this
  · intro d F hd hF hFI
    have hFI' : F ∈ MvPolynomial.vanishingIdeal K (cone P'.A.hom (lbPow P'.L N) s') := by
      refine T.mem_vanishingIdeal_of_form_vanishing_torsion h K P' N d k J s' F hN hk ?_ hF ?_
      · rw [hg']
        calc N ^ g * g.factorial * d ≤ N ^ g * g.factorial * (N ^ g * g.factorial) := Nat.mul_le_mul_left _ hd
          _ < k * k := Nat.mul_self_lt_mul_self hb
          _ = k ^ 2 := (sq k).symm
      · intro x hx1
        obtain ⟨v, hv, hvC⟩ := hx x hx1
        exact ⟨v, hv, MvPolynomial.mem_vanishingIdeal_iff.1 hFI v hvC⟩
    exact MvPolynomial.mem_vanishingIdeal_iff.1 hFI' w hw
end GlobalTheory.ThetaDet
