-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__stSW_of_37d987dc3fb3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:50:16.3715+00:00
-- url     : https://prove2.me/submissions/c6224ab9-a133-4916-bd53-42a31690050e

import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
import Definitions.hex_2a.hex_47.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericAdmissibleAllConstants
import Theorems.hex_00.hex_e7.Thm_P2M_Formalism_MainNotions_BridgeLemma__weak_numerical_bound_038ac0be725b
import Theorems.hex_99.hex_f0.Thm_P2M_Formalism_MainNotions_BridgeLemma__log_degree_bounds_1f52c7053500
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_93.hex_f9.Thm_Formalism_MainNotions_BridgeLemma_d_nProduct
import Theorems.hex_e6.hex_ec.Thm_Formalism_MainNotions_BridgeLemma_d_rdE_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a1.hex_91.Thm_Formalism_MainNotions_S_Lem_Cnt_cntSW_eq
import Theorems.hex_06.hex_58.Thm_P2M_Formalism_MainNotions_BridgeLemma__class_count_fibres_93c1e6f5181a
import Theorems.hex_90.hex_0a.Thm_P2M_Formalism_MainNotions_BridgeLemma__class_count_mono_f610d05270b0
import Theorems.hex_1a.hex_33.Thm_P2M_Formalism_MainNotions_BridgeLemma__mean_le_of_mul_a3901c3d548a
import Theorems.hex_de.hex_cf.Thm_P2M_Formalism_MainNotions_BridgeLemma__mean_le_of_zero_e6f5bb8d73b2
import Theorems.hex_fb.hex_ea.Thm_P2M_Formalism_MainNotions_BridgeLemma__norm_T_pos_5991ddfe38a1
import Theorems.hex_ba.hex_92.Thm_P2M_Formalism_MainNotions_BridgeLemma__norm_T_sq_le_gram_height_d2e14607649d
import Theorems.hex_3a.hex_be.Thm_P2M_Formalism_MainNotions_BridgeLemma__one_le_gram_height_8e5da8256dea


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma Formalism.HermitianLatticeCounting
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {C' Cl Cg cb Cu cT CT C0 A C : ℝ} (hC : 52 + 6 * A ≤ C) (hCT : 2 * CT ≤ C ^ 2)
    (hW : ∀ Z : GramM D, classWeightAlt D * 9 ^ D.R.f ≤ HHZ D large₂.sc.b C Z)
    (hE : SameTermEquivalence D u u')
    (h23 : TermPositionCount D large₂ u u' C' Cl Cg cb Cu cT CT C0 A C)
    (hS : SublatticeMeanBound D large₂ u u' C' Cl Cg cb Cu cT CT C0 A)
    (hG : GenericThetaWeak D large₂ u u' C' Cl Cg cb Cu cT CT C0 A C) :
    UnitaryVolumeMass.stSW D large₂ u u' C' Cl Cg cb Cu cT CT C0 A C := by
  intro hH F0 he hz what₂ hrows Z hZ
  set XX : LatV D → Set (FlagU D u') := fun Λ =>
    {F' | IsTerm Λ (gS D) (lf D F0) F' ∧ FrameOK D Λ F' ∧ IsGeneric Λ (gS D) (lf D F0) F' ∧ ZEquiv (ZhatL (lf D F0) F') Z}
    with hXX
  have hcnt : ∀ Λ, cntSW D ((Tu D u' : ℕ) : D.host.E) (lf D F0) Λ Z = cntCl (XX Λ) (TEqv D Λ (lf D F0)) :=
    fun Λ => Formalism.MainNotions.S.Lem.Cnt.cntSW_eq D _ _ Λ Z
  by_cases hex : ∃ Λ ∈ what₂, (XX Λ).Nonempty
  · obtain ⟨Λ₀, hΛ₀, F₀, hF₀⟩ := hex
    obtain ⟨_, _, _, hG1, hGH⟩ := hG hH F0 he hz Λ₀ (hrows.1 Λ₀ hΛ₀) Z hZ F₀ ⟨hF₀.1, hF₀.2.1⟩ hF₀.2.2.1 hF₀.2.2.2
    set G := localGramProduct D u u' Z with hGdef
    set HH := HHZ D large₂.sc.b C Z with hHH
    have hH1 : 1 ≤ HH := one_le_gram_height D large₂ C Z
    have hNT1 := norm_T_pos D u
    have hNT2 : NT D u ^ 2 ≤ HH := norm_T_sq_le_gram_height D large₂ hH.1 u hCT Z
    have hNT : NT D u ≤ HH := by nlinarith
    have hk : 1 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
    have hv : 1 ≤ D.host.v := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h19, _⟩ := hH.1.1
      exact h19
    have hn0 : 0 ≤ LatticeSumBounds.nTot D.R.k D.R.f D.host.v G (NT D u) := by
      unfold LatticeSumBounds.nTot
      have : (0 : ℝ) ≤ D.R.k := Nat.cast_nonneg _
      have hpi := Real.pi_pos
      positivity
    have hw0 : 0 ≤ classWeightAlt D := by
      unfold classWeightAlt
      have hrd : 0 ≤ D.host.rdE ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (d_rdE_pos hH.1).le _
      positivity
    have hG3 : G ≤ HH ^ 3 := by
      have : HH ≤ HH ^ 3 := by
        calc HH = HH ^ 1 := (pow_one _).symm
          _ ≤ HH ^ 3 := pow_le_pow_right₀ hH1 (by norm_num)
      linarith
    obtain ⟨hl0, hl1, hcF⟩ := log_degree_bounds D large₂ u u' hH
    have hr : (1 : ℝ) ≤ D.R.rS := by exact_mod_cast hH.2.1.1
    refine mean_le_of_mul D F0 what₂ _
      (fun Λ => (sublatticesOfDet D (L0X D Λ (lf D F0)) (D.R.k - 1) G).encard)
      (K := positionCount D.R.rS D.R.f 1 (NT D u) G HH) ?_ (hS hH F0 he hz what₂ hrows G HH hG1 hGH hNT) ?_ ?_
    · have : 0 ≤ HH ^ (11 + 3 * Real.logb 2 D.R.f) := Real.rpow_nonneg (by linarith) _
      have h2 : 0 ≤ G ^ cF D.R.f := Real.rpow_nonneg (by linarith) _
      have h3 : 0 ≤ G := by linarith
      have h4 : 0 ≤ NT D u := by linarith
      positivity
    · intro Λ hΛ
      have hrow := hrows.1 Λ hΛ
      rw [hcnt Λ]
      refine class_count_fibres (XX Λ) _ (hE F0 Λ) (fun F' => latticeTraceOnW D (lf D F0) (Thp Λ (lf D F0) F')) _ ?_ _ ?_
      · intro F' hF'
        obtain ⟨a, b, c, _, _⟩ := hG hH F0 he hz Λ hrow Z hZ F' ⟨hF'.1, hF'.2.1⟩ hF'.2.2.1 hF'.2.2.2
        exact ⟨a, b, c⟩
      · intro P hP
        have hsub : {a | a ∈ XX Λ ∧ latticeTraceOnW D (lf D F0) (Thp Λ (lf D F0) a) = P} ⊆
            termsOverSublattice D Λ ((Tu D u' : ℕ) : D.host.E) (lf D F0) Z P := by
          rintro F' ⟨hF', hP'⟩
          exact ⟨⟨hF'.1, hF'.2.1⟩, hF'.2.2.2, hP'.ge⟩
        refine le_trans (ENat.toENNReal_le.2 (class_count_mono _ hsub)) ?_
        exact h23 hH F0 he hz Λ hrow Z hZ 1 le_rfl hk P hP.1 hP.2.1 G HH hG1 hP.2.2.le le_rfl hG3
    · rw [d_nProduct (u := u) (u' := u') hH.1 Z]
      have hnum := weak_numerical_bound D.R.rS D.R.f (NT D u) G HH (classWeightAlt D) (cF D.R.f) (Real.logb 2 D.R.f) C hNT1 hNT2 hG1
        hGH hw0 (hW Z) (by rw [hcF]; linarith) (by rw [hcF]; nlinarith)
      calc LatticeSumBounds.nTot D.R.k D.R.f D.host.v G (NT D u) * NT D u * G ^ cF D.R.f * G *
            (classWeightAlt D * HH ^ (11 + 3 * Real.logb 2 D.R.f)) * positionCount D.R.rS D.R.f 1 (NT D u) G HH
          = LatticeSumBounds.nTot D.R.k D.R.f D.host.v G (NT D u) * (NT D u * G ^ cF D.R.f * G *
            (classWeightAlt D * HH ^ (11 + 3 * Real.logb 2 D.R.f)) * positionCount D.R.rS D.R.f 1 (NT D u) G HH) := by ring
        _ ≤ LatticeSumBounds.nTot D.R.k D.R.f D.host.v G (NT D u) * HH ^ (C * (D.R.rS : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hnum hn0
        _ = _ := by rw [mul_comm]; rfl
  · refine mean_le_of_zero D F0 what₂ _ _ fun Λ hΛ => ?_
    rw [hcnt Λ]
    have hemp : XX Λ = ∅ := by
      by_contra hne
      exact hex ⟨Λ, hΛ, Set.nonempty_iff_ne_empty.2 hne⟩
    unfold cntCl
    rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    rintro O ⟨a, ha, _⟩
    rw [hemp] at ha
    exact ha
end Formalism.MainNotions.BridgeLemma₂
