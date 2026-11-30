-- Prove2me | Definitions.hex_45.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MixedDiffSingle
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MixedDiffSingle
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T12:56:50.885048+00:00
-- url     : https://prove2.me/theorems/45d6fc76-de1b-5fd0-97f0-fb64a20e6d4e
-- title:
--   Mixed Diff Single
-- statement:
--   Definitions and structural lemmas for Mixed Diff Single, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MixedDiffSingle.lean

import Mathlib
import Definitions.hex_3b.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailAlt
import Definitions.hex_98.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsWeightedHomogeneousAevalOfHom
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Theorems.hex_45.hex_14.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_proof_c27e72dcc134
import Theorems.hex_cf.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_proof_e9bfb864d7e9
import Theorems.hex_e9.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleSupport_proof_d61a65c793bb
import Theorems.hex_23.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_proof_91cbdf9130a4
import Theorems.hex_84.hex_06.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyShift_proof_788f8a1a83b2
import Theorems.hex_b0.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyUnique_proof_e0340555c578
import Theorems.hex_2e.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_proof_d5dace6f400d
import Theorems.hex_25.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_GradedFinite_proof_4a0254b94345
import Theorems.hex_d5.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbAddBlock_proof_430964d65828
import Theorems.hex_fc.hex_48.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbDegreeBound_proof_bc085c65b8cd
import Theorems.hex_76.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_proof_2cb040962af2
import Theorems.hex_ce.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_proof_ecf8ad090624
import Theorems.hex_38.hex_76.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_proof_059e7dc472f4
import Theorems.hex_92.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBaseChange_proof_a61ca187712b
import Theorems.hex_c5.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBase_proof_7031e1a11260
import Theorems.hex_f8.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumSymm_proof_70e6ef43d2f0
import Theorems.hex_b6.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumUnique_proof_a93d885aebf6
import Theorems.hex_a2.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumZeroSlot_proof_c5f44b3a0cb0
import Theorems.hex_ec.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_proof_3f3db06eb8f6
import Theorems.hex_a8.hex_46.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MultEqualsCoeff_proof_7c9b0279ef2d
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_70.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_proof_c7e248874611
import Theorems.hex_99.hex_19.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PolyOfDiffs_proof_8e68944cb141
import Theorems.hex_1e.hex_02.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PrimeFiltration_proof_ad209974f87b
import Theorems.hex_1d.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProductWithProjectiveSpace_proof_878b39cc99c3
import Theorems.hex_dc.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaDegree_proof_0aacacc92e0d
import Theorems.hex_d3.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_Relabel_eventualValue_congr_ad72207f60cd
import Theorems.hex_6f.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_proof_f3a1f51a2659
import Theorems.hex_0a.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameHilbFn_proof_75a7cbad319e
import Theorems.hex_2d.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameIntNum_proof_50f5ecdcc75d
import Theorems.hex_eb.hex_07.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiHomog_proof_0a47e7848016
import Theorems.hex_04.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiProjPrime_proof_175cae7f6f64
import Theorems.hex_a9.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SplitRelDeg_proof_9b289c5f4e63
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_aa.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreBase_hyps_1535cfabfd3d
import Theorems.hex_01.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_hilbFn_segreLift_c3b59d0102d1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiProjPrime intNum hilbFn mixedDiff diffStep
  eventualValue)
theorem mixedDiff_single {K : Type*} (b : K → ℤ) (h : (K → ℤ) → ℤ) (m : K → ℤ) :
    mixedDiff ![b] h m = h m - h (m - b) := by
  simp [mixedDiff, diffStep]
theorem SegreLiftIntNum.proof : SegreLiftIntNum.Statement := by
  intro F _ K _ _ ι _ W _ β
  unfold intNum
  apply FieldNumbers.Relabel.eventualValue_congr
  intro c
  have key : ∀ M : Unit ⊕ K → ℤ, (∀ j, 0 ≤ M j) → (∀ k, β k ≤ M (Sum.inr k)) →
      mixedDiff ![IndefiniteRowSideFullHecke.Kleiman2.pullDeg β] (hilbFn (segreLift ι F W)) M =
        mixedDiff ![β] (hilbFn W) (fun k => M (Sum.inr k) + M (Sum.inl ())) := by
    intro M h0 hβ
    have h1 : ∀ j, 0 ≤ (M - IndefiniteRowSideFullHecke.Kleiman2.pullDeg β : Unit ⊕ K → ℤ) j := by
      intro j
      rcases j with _ | k
      · simpa [IndefiniteRowSideFullHecke.Kleiman2.pullDeg] using h0 (Sum.inl ())
      · simpa [IndefiniteRowSideFullHecke.Kleiman2.pullDeg] using hβ k
    rw [mixedDiff_single, mixedDiff_single, hilbFn_segreLift F W M h0,
      hilbFn_segreLift F W _ h1]
    congr 2
    funext k
    simp only [IndefiniteRowSideFullHecke.Kleiman2.pullDeg, Pi.sub_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
    ring
  rw [Filter.eventually_atTop, Filter.eventually_atTop]
  constructor
  · rintro ⟨M₀, hM₀⟩
    refine ⟨fun k => max (max (M₀ (Sum.inr k)) 0) (β k) + max (M₀ (Sum.inl ())) 0, fun n hn => ?_⟩
    have ha1 := le_max_left (M₀ (Sum.inl ())) 0
    have ha2 := le_max_right (M₀ (Sum.inl ())) 0
    have hb : ∀ k, M₀ (Sum.inr k) + max (M₀ (Sum.inl ())) 0 ≤ n k ∧
        0 + max (M₀ (Sum.inl ())) 0 ≤ n k ∧ β k + max (M₀ (Sum.inl ())) 0 ≤ n k := by
      intro k
      have := hn k
      have := le_max_left (max (M₀ (Sum.inr k)) 0) (β k)
      have := le_max_right (max (M₀ (Sum.inr k)) 0) (β k)
      have := le_max_left (M₀ (Sum.inr k)) 0
      have := le_max_right (M₀ (Sum.inr k)) 0
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    let M : Unit ⊕ K → ℤ := Sum.elim (fun _ => max (M₀ (Sum.inl ())) 0)
      (fun k => n k - max (M₀ (Sum.inl ())) 0)
    have hMn : (fun k => M (Sum.inr k) + M (Sum.inl ())) = n := by
      funext k
      simp [M]
    rw [← hMn, ← key M ?_ ?_]
    · apply hM₀
      intro j
      rcases j with _ | k
      · exact ha1
      · show M₀ (Sum.inr k) ≤ n k - max (M₀ (Sum.inl ())) 0
        linarith [(hb k).1]
    · intro j
      rcases j with _ | k
      · exact ha2
      · show 0 ≤ n k - max (M₀ (Sum.inl ())) 0
        linarith [(hb k).2.1]
    · intro k
      show β k ≤ n k - max (M₀ (Sum.inl ())) 0
      linarith [(hb k).2.2]
  · rintro ⟨N, hN⟩
    refine ⟨Sum.elim (fun _ => 0) (fun k => max (max (N k) 0) (β k)), fun M hM => ?_⟩
    have hMl : 0 ≤ M (Sum.inl ()) := hM (Sum.inl ())
    have hMr : ∀ k, max (max (N k) 0) (β k) ≤ M (Sum.inr k) := fun k => hM (Sum.inr k)
    have h0 : ∀ j, 0 ≤ M j := by
      intro j
      rcases j with _ | k
      · exact hMl
      · exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hMr k)
    have hβ : ∀ k, β k ≤ M (Sum.inr k) := fun k => le_trans (le_max_right _ _) (hMr k)
    rw [key M h0 hβ]
    apply hN
    intro k
    show N k ≤ M (Sum.inr k) + M (Sum.inl ())
    have := le_trans (le_trans (le_max_left (N k) 0) (le_max_left _ (β k))) (hMr k)
    linarith
example : intNum ℚ (segreLift (fun _ : Unit => Fin 2) ℚ ⊥) ![IndefiniteRowSideFullHecke.Kleiman2.pullDeg 1] =
    intNum ℚ (⊥ : Ideal (MRing (fun _ : Unit => Fin 2) ℚ)) ![1] :=
  SegreLiftIntNum.proof ℚ Unit (fun _ => Fin 2) ⊥ SegreLiftIntNum.hyps 1
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


