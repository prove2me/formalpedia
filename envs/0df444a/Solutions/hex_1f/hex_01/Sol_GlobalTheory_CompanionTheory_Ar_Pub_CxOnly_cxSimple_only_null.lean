-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Pub.CxOnly.cxSimple_only_null
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:33:42.050673+00:00
-- url     : https://prove2.me/submissions/4e3de524-3e74-4be0-9cc2-333c2a343ce7

import Mathlib
import Definitions.hex_17.hex_d9.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__PoincareLelong_e61d89ea90cf58ae
import Definitions.hex_cd.hex_cd.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__SheetDensityEqSetSheetDensity_cb85824e9bfdd8ba
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_d5.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CxPosDens
import Definitions.hex_a5.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CxSimple
import Definitions.hex_04.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SetFibreFiniteOfGoodProj
import Definitions.hex_77.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsSheetOnlyNull
import Definitions.hex_33.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCriticalFibreInfinite
import Definitions.hex_14.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetOnlyNull
import Definitions.hex_a7.hex_68.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_MemConePtsIffChartIdeal
import Definitions.hex_31.hex_00.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_VolumeNonsimpleFibresEqZero
import Theorems.hex_c0.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_Pub_CxOnly_piece_null
import Theorems.hex_09.hex_18.Thm_P2M_GroundTheory_Heights__Heights_CriticalFibreInfinite_proof_85acac545b44
import Theorems.hex_9e.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_ImplicitCurve_proof_a85e02a226ac
import Theorems.hex_23.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_HolomorphicFibreInfinite_proof_2a14330f99ea
import Theorems.hex_e3.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_PtsSheetOnlyNull_differentiableAt_proj_segre_36c3e8284232
import Theorems.hex_bb.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_PtsSheetOnlyNull_differentiableAt_ratio_f91644499ea4
import Theorems.hex_9a.hex_74.Thm_P2M_GroundTheory_Heights__Heights_PtsSheetOnlyNull_inv_smul_eq_cons_954153cdf7f0
import Theorems.hex_4e.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_PtsSheetOnlyNull_not_injective_of_coord_eventually_const_10457ccc6c95
import Theorems.hex_b6.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_PtsSheetOnlyNull_piece_null_9851f5e85d0d
import Theorems.hex_d8.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_PtsSheetOnlyNull_proof_ca1c1cb4046c
import Theorems.hex_39.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_PtsSheetOnlyNull_ratio_smul_cons_60856f0cf16b
import Theorems.hex_48.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_PtsSheetOnlyNull_segre_scaleBlock_71f3a993f711
import Theorems.hex_6d.hex_01.Thm_P2M_GroundTheory_Heights__Heights_PtsSheetOnlyNull_swapProj_apply_8d95c3de703d
import Theorems.hex_e6.hex_73.Thm_P2M_GroundTheory_Heights__Heights_Regular_RiemannExtensionSlices_proof_5560ddb795d4
import Theorems.hex_ea.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_SheetOnlyNull_proof_03186e126e60


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Pub GlobalTheory.CompanionTheory.Ar.Pub.CxOnly
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Pub.CxInt GlobalTheory.CompanionTheory.Ar.Pub.CxComp Filter Topology
open ReciprocityTheory.AnForm.R (conePts)
open GroundTheory.Heights₂.Heights.PtsSheetOnlyNull (ratio inv_smul_eq_cons ratio_smul_cons segre_scaleBlock
  differentiableAt_proj_segre differentiableAt_ratio swapProj swapProj_apply
  not_injective_of_coord_eventually_const)
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {e : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Pub.CxOnly
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (Q : Ideal (MRingOver ℂ ι)) (e : ℕ) (Ψ Ψ' : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)),
    IsCxVar Q e → IsSetGoodProj (conePts Q) Ψ → IsSetGoodProj (conePts Q) Ψ' →
    volume {y : Fin e → ℂ | ∃ w ∈ setFibre (conePts Q) Ψ y, cxSimple (conePts Q) Ψ w ∧
      ¬ cxSimple (conePts Q) Ψ' ((Ψ' w 0)⁻¹ • w)} = 0 := by
  intro K _ ι _ Q e Ψ Ψ' hP hΨ hΨ'
  classical
  have hloc : ∀ p : (Fin e → ℂ) × (((k : K) → ι k) → ℂ), ∃ (γ : (Fin e → ℂ) → (Σ k, ι k) → ℂ)
      (O : Set ((Fin e → ℂ) × (((k : K) → ι k) → ℂ))), IsOpen O ∧
      (∀ q ∈ O, (DifferentiableAt ℂ γ q.1 ∧ γ q.1 ∈ conePts Q ∧ Ψ (segre (γ q.1)) = Fin.cons 1 q.1) ∧
        (q.2 ∈ setFibre (conePts Q) Ψ q.1 → q.2 = segre (γ q.1))) ∧
      (p.2 ∈ setFibre (conePts Q) Ψ p.1 → cxSimple (conePts Q) Ψ p.2 → p ∈ O) := by
    intro p
    by_cases hp : p.2 ∈ setFibre (conePts Q) Ψ p.1 ∧ cxSimple (conePts Q) Ψ p.2
    · obtain ⟨hpf, y0, γ, ⟨hseg, hsh⟩, hun⟩ := hp
      have hy0 : y0 = p.1 := by
        obtain ⟨z, -, -, hΨz⟩ := hpf
        have h1 := hsh.self_of_nhds.2.2
        rw [hseg, hΨz] at h1
        funext i
        have hi := congrFun h1 i.succ
        simp only [Fin.cons_succ] at hi
        exact hi.symm
      subst hy0
      have hev : ∀ᶠ q in 𝓝 (p.1, p.2),
          (DifferentiableAt ℂ γ q.1 ∧ γ q.1 ∈ conePts Q ∧ Ψ (segre (γ q.1)) = Fin.cons 1 q.1) ∧
            (q.2 ∈ setFibre (conePts Q) Ψ q.1 → q.2 = segre (γ q.1)) :=
        ((continuous_fst.tendsto (p.1, p.2)).eventually hsh).and hun
      obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.1 hev
      exact ⟨γ, O, hOo, hO, fun _ _ => hpO⟩
    · exact ⟨fun _ _ => 0, ∅, isOpen_empty, by simp, fun h1 h2 => absurd ⟨h1, h2⟩ hp⟩
  choose γ O hOo hO hpO using hloc
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable O hOo
  refine measure_mono_null ?_ ((measure_biUnion_null_iff hTc).2 fun p _ =>
    piece_null GroundTheory.Heights₂.Heights.CriticalFibreInfinite.proof hP hΨ' (hOo p) (hO p))
  rintro y ⟨w, hwf, hws, hwn⟩
  have hmem : (y, w) ∈ ⋃ p ∈ T, O p := hTU ▸ Set.mem_iUnion.2 ⟨(y, w), hpO (y, w) hwf hws⟩
  obtain ⟨p, hpT, hyw⟩ := Set.mem_iUnion₂.1 hmem
  have hw : w = segre (γ p y) := ((hO p) (y, w) hyw).2 hwf
  subst hw
  exact Set.mem_biUnion hpT ⟨hyw, hwn⟩
end GlobalTheory.CompanionTheory.Ar.Pub.CxOnly
