-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.continuousOn_annNormR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:09:10.773269+00:00
-- url     : https://prove2.me/submissions/9d7c88b0-cef8-4c91-bb8f-9f770bfdff7a

import Mathlib
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_09.hex_92.Def_GroundTheory_PAdicHodge_BCrisNewtonApprox
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Theorems.hex_66.hex_aa.Thm_GroundTheory_PAdicHodge_TeichLift_annNormR_of_mem
import Theorems.hex_e6.hex_a2.Thm_GroundTheory_PAdicHodge_TeichLift_continuousOn_gaussNorm_coreVal
import Theorems.hex_af.hex_e3.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_add_le
import Theorems.hex_91.hex_be.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_coe
import Theorems.hex_df.hex_fa.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_nonneg
import Theorems.hex_8e.hex_0a.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_sub_le
import Theorems.hex_f5.hex_e8.Thm_GroundTheory_PAdicHodge_TeichLift_coeAnn_apply
import Theorems.hex_b4.hex_6f.Thm_GroundTheory_PAdicHodge_TeichLift_exists_coeAnn_near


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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (x : T.Ann ρ0 σ0) :
    ContinuousOn (T.annNormR x) (Set.Icc (σ0 : ℝ) ρ0) := by
  intro s hs
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨b, hb⟩ := T.exists_coeAnn_near x (show 0 < ε / 3 by positivity)
  have hc := T.continuousOn_gaussNorm_coreVal (T.coreOf ρ0 σ0 b) s hs
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousWithinAt_iff.1 hc (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun {s'} hs' hd => ?_⟩
  have key : ∀ r : AnnRad ρ0 σ0, |T.annNorm ρ0 σ0 r x -
      gaussNorm (T.coeffB (T.coreVal ρ0 σ0 (T.coreOf ρ0 σ0 b))) r| < ε / 3 := by
    intro r
    rw [← annNorm_coe, ← coeAnn_apply]
    have h1 := T.annNorm_sub_le r x (x - T.coeAnn b)
    have h2 := T.annNorm_add_le r (x - T.coeAnn b) (T.coeAnn b)
    rw [sub_sub_cancel] at h1
    rw [sub_add_cancel] at h2
    have h3 := hb r
    rw [abs_sub_lt_iff]
    constructor
    · rcases le_max_iff.1 h2 with h | h
      · linarith [T.annNorm_nonneg r (T.coeAnn b)]
      · linarith [T.annNorm_nonneg r (x - T.coeAnn b)]
    · rcases le_max_iff.1 h1 with h | h
      · linarith [T.annNorm_nonneg r x]
      · linarith [T.annNorm_nonneg r x]
  have k1 := key ⟨s', hs'⟩
  have k2 := key ⟨s, hs⟩
  have k3 := hδc hs' hd
  rw [Real.dist_eq] at k3 ⊢
  rw [annNormR_of_mem T x ⟨s', hs'⟩, annNormR_of_mem T x ⟨s, hs⟩]
  set A := T.annNorm ρ0 σ0 ⟨s', hs'⟩ x
  set D := T.annNorm ρ0 σ0 ⟨s, hs⟩ x
  set B := gaussNorm (T.coeffB (T.coreVal ρ0 σ0 (T.coreOf ρ0 σ0 b))) s'
  set C := gaussNorm (T.coeffB (T.coreVal ρ0 σ0 (T.coreOf ρ0 σ0 b))) s
  have e1 := abs_sub_le A B D
  have e2 := abs_sub_le B C D
  have e3 : |C - D| < ε / 3 := by rw [abs_sub_comm]; exact k2
  linarith
end GroundTheory.PAdicHodge.TeichLift
