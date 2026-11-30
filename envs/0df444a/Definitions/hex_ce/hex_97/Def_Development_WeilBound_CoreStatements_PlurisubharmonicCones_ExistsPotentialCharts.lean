-- Prove2me | Definitions.hex_ce.hex_97.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPotentialCharts
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPotentialCharts
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T16:35:31.461347+00:00
-- url     : https://prove2.me/theorems/ce972177-354c-576b-8890-43aa16e425ab
-- title:
--   Exists Potential Charts
-- statement:
--   Definitions and structural lemmas for Exists Potential Charts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsPotentialCharts.lean

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_8c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartLocalAnalyticTrivializationStatement
import Definitions.hex_21.hex_8d.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContinuousAtOfHolo
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_79.hex_3d.Thm_LevelTowerAlt_Charts_sec_diff
import Theorems.hex_5a.hex_4c.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_good
import Theorems.hex_15.hex_29.Thm_ReciprocityTheory_AnForm_A_PshMean_isOpen_inter_preimage
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace LevelTowerAlt.Charts
open Filter Topology Metric Set
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart LocPot)
open GroundTheory.Heights₂.Heights.Regular (PotentialCharts)
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  {D : ComponentData II Ψ K J Ω W} {M : XModel D}
structure IsChartOf (M : XModel D) (γ : (Fin D.n → ℂ) → (Σ k, J k) → ℂ)
    (e : OpenPartialHomeomorph M.Xc (Fin D.n → ℂ)) : Prop where
  good : Good (mCoordIdeal D.y) γ
  target : e.target = ball 0 1
  symm : ∀ t, e.symm t = M.proj (γ t)
  compat : IsCompatChart M.atlas e
section One
variable {γ : (Fin D.n → ℂ) → (Σ k, J k) → ℂ} {e e' : OpenPartialHomeomorph M.Xc (Fin D.n → ℂ)}
theorem IsChartOf.mem_ball (h : IsChartOf M γ e) {x : M.Xc} (hx : x ∈ e.source) : e x ∈ ball (0 : Fin D.n → ℂ) 1 :=
  h.target ▸ e.map_source hx
theorem IsChartOf.sec (h : IsChartOf M γ e) (x : M.Xc) (hx : x ∈ e.source) :
    γ (e x) ∈ mcPts (mCoordIdeal D.y) ∧ M.proj (γ (e x)) = x :=
  ⟨h.good.mem _ (h.mem_ball hx), by rw [← h.symm, e.left_inv hx]⟩
theorem IsChartOf.holo (h : IsChartOf M γ e) (p : Σ k, J k) : M.atlas.HoloOn e.source fun x => γ (e x) p :=
  fun j y hy => analyticAt_pi_iff.1 ((h.good.an _ (h.mem_ball hy.2)).comp_of_eq ((h.compat j).1 y hy) rfl) p
theorem IsChartOf.q_smooth (h : IsChartOf M γ e) {ref : HermLine J} (hr : IsSmoothHerm ref) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => Real.log (ref.h (γ t))) e.target := by
  rw [h.target]
  exact (ContDiffOn.comp hr (h.good.an.contDiffOn_of_completeSpace.restrict_scalars ℝ)
    fun t ht => (h.good.mem t ht).1).log fun t ht => (ref.pos _ (h.good.mem t ht).1).ne'
theorem IsChartOf.closure_sub (h : IsChartOf M γ e) {r r' : ℝ} (hr : r < r') (hr' : r' ≤ 1) :
    closure (e.source ∩ e ⁻¹' ball 0 r) ⊆ e.source ∩ e ⁻¹' ball 0 r' := by
  have hs : closedBall (0 : Fin D.n → ℂ) r ⊆ e.target :=
    h.target ▸ closedBall_subset_ball (hr.trans_le hr')
  have hc : IsClosed (e.symm '' closedBall 0 r) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hs)).isClosed
  have hsub : e.source ∩ e ⁻¹' ball 0 r ⊆ e.symm '' closedBall 0 r :=
    fun x hx => ⟨e x, ball_subset_closedBall hx.2, e.left_inv hx.1⟩
  refine (closure_minimal hsub hc).trans ?_
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨e.map_target (hs ht), ?_⟩
  rw [mem_preimage, e.right_inv (hs ht)]
  exact closedBall_subset_ball hr ht
end One
noncomputable def famCharts {N : ℕ} (γ : Fin N → (Fin D.n → ℂ) → (Σ k, J k) → ℂ)
    (e : Fin N → OpenPartialHomeomorph M.Xc (Fin D.n → ℂ)) (h : ∀ j, IsChartOf M (γ j) (e j))
    (hcov : ∀ x, ∃ j, x ∈ (e j).source ∩ e j ⁻¹' ball 0 (1 / 4)) (ref : HermLine J) (hr : IsSmoothHerm ref) :
    PotentialCharts M.atlas where
  N := N
  chart := e
  compat j := (h j).compat
  target_subset j := (h j).target.subset
  mid j := (e j).source ∩ e j ⁻¹' ball 0 (1 / 2)
  inner j := (e j).source ∩ e j ⁻¹' ball 0 (1 / 4)
  isOpen_mid j := (e j).isOpen_inter_preimage isOpen_ball
  isOpen_inner j := (e j).isOpen_inter_preimage isOpen_ball
  closure_inner j := (h j).closure_sub (by norm_num) (by norm_num)
  closure_mid j := ((h j).closure_sub (r' := 1) (by norm_num) le_rfl).trans inter_subset_left
  cover := hcov
  th :=
    { U := fun x => (e (hcov x).choose).source
      isOpen_U := fun _ => OpenPartialHomeomorph.open_source _
      mem_U := fun x => (hcov x).choose_spec.1
      φ := fun x y => Real.log (ref.h (γ (hcov x).choose (e (hcov x).choose y))) }
  th_pot := ⟨fun x k => ((h _).q_smooth hr).comp
      (((h _).compat k).1.contDiffOn_of_completeSpace.restrict_scalars ℝ)
      fun _ hy => OpenPartialHomeomorph.map_source _ hy.2,
    fun x x' y hy => sec_diff M ref (OpenPartialHomeomorph.open_source _) (OpenPartialHomeomorph.open_source _)
      (h _).sec (h _).sec (h _).holo (h _).holo hy⟩
  q j t := Real.log (ref.h (γ j t))
  q_smooth j := (h j).q_smooth hr
  q_th j x y hy := by
    obtain ⟨V, hV, hyV, G, hG, he⟩ := sec_diff M ref (e j).open_source (e (hcov x).choose).open_source
      (h _).sec (h _).sec (h _).holo (h _).holo ⟨hy.2, hy.1⟩
    exact ⟨V, hV, hyV, G, hG, fun z hz => he z ⟨⟨hz.1.1, hz.2⟩, hz.1.2⟩⟩
end LevelTowerAlt.Charts
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)


