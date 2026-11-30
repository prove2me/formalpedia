-- Prove2me | Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T06:55:41.93777+00:00
-- url     : https://prove2.me/theorems/618898a6-6bfc-50cb-ad1a-a17bcb705d86
-- title:
--   Measure Preserving Of Ball
-- statement:
--   Definitions and structural lemmas for Measure Preserving Of Ball, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingOfBall.lean

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_ec.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSmulMemOfMemSpanFraction
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_42.Thm_GlobalTheory_mem_prodLpLattice
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.mem_prodLpLattice
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
noncomputable section
namespace GlobalTheory.HomCovolume
section General
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
def HasCov (μ : Measure V) (L : Submodule ℤ V) (c : ℝ) : Prop :=
  ∃ _ : DiscreteTopology L, IsZLattice ℝ L ∧ ZLattice.covolume L μ = c
theorem HasCov.existsUnique_lattice_translate_mem_fundamentalDomain {κ : Type} [Finite κ] (L : Submodule ℤ V) [DiscreteTopology L]
    [IsZLattice ℝ L] (b : Module.Basis κ ℤ L) (x : V) :
    ∃! a : V, a ∈ L ∧ a + x ∈ ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L) := by
  have hspan := b.ofZLatticeBasis_span ℝ L
  obtain ⟨⟨a, ha⟩, h1, h2⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain (b.ofZLatticeBasis ℝ L) x
  refine ⟨a, ⟨hspan ▸ ha, by simpa [Submodule.vadd_def, vadd_eq_add] using h1⟩, ?_⟩
  rintro a' ⟨ha', h'⟩
  have := h2 ⟨a', hspan.symm ▸ ha'⟩ (by simpa [Submodule.vadd_def, vadd_eq_add] using h')
  exact congrArg Subtype.val this
theorem HasCov.pi {ι : Type} [Fintype ι] {μ : Measure V} [μ.IsAddHaarMeasure] {L : ι → Submodule ℤ V}
    {c : ι → ℝ} (h : ∀ i, HasCov μ (L i) (c i)) :
    HasCov (Measure.pi fun _ : ι => μ) (Submodule.pi Set.univ L) (∏ i, c i) := by
  choose hd hz hcov using h
  classical

  have hD : DiscreteTopology (Submodule.pi Set.univ L) := by
    let f : Submodule.pi Set.univ L → ∀ i, L i := fun g i => ⟨g.1 i, g.2 i (Set.mem_univ i)⟩
    have hf : Continuous f := continuous_pi fun i =>
      ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
    have hinj : Function.Injective f := by
      intro g g' hg
      ext i
      exact congrArg Subtype.val (congrFun hg i)
    exact DiscreteTopology.of_continuous_injective hf hinj

  have hZ : IsZLattice ℝ (Submodule.pi Set.univ L) := by
    refine ⟨?_⟩
    refine eq_top_iff.mpr fun x _ => ?_
    rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hx : x i ∈ Submodule.span ℝ (L i : Set V) := by
      rw [(hz i).span_top]
      trivial
    generalize x i = y at hx ⊢
    induction hx using Submodule.span_induction with
    | mem y hy =>
      refine Submodule.subset_span fun k _ => ?_
      by_cases hk : k = i
      · subst hk
        simpa using hy
      · simp [hk]
    | zero => simp
    | add y z _ _ hy hz' =>
      rw [Pi.single_add]
      exact Submodule.add_mem _ hy hz'
    | smul a y _ hy =>
      rw [Pi.single_smul']
      exact Submodule.smul_mem _ a hy
  refine ⟨hD, hZ, ?_⟩

  let b := fun i => Module.Free.chooseBasis ℤ (L i)
  let F := fun i => ZSpan.fundamentalDomain ((b i).ofZLatticeBasis ℝ (L i))
  have hmeas : MeasurableSet (Set.univ.pi F) :=
    MeasurableSet.univ_pi fun i => ZSpan.fundamentalDomain_measurableSet _
  have hfd : IsAddFundamentalDomain (Submodule.pi Set.univ L) (Set.univ.pi F)
      (Measure.pi fun _ : ι => μ) := by
    refine IsAddFundamentalDomain.mk' hmeas.nullMeasurableSet fun x => ?_
    choose a ha hu using fun i => HasCov.existsUnique_lattice_translate_mem_fundamentalDomain (L i) (b i) (x i)
    refine ⟨⟨a, fun i _ => (ha i).1⟩, ?_, ?_⟩
    · simp only [Submodule.vadd_def, vadd_eq_add, Set.mem_univ_pi]
      exact fun i => (ha i).2
    · rintro ⟨g, hg⟩ hgx
      simp only [Submodule.vadd_def, vadd_eq_add, Set.mem_univ_pi] at hgx
      ext i
      exact hu i (g i) ⟨hg i (Set.mem_univ i), hgx i⟩
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ hfd, measureReal_def, Measure.pi_pi,
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hcov i, ZLattice.covolume_eq_measure_fundamentalDomain (L i) μ
    (ZLattice.isAddFundamentalDomain (b i) μ), measureReal_def]
end General
section Jac
end Jac
theorem haar_two (ι κ : Type) [Fintype ι] [Fintype κ] : (volume : Measure (ι → κ → ℂ)).IsAddHaarMeasure := by
  have h : ∀ _ : ι, (volume : Measure (κ → ℂ)).IsAddHaarMeasure := fun _ => inferInstance
  exact Measure.pi.isAddHaarMeasure _
attribute [local instance] haar_two
theorem haar_three (ι κ κ' : Type) [Fintype ι] [Fintype κ] [Fintype κ'] :
    (volume : Measure (ι → κ → κ' → ℂ)).IsAddHaarMeasure := by
  have h : ∀ _ : ι, (volume : Measure (κ → κ' → ℂ)).IsAddHaarMeasure := fun _ => haar_two κ κ'
  exact Measure.pi.isAddHaarMeasure _
attribute [local instance] haar_three
section NF
variable (E : Type) [Field E] [NumberField E]
end NF
section Main
variable (E : Type) [Field E] [NumberField E]
end Main
end GlobalTheory.HomCovolume


