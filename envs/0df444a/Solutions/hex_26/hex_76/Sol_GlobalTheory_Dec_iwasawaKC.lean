-- Prove2me | solution 1 for GlobalTheory.Dec.iwasawaKC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:04:59.476261+00:00
-- url     : https://prove2.me/submissions/1dd147f7-b3f1-453c-a84c-a39710fd6f0d

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_02.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompComplexifiedMaxCompact
import Theorems.hex_c0.hex_e3.Thm_GlobalTheory_Dec_IwKC_isUnit_iff_lo
import Theorems.hex_d7.hex_f8.Thm_GlobalTheory_Dec_IwKC_decomp_unique
import Theorems.hex_1e.hex_95.Thm_GlobalTheory_Dec_IwKC_exists_decomp
import Theorems.hex_7a.hex_01.Thm_GlobalTheory_Dec_IwKC_continuous_of_closed_graph
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Matrix Formalism.REAL
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec
open IwKC
namespace GlobalTheory.Dec
theorem _root_.solution : IwasawaKC := by
  intro n ε
  classical
  have := Complex.orderClosedTopology
  have key : ∀ y ∈ KC ε, ∃ k b : Matrix (Fin n) (Fin n) ℂ,
      k ∈ Kset ε ∧ b ∈ KC ε ∧ IsLo b ∧ (∀ l, 0 < b l l) ∧ y = k * b :=
    fun y hy => exists_decomp ε hy
  choose! κ β hκ using key
  have hβ : ∀ y ∈ KC ε, β y = (κ y)ᴴ * y := by
    intro y hy
    obtain ⟨hk, -, -, -, hy'⟩ := hκ y hy
    have hu : star (κ y) * κ y = 1 := Matrix.mem_unitaryGroup_iff'.mp hk.1
    rw [show (κ y)ᴴ * y = (κ y)ᴴ * (κ y * β y) by rw [← hy'], ← Matrix.mul_assoc,
      ← Matrix.star_eq_conjTranspose, hu, Matrix.one_mul]
  have unitK : ∀ k ∈ Kset ε, IsUnit k := fun k hk =>
    (Matrix.isUnit_iff_isUnit_det k).2 (IsUnit.of_mul_eq_one (star k).det
      (by rw [← Matrix.det_mul, Matrix.mem_unitaryGroup_iff.mp hk.1, Matrix.det_one]))
  have unitKh : ∀ k ∈ Kset ε, IsUnit kᴴ := fun k hk =>
    (Matrix.isUnit_iff_isUnit_det kᴴ).2 (IsUnit.of_mul_eq_one k.det
      (by rw [← Matrix.det_mul, ← Matrix.star_eq_conjTranspose,
        Matrix.mem_unitaryGroup_iff'.mp hk.1, Matrix.det_one]))

  have hKc : IsCompact (Kset ε) := by
    have hB := isCompact_univ_pi fun _ : Fin n =>
      isCompact_univ_pi fun _ : Fin n => isCompact_closedBall (0 : ℂ) 1
    refine IsCompact.of_isClosed_subset hB ?_ ?_
    · have e : Kset ε = {g : Matrix (Fin n) (Fin n) ℂ | star g * g = 1 ∧ g * star g = 1} ∩
          {g | g * Jm ε = Jm ε * g} := by
        ext g
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨Matrix.mem_unitaryGroup_iff'.mp h1, Matrix.mem_unitaryGroup_iff.mp h1⟩, h2⟩
        · rintro ⟨⟨h1, -⟩, h2⟩
          exact ⟨Matrix.mem_unitaryGroup_iff'.mpr h1, h2⟩
      rw [e, Set.ofPred_and]
      exact ((isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
        (isClosed_eq (continuous_id.mul continuous_star) continuous_const)).inter
        (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id))
    · intro g hg
      exact Set.mem_univ_pi.mpr fun i => Set.mem_univ_pi.mpr fun j =>
        mem_closedBall_zero_iff.mpr (entry_norm_bound_of_unitary hg.1 i j)
  have : CompactSpace (Kset ε) := isCompact_iff_compactSpace.mp hKc

  let F : KC ε → Kset ε := fun y => ⟨κ y, (hκ y y.2).1⟩
  have hT : IsClosed {m : Matrix (Fin n) (Fin n) ℂ | IsLo m ∧ ∀ l, 0 ≤ m l l} := by
    have e : {m : Matrix (Fin n) (Fin n) ℂ | IsLo m ∧ ∀ l, 0 ≤ m l l} =
        (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {m : Matrix (Fin n) (Fin n) ℂ | m i j = 0}) ∩
          ⋂ l : Fin n, {m : Matrix (Fin n) (Fin n) ℂ | 0 ≤ m l l} := by
      ext m
      simp [IsLo]
    rw [e]
    exact (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (continuous_id.matrix_elem i j) continuous_const).inter
      (isClosed_iInter fun l => isClosed_le continuous_const (continuous_id.matrix_elem l l))
  have hcm : Continuous fun p : KC ε × Kset ε =>
      ((p.2 : Matrix (Fin n) (Fin n) ℂ)ᴴ * (p.1 : Matrix (Fin n) (Fin n) ℂ)) :=
    ((continuous_subtype_val.comp continuous_snd).matrix_conjTranspose).matrix_mul
      (continuous_subtype_val.comp continuous_fst)
  have hgraph : IsClosed {p : KC ε × Kset ε | p.2 = F p.1} := by
    have e : {p : KC ε × Kset ε | p.2 = F p.1} =
        (fun p : KC ε × Kset ε => ((p.2 : Matrix (Fin n) (Fin n) ℂ)ᴴ * (p.1 : Matrix (Fin n) (Fin n) ℂ))) ⁻¹'
          {m : Matrix (Fin n) (Fin n) ℂ | IsLo m ∧ ∀ l, 0 ≤ m l l} := by
      ext ⟨⟨y, hy⟩, ⟨k, hk⟩⟩
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · intro hp
        have hk' : k = κ y := congrArg Subtype.val hp
        rw [hk', ← hβ y hy]
        obtain ⟨-, -, hb, hpos, -⟩ := hκ y hy
        exact ⟨hb, fun l => (hpos l).le⟩
      · rintro ⟨hlo, hnn⟩
        have hyk : y = k * (kᴴ * y) := by
          rw [← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hk.1,
            Matrix.one_mul]
        have hub : IsUnit (kᴴ * y) := (unitKh k hk).mul hy.1
        have hne := (isUnit_iff_lo hlo).1 hub
        have hpos : ∀ l, 0 < (kᴴ * y) l l := fun l => lt_of_le_of_ne (hnn l) (hne l).symm
        obtain ⟨hk1, -, hb1, hp1, hy1⟩ := hκ y hy
        have := (decomp_unique hk1.1 hk.1 hb1 hlo hp1 hpos (hy1.symm.trans hyk)).1
        exact Subtype.ext this.symm
    rw [e]
    exact hT.preimage hcm
  have hF : Continuous F := continuous_of_closed_graph hgraph
  have hcont : ContinuousOn κ (KC ε) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp hF
  refine ⟨κ, β, fun y hy => hκ y hy, hcont, ?_, ?_⟩
  · refine ContinuousOn.congr ?_ hβ
    exact (continuous_id.matrix_conjTranspose.comp_continuousOn hcont).mul continuousOn_id
  · intro k hk b hbK hb hp
    have hkb : k * b ∈ KC ε := by
      refine ⟨(unitK k hk).mul hbK.1, ?_⟩
      rw [Matrix.mul_assoc, hbK.2, ← Matrix.mul_assoc, hk.2, Matrix.mul_assoc]
    obtain ⟨hk', -, hb', hp', he⟩ := hκ _ hkb
    exact decomp_unique hk'.1 hk.1 hb' hb hp' hp he.symm
end GlobalTheory.Dec
