-- Prove2me | solution 1 for GlobalTheory.Mass.DetNat.latDetH_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:20:24.054563+00:00
-- url     : https://prove2.me/submissions/863ce6e4-7272-43a1-aa7e-dd1af24972c8

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodula
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeLatIn
import Definitions.hex_ff.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsSquareIdxNOfCovBy
import Theorems.hex_8b.hex_94.Thm_GlobalTheory_Mass_DetNat_isSquare_disc
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_43.hex_88.Thm_Formalism_HermitianLatticesTheory_dualBasic_mem_dual
import Theorems.hex_6d.hex_1a.Thm_Formalism_HermitianLatticesTheory_dualLattice
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_87.hex_28.Thm_GlobalTheory_Mass_DetAgree_genIdxH_eq_idxN
import Theorems.hex_c0.hex_01.Thm_GlobalTheory_Mass_DiscOrder_idxN_ne_zero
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


section
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S.Lat GlobalTheory.Mass GlobalTheory.Mass.DiscOrder Formalism.HermitianLatticesTheory
open scoped Classical
namespace GlobalTheory.Mass.DetNat
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
private theorem star_algebraMap_mem_range' (r : 𝓞 K) :
    star (algebraMap (𝓞 K) K r) ∈ Set.range (algebraMap (𝓞 K) K) := by
  have hi : IsIntegral ℤ (star (algebraMap (𝓞 K) K r)) := by
    have := (NumberField.RingOfIntegers.isIntegral_coe r).map (starRingEnd K).toIntAlgHom
    simpa [starRingEnd_apply] using this
  exact ⟨⟨_, hi⟩, rfl⟩
end GlobalTheory.Mass.DetNat
end

set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S.Lat GlobalTheory.Mass GlobalTheory.Mass.DiscOrder Formalism.HermitianLatticesTheory
open scoped Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.DetNat
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.Mass.DetNat
theorem _root_.solution (h : V →ₗ⋆[K] V →ₗ[K] K) (hs : h.IsSymm) (ha : ∀ x, h x x = 0 → x = 0)
    (hP : ∀ P : HeightOneSpectrum (𝓞 K), conjIdeal (K := K) P.asIdeal = P.asIdeal →
      IsSquare (Ideal.absNorm P.asIdeal)) (M : Submodule (𝓞 K) V) (hM : M.FG) (hle : M ≤ dualInH h M) :
    ∃ de : ℕ, 1 ≤ de ∧ latDetH h M = de := by
  have hstar : ∀ r : 𝓞 K, star (algebraMap (𝓞 K) K r) ∈ Set.range (algebraMap (𝓞 K) K) :=
    star_algebraMap_mem_range'

  set U : Submodule K V := Submodule.span K (M : Set V) with hU
  have hMU : ∀ m ∈ M, m ∈ U := fun m hm => Submodule.subset_span hm
  let φ : U →ₗ[𝓞 K] V := U.subtype.restrictScalars (𝓞 K)
  have hφ : Function.Injective φ := fun a b hab => Subtype.ext hab
  let g : U →ₗ⋆[K] U →ₗ[K] K := h.domRestrict₁₂ U U
  have hgs : g.IsSymm := hs.domRestrict U
  have hgn : g.Nondegenerate := by
    unfold LinearMap.Nondegenerate LinearMap.SeparatingLeft LinearMap.SeparatingRight
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · exact Submodule.coe_eq_zero.1 (ha _ (hx x))
    · exact Submodule.coe_eq_zero.1 (ha _ (hx x))
  set MU : Submodule (𝓞 K) U := M.comap φ with hMUdef
  have hmapMU : MU.map φ = M := by
    rw [hMUdef, Submodule.map_comap_eq]
    refine inf_eq_right.2 ?_
    intro m hm
    exact LinearMap.mem_range.2 ⟨⟨m, hMU m hm⟩, rfl⟩
  have hMUl : Submodule.IsLattice K MU := by
    refine ⟨?_, ?_⟩
    · exact Submodule.fg_of_fg_map_injective φ hφ (hmapMU ▸ hM)
    · apply Submodule.map_injective_of_injective (f := U.subtype) Subtype.val_injective
      rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span]
      conv_rhs => rw [hU]
      congr 1
      ext v
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact hu
      · intro hv
        exact ⟨⟨v, hMU v hv⟩, hv, rfl⟩
  have hMUint : MU ≤ dual g MU := by
    intro x hx
    rw [Formalism.HermitianLatticesTheory.dualBasic_mem_dual]
    intro y hy
    have hxD : (x : V) ∈ dualInH h M := hle hx
    unfold Formalism.MainNotions.S.Lat.dualInH at hxD
    exact (Formalism.HermitianLatticesTheory.dualBasic_mem_dual h M _).1 (Submodule.mem_inf.1 hxD).1 _ hy
  have hDU := Formalism.HermitianLatticesTheory.dualLattice (𝓞 K) K U g hgs hgn hstar MU hMUl
  have hsq := isSquare_disc (K := K) (V := U) g hgs hgn hP _ MU hMUl hMUint rfl

  have hidx : idxN (dual g MU) MU = idxN (dualInH h M) M := by
    unfold GlobalTheory.Mass.idxN
    have h1 : MU.toAddSubgroup = M.toAddSubgroup.comap φ.toAddMonoidHom :=
      AddSubgroup.ext fun _ => Iff.rfl
    have h2 : (dual g MU).toAddSubgroup.map φ.toAddMonoidHom = (dualInH h M).toAddSubgroup := by
      ext v
      simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, LinearMap.toAddMonoidHom_coe]
      constructor
      · rintro ⟨u, hu, rfl⟩
        unfold Formalism.MainNotions.S.Lat.dualInH
        refine Submodule.mem_inf.2 ⟨?_, u.2⟩
        rw [Formalism.HermitianLatticesTheory.dualBasic_mem_dual]
        intro m hm
        exact (Formalism.HermitianLatticesTheory.dualBasic_mem_dual g MU u).1 hu ⟨m, hMU m hm⟩ hm
      · intro hv
        unfold Formalism.MainNotions.S.Lat.dualInH at hv
        obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.1 hv
        refine ⟨⟨v, hv2⟩, ?_, rfl⟩
        rw [Formalism.HermitianLatticesTheory.dualBasic_mem_dual]
        intro y hy
        exact (Formalism.HermitianLatticesTheory.dualBasic_mem_dual h M v).1 hv1 y hy
    rw [h1, AddSubgroup.relIndex_comap, h2]
  have hne : idxN (dual g MU) MU ≠ 0 := GlobalTheory.Mass.DiscOrder.idxN_ne_zero hMUl hDU.1.fg
  rw [hidx] at hsq hne
  obtain ⟨r, hr⟩ := hsq
  have hgen := GlobalTheory.Mass.DetAgree.genIdxH_eq_idxN hle hne
  refine ⟨r, Nat.one_le_iff_ne_zero.2 fun h0 => hne (by simp [hr, h0]), ?_⟩
  unfold Formalism.MainNotions.S.Lat.latDetH
  rw [hgen, hr]
  push_cast
  exact Real.sqrt_mul_self (Nat.cast_nonneg r)
end GlobalTheory.Mass.DetNat
