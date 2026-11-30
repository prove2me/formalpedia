-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.Tools.tHor_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:35:01.681974+00:00
-- url     : https://prove2.me/submissions/ca035d35-876c-47e9-a713-e6c66f3461bd

import Mathlib
import Definitions.hex_fa.hex_a2.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalClauseOfFrobeniusHyps
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_72.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSDivMem
import Definitions.hex_06.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMulVBFilCris
import Definitions.hex_d5.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowerCongruenceOfAdmitted
import Theorems.hex_f6.hex_af.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_levB_smul
import Theorems.hex_7d.hex_b4.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_levB_add
import Theorems.hex_da.hex_c5.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_laurentBounded_zero_of_trivial_twist
import Theorems.hex_5a.hex_32.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_LB_iter
import Theorems.hex_04.hex_34.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools_chain__6efe325b8c4b
import Theorems.hex_80.hex_9d.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_chain_mul
import Theorems.hex_af.hex_ed.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_smulS_sum
import Theorems.hex_91.hex_a9.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_LB_sum
import Theorems.hex_96.hex_18.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_LB_smulS_X
import Theorems.hex_b6.hex_5f.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_smulS_single
import Theorems.hex_64.hex_f4.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_key_idJ
import Theorems.hex_8e.hex_c7.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools__pow_smulA_8bb970f58dc7
import Theorems.hex_08.hex_f6.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools_lev___dvd_e7860fafde0f
import Theorems.hex_61.hex_94.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_expH
import Theorems.hex_32.hex_bc.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_smulS_lpow
import Theorems.hex_11.hex_22.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_iter_add
import Theorems.hex_6c.hex_0f.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_iter_single
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_8f.hex_6e.Thm_Formalism_KernelCokernelLengths_TorsionKernelSumLemmas_single
import Theorems.hex_30.hex_01.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_InMN_zero
import Theorems.hex_8d.hex_05.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_lin_id
import Theorems.hex_96.hex_4a.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_natCast_pow_smul_sub_sum_eq
import Theorems.hex_01.hex_5d.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_p_power_smul_sub_sum
import Theorems.hex_ef.hex_0e.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_add
import Theorems.hex_51.hex_a5.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_mono
import Theorems.hex_41.hex_54.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_smulS
import Theorems.hex_36.hex_e8.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_add
import Theorems.hex_dc.hex_dc.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_mul
import Theorems.hex_fc.hex_9e.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_expRing_of
import Theorems.hex_58.hex_7c.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_p_ne_zero_LL
import Theorems.hex_1f.hex_f5.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_smulS_comm
import Theorems.hex_d3.hex_57.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_smulS_inj
import Theorems.hex_af.hex_aa.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_le
import Theorems.hex_a0.hex_a9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_trans
import Theorems.hex_d2.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PStep_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_75.hex_6a.Thm_Formalism_MainNotions_WachCoordinates_Br_finrank_one_of_bij
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_41.hex_89.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools____lA_fdf669dfd9f5
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.Tools
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    {W : LocWach PD LL O v n}
    {Zl Ai : Type} [CommRing Zl] [CommRing Ai] [Algebra Zl O] [Algebra Zl Ai]
    {RW : Type} [CommRing RW] [Algebra O RW] {inclR : (O ⊗[Zl] Ai) →ₐ[O] RW} {φR : RW →ₐ[O] RW}
    {gR : G → (RW →ₐ[O] RW)} {πA : O ⊗[Zl] Ai} {E : EtTie W (O ⊗[Zl] Ai) RW inclR φR gR πA}
    {ιdR : Ai →+* BdR} {p1 : Ai} {tS zS : BdR}
open Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.SatW
variable (C : CmpTie W E ιdR p1 tS zS)
namespace Formalism.MainNotions.CrystallineLiftingInputs.Tools
theorem _root_.solution (Ct : CmpTie W E ιdR p1 tS zS) (hinj : Function.Injective (algebraMap O LL))
    {Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop} (h4 : Formalism.MainNotions.DeltaInvariantLattices.P4W W Pt) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    (hχ : Formalism.MainNotions.LiftingTheory.CaseA W → ∀ N : ℕ, 0 < N → (((W.χΓ W.gam) ^ N : Oˣ) : O) ≠ 1) :
    THor W := by
  intro hA hl j M X σ hc T hT i w z hw hwI htr ζ R k a hk hζR
  have hs : W.s = 1 := hA.2.1
  have hp := p_ne_zero_LL W
  obtain ⟨hR, -⟩ := (h9 T hT hA.2.1 hA.2.2).2.2 (finrank_one_of_bij hA.1)
  have hj1 : 1 ≤ j := by rcases hc with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> omega
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hζ : ζ = 1 ∨ IsPrimitiveRoot ζ PD.p := hζR.elim (fun h => Or.inr h.1) (fun h => Or.inl h.1)
  obtain ⟨hDL, -, -⟩ := hwI
  obtain ⟨cc, r, s, ⟨hc0, hcc, hser⟩, hrs, hz⟩ := htr
  obtain ⟨jj, ν, hν, -, hνe⟩ := hser (max M X + 1)
  have hl1 : (0 : ℝ) ≤ (PD.p : ℝ) - 1 := by
    have : (11 : ℝ) ≤ PD.p := by exact_mod_cast hl
    linarith
  have heK : ∀ y ∈ Finset.range (max M X + 1), eY PD.p y ≤ eY PD.p (max M X + 1) := by
    intro y hy
    apply Nat.ceil_mono
    apply div_le_div_of_nonneg_right _ hl1
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast (Finset.mem_range.1 hy).le
  have hJe : ∀ y ∈ Finset.range (max M X + 1), eY PD.p y ≤ jj + eY PD.p (max M X + 1) :=
    fun y hy => (heK y hy).trans (Nat.le_add_left _ _)
  obtain ⟨h, hhdef⟩ : ∃ h : W.DD T, h = ((PD.p : ℕ) : LetA O n) ^ (jj + eY PD.p (max M X + 1)) • w -
      ∑ y ∈ Finset.range (max M X + 1), ((PD.p : ℕ) : LetA O n) ^
        (jj + eY PD.p (max M X + 1) - eY PD.p y) • (W.π₀ ^ y • cc y) := ⟨_, rfl⟩
  have hhN : h ∈ W.N T := by
    rw [hhdef]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hw) (Submodule.sum_mem _ fun y _ =>
      Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hcc y).2))
  have hγh : W.γ T h - h = W.π₀ ^ (max M X + 1) • ν := by
    have hs' : ∀ y ∈ Finset.range (max M X + 1),
        jj + (eY PD.p (max M X + 1) - eY PD.p y) = jj + eY PD.p (max M X + 1) - eY PD.p y :=
      fun y hy => by have := heK y hy; omega
    rw [← hνe, hhdef, lin_id (W.γ T) γ'_lA, natCast_pow_smul_sub_sum_eq, p_power_smul_sub_sum]
    congr 1
    exact Finset.sum_congr rfl fun y hy => by rw [hs' y hy]
  obtain ⟨hEh0, hEhK, hEh00⟩ := expH Ct hA hR hinj (hχ hA) (h4 T hT) hT i (max M X + 1) w hw hDL.1 cc hc0
    (fun y => (hcc y).2) (jj + eY PD.p (max M X + 1)) (eY PD.p) h hhdef hhN ν hν hγh
  have hφiter : ∀ (m : ℕ) (c : LL) (x : T.V ⊗[Qp] B),
      (φVB PD (LL := LL) (V := T.V))^[m] (c • x) = c • (φVB PD (LL := LL) (V := T.V))^[m] x := by
    intro m c x
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']
  obtain ⟨bh, hbh, hbh0, hEh'⟩ := chainζ Ct hA hR hT i ⟨h, hhN⟩ j' ζ hζ
  choose bc hbc hbc0 hEc using fun y => chainζ Ct hA hR hT i ⟨cc y, (hcc y).2⟩ j' ζ hζ
  obtain ⟨Bb, hBb⟩ : ∃ Bb : LetA O n, Bb = (∏ y ∈ Finset.range (max M X + 1), bc y) * bh := ⟨_, rfl⟩
  have hBb0 : W.lev (i + ((j' + 1 : ℕ) : ZMod n)) ζ Bb ≠ 0 := by
    rw [hBb, map_mul, map_prod]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun y _ => hbc0 y) hbh0
  obtain ⟨hBh, hEBh⟩ : ∃ hB : Bb • ((W.φD T) ^ (j' + 1)) h ∈ W.N T,
      Ct.levB T (i + ((j' + 1 : ℕ) : ZMod n)) ζ ⟨_, hB⟩ =
        smulS (W.lev (i + ((j' + 1 : ℕ) : ZMod n)) ζ Bb)
          ((PhiSeq PD T)^[j' + 1] (Ct.levB T i 1 ⟨h, hhN⟩)) := by
    rw [hBb]
    exact chain_mul Ct (i + ((j' + 1 : ℕ) : ZMod n)) ζ (((W.φD T) ^ (j' + 1)) h) bh
      (∏ y ∈ Finset.range (max M X + 1), bc y) hbh _ (LB_iter hEh0 _) hEh'
  have hΦc : ∀ y, LB 0 ((PhiSeq PD T)^[j' + 1] (Ct.levB T i 1 ⟨cc y, (hcc y).2⟩)) :=
    fun y => LB_iter (laurentBounded_zero_of_trivial_twist Ct hs (h4 T hT) i _) _
  have hΦh : LB 0 ((PhiSeq PD T)^[j' + 1] (Ct.levB T i 1 ⟨h, hhN⟩)) := LB_iter hEh0 _
  have hBc : ∀ y ∈ Finset.range (max M X + 1), ∃ hB : Bb • ((W.φD T) ^ (j' + 1)) (cc y) ∈ W.N T,
      Ct.levB T (i + ((j' + 1 : ℕ) : ZMod n)) ζ ⟨_, hB⟩ =
        smulS (W.lev (i + ((j' + 1 : ℕ) : ZMod n)) ζ Bb)
          ((PhiSeq PD T)^[j' + 1] (Ct.levB T i 1 ⟨cc y, (hcc y).2⟩)) := by
    intro y hy
    have e : Bb = ((∏ y' ∈ (Finset.range (max M X + 1)).erase y, bc y') * bh) * bc y := by
      rw [hBb, ← Finset.prod_erase_mul _ _ hy]; ring
    rw [e]
    exact chain_mul Ct _ ζ _ (bc y) _ (hbc y) _ (hΦc y) (hEc y)
  have hkey := key_idJ ((W.φD T) ^ (j' + 1)) (W.φA ^ (j' + 1)) (φpow_smulA (j' + 1)) σ
    (jj + eY PD.p (max M X + 1)) (max M X + 1) (eY PD.p) hJe w cc r s (fun y => (hrs y).2)
  rw [← hz, ← hhdef] at hkey
  let xcF : ℕ → ↥(W.N T) := fun y => if hy : y ∈ Finset.range (max M X + 1) then
    ⟨Bb • ((W.φD T) ^ (j' + 1)) (cc y), (hBc y hy).1⟩ else 0
  have hxcF : ∀ y ∈ Finset.range (max M X + 1), (xcF y : W.DD T) = Bb • ((W.φD T) ^ (j' + 1)) (cc y) :=
    fun y hy => by simp only [xcF, dif_pos hy]
  have hLxc : ∀ y ∈ Finset.range (max M X + 1), Ct.levB T (i + ((j' + 1 : ℕ) : ZMod n)) ζ (xcF y) =
      smulS (W.lev (i + ((j' + 1 : ℕ) : ZMod n)) ζ Bb)
        ((PhiSeq PD T)^[j' + 1] (Ct.levB T i 1 ⟨cc y, (hcc y).2⟩)) :=
    fun y hy => by simp only [xcF, dif_pos hy]; exact (hBc y hy).2
  let U : ↥(W.N T) := (Formalism.MainNotions.LiftingTheory.qp W ^ k * a) • (((PD.p : ℕ) : LetA O n) ^ σ •
      (⟨Bb • ((W.φD T) ^ (j' + 1)) h, hBh⟩ : ↥(W.N T)) +
    ∑ y ∈ Finset.range (max M X + 1), (((PD.p : ℕ) : LetA O n) ^ (σ + (jj + eY PD.p (max M X + 1) -
      eY PD.p y)) * ((W.φA ^ (j' + 1)) W.π₀ ^ y - r y)) • xcF y)
  have hU : (Bb * ((PD.p : ℕ) : LetA O n) ^ (jj + eY PD.p (max M X + 1))) •
      (⟨(Formalism.MainNotions.LiftingTheory.qp W ^ k * a) • z, hk⟩ : ↥(W.N T)) = U := by
    apply Subtype.ext
    simp only [U, Submodule.coe_smul, Submodule.coe_add, Submodule.coe_sum]
    rw [Finset.sum_congr rfl fun y hy => by rw [hxcF y hy]]
    have e1 : (Bb * ((PD.p : ℕ) : LetA O n) ^ (jj + eY PD.p (max M X + 1))) •
        ((Formalism.MainNotions.LiftingTheory.qp W ^ k * a) • z) = (Formalism.MainNotions.LiftingTheory.qp W ^ k * a) •
          (Bb • (((PD.p : ℕ) : LetA O n) ^ (jj + eY PD.p (max M X + 1)) • z)) := by
      rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
    rw [e1, hkey, smul_add, smul_comm Bb (((PD.p : ℕ) : LetA O n) ^ σ), Finset.smul_sum]
    congr 2
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
  obtain ⟨mZ, hmZ⟩ := Ct.levB_supp T (i + ((j' + 1 : ℕ) : ZMod n)) ζ ⟨(Formalism.MainNotions.LiftingTheory.qp W ^ k * a) • z, hk⟩
  obtain ⟨Stuff, hStuff⟩ : ∃ S : ℤ → T.V ⊗[Qp] B, S =
      smulS (W.lev (i + ((j' + 1 : ℕ) : ZMod n)) ζ (((PD.p : ℕ) : LetA O n) ^ σ))
        ((PhiSeq PD T)^[j' + 1] (Ct.levB T i 1 ⟨h, hhN⟩)) +
      ∑ y ∈ Finset.range (max M X + 1), smulS (W.lev (i + ((j' + 1 : ℕ) : ZMod n)) ζ
        (((PD.p : ℕ) : LetA O n) ^ (σ + (jj + eY PD.p (max M X + 1) - eY PD.p y)) *
          ((W.φA ^ (j' + 1)) W.π₀ ^ y - r y)))
        ((PhiSeq PD T)^[j' + 1] (Ct.levB T i 1 ⟨cc y, (hcc y).2⟩)) := ⟨_, rfl⟩
  have hSumLB : LB 0 (∑ y ∈ Finset.range (max M X + 1), smulS (W.lev (i + ((j' + 1 : ℕ) : ZMod n)) ζ
        (((PD.p : ℕ) : LetA O n) ^ (σ + (jj + eY PD.p (max M X + 1) - eY PD.p y)) *
          ((W.φA ^ (j' + 1)) W.π₀ ^ y - r y)))
        ((PhiSeq PD T)^[j' + 1] (Ct.levB T i 1 ⟨cc y, (hcc y).2⟩))) :=
    LB_sum _ _ fun y _ => LB_smulS (hΦc y) _
  have hStuffLB : LB 0 Stuff := by rw [hStuff]; exact LB_add (LB_smulS hΦh _) hSumLB
  have hlev1 : Ct.levB T (i + ((j' + 1 : ℕ) : ZMod n)) ζ
      ((Bb * ((PD.p : ℕ) : LetA O n) ^ (jj + eY PD.p (max M X + 1))) •
        (⟨(Formalism.MainNotions.LiftingTheory.qp W ^ k * a) • z, hk⟩ : ↥(W.N T))) =
      smulS (W.lev (i + ((j' + 1 : ℕ) : ZMod n)) ζ Bb)
        (smulS (W.lev (i + ((j' + 1 : ℕ) : ZMod n)) ζ (((PD.p : ℕ) : LetA O n) ^ (jj + eY PD.p (max M X + 1))))
          (Ct.levB T (i + ((j' + 1 : ℕ) : ZMod n)) ζ ⟨(Formalism.MainNotions.LiftingTheory.qp W ^ k * a) • z, hk⟩)) := by
    rw [levB_smul, map_mul, smulS_mul hmZ]
  have hlev2 : Ct.levB T (i + ((j' + 1 : ℕ) : ZMod n)) ζ U =
      smulS (W.lev (i + ((j' + 1 : ℕ) : ZMod n)) ζ Bb)
        (smulS (W.lev (i + ((j' + 1 : ℕ) : ZMod n)) ζ (Formalism.MainNotions.LiftingTheory.qp W ^ k * a)) Stuff) := by
    simp only [U]
    rw [levB_smul, levB_add, map_sum, levB_smul, hEBh,
      Finset.sum_congr rfl fun y hy => by rw [levB_smul, hLxc y hy]]
    rw [smulS_comm hΦh, Finset.sum_congr rfl fun y _ => smulS_comm (hΦc y) _ _,
      ← smulS_sum _ _ (fun y _ => LB_smulS (hΦc y) _),
      ← smulS_add (LB_smulS hΦh _) hSumLB, ← hStuff, smulS_comm hStuffLB]
  have heq := smulS_inj (LB_mono (LB_smulS hmZ _) (min_le_left mZ 0))
    (LB_mono (LB_smulS hStuffLB _) (min_le_right mZ 0)) _ hBb0 (by rw [← hlev1, hU, hlev2])
  rw [smulS_lpow _ _ _ hmZ] at heq
  have hK1 : 1 ≤ PD.p - 1 := by omega
  obtain ⟨R₀, hF1, hF2, hF3⟩ : ∃ R₀ : ℕ, R₀ ≤ (PD.p - 1) * (max M X + 1) ∧
      (∀ y, ∃ g : PowerSeries LL, W.lev (i + ((j' + 1 : ℕ) : ZMod n)) ζ
        (((PD.p : ℕ) : LetA O n) ^ (σ + (jj + eY PD.p (max M X + 1) - eY PD.p y)) *
          ((W.φA ^ (j' + 1)) W.π₀ ^ y - r y)) = PowerSeries.X ^ R₀ * g) ∧
      (∀ Er : ℤ → T.V ⊗[Qp] B, LB (R₀ : ℤ) Er → ∀ r : ℕ, r < R →
        smulS (W.lev (i + ((j' + 1 : ℕ) : ZMod n)) ζ (Formalism.MainNotions.LiftingTheory.qp W ^ k * a)) Er r = 0) := by
    rcases hζR with ⟨hprim, hRd⟩ | ⟨hz1, hRd⟩
    · obtain ⟨⟨u, -, hqp⟩, -, -⟩ := expRing_of W hR hA (i + ((j' + 1 : ℕ) : ZMod n)) ζ hprim
      refine ⟨X, ?_, fun y => ?_, fun Er hEr r hr => ?_⟩
      · calc X ≤ max M X + 1 := by omega
          _ ≤ (PD.p - 1) * (max M X + 1) := Nat.le_mul_of_pos_left _ (by omega)
      · obtain ⟨-, g, hg⟩ := (hrs y).1
        refine ⟨W.lev (i + ((j' + 1 : ℕ) : ZMod n)) ζ (((PD.p : ℕ) : LetA O n) ^
          (σ + (jj + eY PD.p (max M X + 1) - eY PD.p y))) * W.lev (i + ((j' + 1 : ℕ) : ZMod n)) ζ W.π₀ ^ M *
          u ^ X * W.lev (i + ((j' + 1 : ℕ) : ZMod n)) ζ g, ?_⟩
        rw [map_mul, hg, fMX]
        simp only [map_mul, map_pow, hqp]
        ring
      · rw [map_mul, map_pow, hqp, mul_pow, mul_comm (u ^ k), mul_assoc]
        exact LB_smulS_X hEr k _ r (by push_cast; omega)
    · subst hz1
      obtain ⟨g₁, hg₁⟩ := levπ₀_dvd hR (i + ((j' + 1 : ℕ) : ZMod n))
      refine ⟨(PD.p - 1) * M, Nat.mul_le_mul le_rfl (by omega), fun y => ?_, fun Er hEr r hr => ?_⟩
      · obtain ⟨-, g, hg⟩ := (hrs y).1
        refine ⟨W.lev (i + ((j' + 1 : ℕ) : ZMod n)) 1 (((PD.p : ℕ) : LetA O n) ^
          (σ + (jj + eY PD.p (max M X + 1) - eY PD.p y))) * g₁ ^ M *
          W.lev (i + ((j' + 1 : ℕ) : ZMod n)) 1 (Formalism.MainNotions.LiftingTheory.qp W) ^ X *
          W.lev (i + ((j' + 1 : ℕ) : ZMod n)) 1 g, ?_⟩
        rw [map_mul, hg, fMX]
        simp only [map_mul, map_pow, hg₁]
        ring
      · exact LB_smulS hEr _ r (by push_cast; omega)
  have hEh'LB : LB (((PD.p - 1) * (max M X + 1) : ℕ) : ℤ) (Ct.levB T i 1 ⟨h, hhN⟩ -
      Pi.single (0 : ℤ) ((PD.p : LL) ^ (jj + eY PD.p (max M X + 1)) • W.cmp T ⟨w, hw⟩)) := by
    intro kk hkk
    rw [Pi.sub_apply]
    rcases lt_trichotomy kk 0 with hk0 | rfl | hk0
    · rw [hEh0 kk hk0, Pi.single_apply, if_neg (ne_of_lt hk0), sub_zero]
    · rw [hEh00, Pi.single_eq_same, sub_self]
    · rw [hEhK kk hk0 hkk, Pi.single_apply, if_neg (ne_of_gt hk0), sub_zero]
  have hpt : ∀ kk : ℤ, kk < R₀ → Stuff kk = (Pi.single (0 : ℤ)
      ((PD.p : LL) ^ σ • ((PD.p : LL) ^ (jj + eY PD.p (max M X + 1)) •
        (φVB PD (LL := LL) (V := T.V))^[j' + 1] (W.cmp T ⟨w, hw⟩))) : ℤ → T.V ⊗[Qp] B) kk := by
    intro kk hkk
    have hSig : (∑ y ∈ Finset.range (max M X + 1), smulS (W.lev (i + ((j' + 1 : ℕ) : ZMod n)) ζ
        (((PD.p : ℕ) : LetA O n) ^ (σ + (jj + eY PD.p (max M X + 1) - eY PD.p y)) *
          ((W.φA ^ (j' + 1)) W.π₀ ^ y - r y)))
        ((PhiSeq PD T)^[j' + 1] (Ct.levB T i 1 ⟨cc y, (hcc y).2⟩))) kk = 0 := by
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun y _ => ?_
      obtain ⟨g, hg⟩ := hF2 y
      rw [hg]
      exact LB_smulS_X (hΦc y) R₀ g kk (by push_cast; omega)
    have hdec : Ct.levB T i 1 ⟨h, hhN⟩ = Pi.single (0 : ℤ) ((PD.p : LL) ^ (jj + eY PD.p (max M X + 1)) •
        W.cmp T ⟨w, hw⟩) + (Ct.levB T i 1 ⟨h, hhN⟩ - Pi.single (0 : ℤ) ((PD.p : LL) ^
          (jj + eY PD.p (max M X + 1)) • W.cmp T ⟨w, hw⟩)) := (add_sub_cancel _ _).symm
    rw [hStuff, Pi.add_apply, hSig, add_zero, smulS_lpow _ _ _ hΦh, Pi.smul_apply, hdec, iter_add,
      iter_single, Pi.add_apply, LB_iter hEh'LB _ kk (lt_of_lt_of_le hkk (by exact_mod_cast hF1)), add_zero, hφiter]
    by_cases h0 : kk = 0
    · subst h0; simp
    · simp [Pi.single_apply, h0]
  have hErr : LB (R₀ : ℤ) (Stuff - Pi.single (0 : ℤ)
      ((PD.p : LL) ^ σ • ((PD.p : LL) ^ (jj + eY PD.p (max M X + 1)) •
        (φVB PD (LL := LL) (V := T.V))^[j' + 1] (W.cmp T ⟨w, hw⟩)))) := fun kk hkk => by
    rw [Pi.sub_apply, hpt kk hkk, sub_self]
  have hsingLB : LB 0 (Pi.single (0 : ℤ)
      ((PD.p : LL) ^ σ • ((PD.p : LL) ^ (jj + eY PD.p (max M X + 1)) •
        (φVB PD (LL := LL) (V := T.V))^[j' + 1] (W.cmp T ⟨w, hw⟩))) : ℤ → T.V ⊗[Qp] B) := fun kk hkk => by
    rw [Pi.single_apply, if_neg (by omega)]
  have hpos : ∀ r : ℕ, r < R → Ct.levB T (i + ((j' + 1 : ℕ) : ZMod n)) ζ
      ⟨(Formalism.MainNotions.LiftingTheory.qp W ^ k * a) • z, hk⟩ r =
      PowerSeries.coeff r (W.lev (i + ((j' + 1 : ℕ) : ZMod n)) ζ (Formalism.MainNotions.LiftingTheory.qp W ^ k * a)) •
        ((PD.p : LL) ^ σ • (φVB PD (LL := LL) (V := T.V))^[j' + 1] (W.cmp T ⟨w, hw⟩)) := by
    intro r hr
    have h1 := congrFun heq r
    rw [Pi.smul_apply, ← add_sub_cancel (Pi.single (0 : ℤ)
      ((PD.p : LL) ^ σ • ((PD.p : LL) ^ (jj + eY PD.p (max M X + 1)) •
        (φVB PD (LL := LL) (V := T.V))^[j' + 1] (W.cmp T ⟨w, hw⟩)))) Stuff,
      smulS_add hsingLB (LB_mono hErr (by omega)), Pi.add_apply, smulS_single, hF3 _ hErr r hr,
      add_zero] at h1
    apply smul_right_injective _ (pow_ne_zero (jj + eY PD.p (max M X + 1)) hp)
    simp only
    rw [h1, smul_comm ((PD.p : LL) ^ σ), smul_comm (PowerSeries.coeff r _)]
  have hneg : ∀ r : ℤ, r < 0 → Ct.levB T (i + ((j' + 1 : ℕ) : ZMod n)) ζ
      ⟨(Formalism.MainNotions.LiftingTheory.qp W ^ k * a) • z, hk⟩ r = 0 := by
    intro r hr
    have h1 := congrFun heq r
    rw [Pi.smul_apply, LB_smulS hStuffLB _ r hr] at h1
    exact (smul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hp)
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · rw [Ct.levN_eq, hneg r hr, map_zero]
  · rw [Ct.levN_eq, hpos r hr, map_smul, map_smul]
end Formalism.MainNotions.CrystallineLiftingInputs.Tools
