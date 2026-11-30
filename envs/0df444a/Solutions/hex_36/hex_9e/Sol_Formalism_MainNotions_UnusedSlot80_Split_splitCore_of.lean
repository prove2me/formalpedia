-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.Split.splitCore_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:31:14.65116+00:00
-- url     : https://prove2.me/submissions/101597ca-eaf2-4214-9c0b-8e125f2ad82b

import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_d5.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfExactnessAndData
import Theorems.hex_69.hex_f0.Thm_Formalism_MainNotions_UnusedSlot80_Split_arith_h
import Theorems.hex_09.hex_dd.Thm_Formalism_MainNotions_UnusedSlot80_Split_jumpsLe_of_win
import Theorems.hex_76.hex_39.Thm_Formalism_MainNotions_UnusedSlot80_Split_lA_pow_smul
import Theorems.hex_d0.hex_da.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split__A_lA_pow_39dc02d714b4
import Theorems.hex_64.hex_dc.Thm_Formalism_MainNotions_UnusedSlot80_Split_Pp_letter
import Theorems.hex_e0.hex_5a.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split_Pp___7ef3f470b771
import Theorems.hex_43.hex_e0.Thm_Formalism_MainNotions_UnusedSlot80_Split_InFN_sub
import Theorems.hex_25.hex_cc.Thm_Formalism_MainNotions_UnusedSlot80_Split_InFN_zero
import Theorems.hex_87.hex_3a.Thm_Formalism_MainNotions_UnusedSlot80_Split_InFN_smulO
import Theorems.hex_a3.hex_37.Thm_Formalism_MainNotions_UnusedSlot80_Split_InFN_sum
import Theorems.hex_47.hex_cb.Thm_Formalism_MainNotions_UnusedSlot80_Split_clK_sum
import Theorems.hex_e2.hex_f2.Thm_Formalism_MainNotions_UnusedSlot80_Split_clK_smul
import Theorems.hex_71.hex_a0.Thm_Formalism_MainNotions_UnusedSlot80_Split_clK_congr
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_75.hex_6a.Thm_Formalism_MainNotions_WachCoordinates_Br_finrank_one_of_bij
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_68.hex_40.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__D_pow___2514f0850fd6
import Theorems.hex_7b.hex_23.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__D_pow_letter_b4da422a7ba6
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
import Theorems.hex_73.hex_32.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_mem_Z1D__480100e2035b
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
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Split
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.Split
theorem _root_.solution [NeZero n] (hO : Function.Injective (algebraMap O LL)) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    (hF1 : FirstWachFiltration W) (hRel : RelayCore W) (hExt : Formalism.MainNotions.RamifiedCoefficientChains.HerrExt W)
    (hLift : SplitLift W) (hShape : SplitShape W) : SplitCore W := by
  intro hCA h5 A hA T₂ Y ι π hT₂ hY cc hc hext rr hK
  have hs : W.s = 1 := hCA.2.1
  have hp : PD.p ≠ 2 := hCA.2.2
  have hg : W.gamK = W.gam := W.gamK_eq_one hs hp
  have hπ : W.π₀ ∈ W.AΔ := ((h9 T₂ hT₂.1 hs hp).2.2 (finrank_one_of_bij hCA.1)).1.1
  obtain ⟨e, e₀, hU, -, hEK⟩ := hExt
  obtain ⟨heN, heSpan, -, heφ, heγ, he₀⟩ := hU
  obtain ⟨hses, et, het, hspan, hcc⟩ := hext

  have he₀mem : e₀ ∈ Submodule.span O {π.f et} := by
    rw [hspan, he₀]; exact Submodule.mem_span_singleton_self e₀
  have hetmem : π.f et ∈ Submodule.span O {e₀} := by
    rw [← he₀, ← hspan]; exact Submodule.mem_span_singleton_self _
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 he₀mem
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hetmem
  have hab : a * b = 1 := by
    have h1 : (a * b - 1) • e₀ = 0 := by
      rw [sub_smul, mul_smul, hb, ha, one_smul, sub_self]
    have h2 : algebraMap O LL (a * b - 1) • e₀ = 0 := by rw [algebraMap_smul]; exact h1
    rcases smul_eq_zero.1 h2 with h3 | h3
    · have : a * b - 1 = 0 := hO (by rw [h3, map_zero])
      exact sub_eq_zero.1 this
    · exfalso
      obtain ⟨e1, he1, he1s⟩ := W.one_line
      have hm : e1 ∈ W.one.L.T := by rw [he1s]; exact Submodule.mem_span_singleton_self e1
      rw [he₀, h3, Submodule.mem_span_singleton] at hm
      obtain ⟨r, hr⟩ := hm
      exact he1 (by rw [← hr, smul_zero])

  have hκ : a • cc ∈ latticeCocycles T₂.L := (latticeCocycles T₂.L).smul_mem a hc
  have hcoc : Formalism.MainNotions.RamifiedCoefficientChains.IsCocOf W ι π e₀ (a • cc) := by
    refine ⟨hses, a • et, Y.L.T.smul_mem a het, ?_, fun g => ?_⟩
    · rw [π.f.map_smul_of_tower, ha]
    · rw [Pi.smul_apply, ι.f.map_smul_of_tower, hcc g, (Y.ρ g).map_smul_of_tower, smul_sub]

  obtain ⟨xt, y, z, w, τ, hxΔ, hxπ, hyι, hzι, hyz, hzN, hcut, hsum⟩ :=
    hLift hCA h5 A hA T₂ Y ι π hT₂ hY hses rr hK e heN heSpan heφ heγ b
  have hzγK : W.map ι z = W.γD Y W.gamK xt - xt := by rw [hg]; exact hzι
  have hclass := hEK hs hp T₂ Y ι π (a • cc) hκ hcoc xt
    (b * ((PD.p : ℕ) : O) ^ (rr + A.σ PD.p)) hxπ hxΔ ⟨(y, z), hyz⟩ hyι hzγK

  have hJ := jumpsLe_of_win W A hA T₂ hT₂
  have hlt : A.h < (PD.p - 1) * A.M PD.p := arith_h PD.p A.h (by omega)
  obtain ⟨-, hF1uniq, hF1cls, -, -⟩ := (hF1 hCA A.h (A.M PD.p) hlt).1 T₂ hT₂.1 hJ

  have hcls : ∀ c ∈ A.cuts, ∃ xc, Cls W T₂ (A.M PD.p)
      (lA W ^ A.σ PD.p • ((W.φD T₂) ^ A.j) (w c) - τ c) xc := by
    intro c hc
    obtain ⟨hI, -, hTr, -⟩ := hcut c hc
    have hR := ((hRel hCA h5 A hA c hc).1 T₂ hT₂).2.1 (w c) hI
    have hγ := hR.2.2.1 (τ c) hTr
    obtain ⟨τ', hτ', hτeq⟩ := hTr.1
    refine hF1cls (c + (A.j : ZMod n)) _ ?_ ?_ hγ
    · show (letE (c + (A.j : ZMod n)) : LetA O n) •
          (lA W ^ A.σ PD.p • ((W.φD T₂) ^ A.j) (w c) - τ c) = _
      rw [hτeq, smul_sub, smul_comm _ (lA W ^ A.σ PD.p), PhiPowers.φD_pow_letter W T₂ c (w c) hI.1 A.j,
        smul_comm _ W.π₀, Pp_letter W T₂ c A.j τ' hτ']
    · intro δ hδ
      rw [hτeq, map_sub, Formalism.MainNotions.WachCoordinates.Br.γD_smulA, γA_lA_pow, PhiPowers.φD_pow_Δ W T₂ hI.2.1 A.j δ hδ,
        Formalism.MainNotions.WachCoordinates.Br.γD_smulA,
        hπ δ hδ, Pp_Δ W T₂ c A.j hτ' δ hδ]
  choose! xc hxc using hcls
  have hcls2 : ∀ c ∈ A.cuts, ∃ zc : W.DD T₂, InFN W T₂ (W.π₀ ^ A.M PD.p) zc ∧
      ∃ hm : (lA W ^ A.σ PD.p • ((W.φD T₂) ^ A.j) (w c) - τ c, zc) ∈ W.wachCocyclesDelta T₂,
        W.clK T₂ ⟨_, hm⟩ = xc c := by
    intro c hc
    obtain ⟨zc, hm, hzc, hcl⟩ := hxc c hc
    exact ⟨zc, hzc, hm, hcl⟩
  choose! zc hzc hzcm using hcls2
  obtain ⟨hmS, hS⟩ := clK_sum W T₂ A.cuts
    (fun c => lA W ^ A.σ PD.p • ((W.φD T₂) ^ A.j) (w c) - τ c) zc xc (fun c hc => hzcm c hc)

  set r : O := ((PD.p : ℕ) : O) ^ A.σ PD.p with hr
  have hm2 : (r • y, r • z) ∈ W.wachCocyclesDelta T₂ := (W.wachCocyclesDelta T₂).smul_mem r hyz
  have hsum' : ∑ c ∈ A.cuts, (lA W ^ A.σ PD.p • ((W.φD T₂) ^ A.j) (w c) - τ c) = r • y := by
    rw [hsum, lA_pow_smul]
  have hZ : ∑ c ∈ A.cuts, zc c = r • z := by
    have c1 := ((mem_Z1DΔ (W := W) (T := T₂) _ _).1 hmS).1
    have c2 := ((mem_Z1DΔ (W := W) (T := T₂) _ _).1 hm2).1
    rw [hsum'] at c1
    have hd0 : W.φD T₂ (∑ c ∈ A.cuts, zc c - r • z) - (∑ c ∈ A.cuts, zc c - r • z) = 0 := by
      rw [map_sub]
      have := c1.symm.trans c2
      rw [← sub_eq_zero] at this
      rw [← this]; abel
    have hdN : InFN W T₂ (W.π₀ ^ A.M PD.p) (∑ c ∈ A.cuts, zc c - r • z) :=
      InFN_sub W (InFN_sum W A.cuts zc fun c hc => hzc c hc) (InFN_smulO W r hzN)
    obtain ⟨x0, -, -, hx0⟩ := hF1uniq 0 (InFN_zero W T₂ _)
    have e1 := hx0 _ hdN hd0
    have e2 := hx0 0 (InFN_zero W T₂ _) (by simp)
    exact sub_eq_zero.1 (e1.trans e2.symm)

  refine ⟨w, xc, fun c hc => ?_, Or.inl ?_⟩
  · obtain ⟨hI, hP, hTr, hsh⟩ := hcut c hc
    exact ⟨hI, hP, ⟨τ c, hTr, hxc c hc⟩,
      fun d bb sol hH => hShape hCA h5 A hA T₂ Y ι π hT₂ hY hses c hc (w c) hI hP hsh d bb sol hH⟩
  · have hcl2 : W.clK T₂ ⟨(y, z), hyz⟩ =
        (b * ((PD.p : ℕ) : O) ^ (rr + A.σ PD.p)) • Formalism.MainNotions.RamifiedCoefficientChains.clsK T₂ (a • cc) hκ := hclass
    rw [← hS, clK_congr W T₂ hsum' hZ hmS hm2, clK_smul W T₂ r y z hyz hm2, hcl2]
    simp only [Formalism.MainNotions.RamifiedCoefficientChains.clsK]
    rw [show (⟨a • cc, hκ⟩ : ↥(latticeCocycles T₂.L)) = a • ⟨cc, hc⟩ from rfl, Submodule.Quotient.mk_smul,
      smul_smul, smul_smul, hr]
    congr 1
    linear_combination (-(((PD.p : ℕ) : O) ^ (rr + 2 * A.σ PD.p))) * hab
end Formalism.MainNotions.UnusedSlot80.Split
