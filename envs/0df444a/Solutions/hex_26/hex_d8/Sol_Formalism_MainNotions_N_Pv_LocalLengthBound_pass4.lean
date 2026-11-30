-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.pass4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:41:27.129655+00:00
-- url     : https://prove2.me/submissions/e4b0f9f7-9789-4dfa-8b5a-2d096a2b0b21

import Definitions.hex_ce.hex_72.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemPreG
import Definitions.hex_59.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_InIZero
import Theorems.hex_d8.hex_a6.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_inI_sum
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ca.hex_d3.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Q_eq_q
import Theorems.hex_51.hex_a5.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_mono
import Theorems.hex_42.hex_f4.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_smul
import Theorems.hex_5e.hex_e1.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_sub
import Theorems.hex_36.hex_e8.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_add
import Theorems.hex_dc.hex_dc.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_mul
import Theorems.hex_5f.hex_37.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_smul
import Theorems.hex_0f.hex_d2.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_sub
import Theorems.hex_91.hex_a3.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_div_exists
import Theorems.hex_63.hex_6e.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_levN_osmul
import Theorems.hex_e9.hex_35.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_mem_of_exp
import Theorems.hex_e1.hex_36.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_mem_zeroSub_coe
import Theorems.hex_22.hex_eb.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_osmul_comm
import Theorems.hex_a1.hex_4c.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_pchain_of_gen
import Theorems.hex_c4.hex_5d.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_pstep_rank
import Theorems.hex_c7.hex_83.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_zeroSub_le
import Theorems.hex_a0.hex_a9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_trans
import Theorems.hex_d2.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PStep_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b2.hex_e6.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_map_smulA
import Theorems.hex_d1.hex_03.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_map_smulO
import Theorems.hex_96.hex_c8.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_p_ne_zero
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_eb.hex_d8.Thm_Formalism_MainNotions_WachCoordinates_Br_Q_eq_q
import Theorems.hex_a9.hex_ed.Thm_Formalism_MainNotions_WachCoordinates_Br_map_smulA
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution [NeZero n] [IsDomain O] [IsPrincipalIdealRing O] [IsFractionRing O LL]
    (hs : W.s = 1) (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) {T₁ T₂ : LocLat G Qp LL O}
    (F : LatHom T₁.L T₂.L) (hT₁ : IsCrys PD T₁.ρ) (hT₂ : IsCrys PD T₂.ρ) (hMC : MemCrit W)
    (c : ZMod n) (ζ₀ : LL)
    (hTr : ∀ ζ : LL, IsPrimitiveRoot ζ PD.p → ∃ δ ∈ W.DelF, ∃ χ : LL, χ ≠ 0 ∧
      (∀ (x : ↥(W.N T₂)) (hx : W.γD T₂ δ x ∈ W.N T₂) (k : ℤ),
        W.levN T₂ c ζ ⟨W.γD T₂ δ x, hx⟩ k = χ ^ k • W.levN T₂ c ζ₀ x k) ∧
      (∀ f : LetA O n, W.lev c ζ (W.γA δ f) = PowerSeries.rescale χ (W.lev c ζ₀ f)))
    (u₀ : PowerSeries LL) (hu₀ : W.lev c ζ₀ W.q = X * u₀) (hu0 : constantCoeff u₀ ≠ 0)
    {Bn η e₂ m : ℕ} {κ : ℤ} {cc : ℝ} (hB1 : 1 ≤ Bn)
    (hlow : ∀ i : ℤ, (Bn : ℤ) ≤ i → Formalism.MainNotions.DeltaInvariantLattices.ιDi W T₂ c ≤ Formalism.MainNotions.WachCoordinates.FilLev W T₂ c 0 (-i))
    [FiniteDimensional LL ↥(Formalism.MainNotions.WachCoordinates.FilLev W T₂ c 0 (-(η : ℤ)))]
    (hrk : Module.finrank LL ↥((Formalism.MainNotions.WachCoordinates.FilLev W T₂ c 0 (-(η : ℤ))).map
      (Formalism.MainNotions.WachCoordinates.FilLev W T₂ c 0 0).mkQ) ≤ m)
    (C : Submodule LL (T₂.V ⊗[Qp] B))
    {FF : Type} [AddCommGroup FF] [Module O FF] [Module.Free O FF] [Module.Finite O FF]
    (F3 : Submodule O FF) (w : ↥F3 →ₗ[O] W.DD T₂)
    (hwD : ∀ f, Formalism.MainNotions.CrystallineLiftingInputs.DL W T₂ c (w f)) (hwK : ∀ f, W.Q ^ (η + Bn) • w f ∈ W.N T₂)
    (d : ↥F3 → ℤ → T₂.V ⊗[Qp] BdR) (hdLB : ∀ f, ∃ m₀, LB m₀ (d f))
    (hde : ∀ f, W.levN T₂ c ζ₀ ⟨W.Q ^ (η + Bn) • w f, hwK f⟩ = smulS ((X * u₀) ^ (η + Bn)) (d f))
    (hdF : ∀ f (i : ℤ), i ≠ 0 → d f i ∈ Formalism.MainNotions.WachCoordinates.FilLev W T₂ c 0 (-i))
    (hda : ∀ f g, d (f + g) = d f + d g) (hds : ∀ (o : O) f, d (o • f) = algebraMap O LL o • d f)
    (hell : ∀ f, ∃ ell ∈ (fun z => φVB PD (LL := LL) (V := T₂.V) (φVB PD (LL := LL) (V := T₂.V) z)) ''
        Formalism.MainNotions.CrystallineLiftingInputs.Dlat W T₂ (c - 1 - 1 - 1), ell ∈ C ∧
      (PD.p : LL) ^ e₂ • d f 0 - (PD.p : LL) ^ κ •
          ιV PD (LL := LL) (V := T₂.V) (φVB PD (LL := LL) (V := T₂.V) ell) ∈
        Formalism.MainNotions.WachCoordinates.FilLev W T₂ c 0 (-(η : ℤ)))
    (hL41 : ∀ ell ∈ (fun z => φVB PD (LL := LL) (V := T₂.V) (φVB PD (LL := LL) (V := T₂.V) z)) ''
        Formalism.MainNotions.CrystallineLiftingInputs.Dlat W T₂ (c - 1 - 1 - 1), ell ∈ C →
      ∃ y : W.DD T₁, Formalism.MainNotions.CrystallineLiftingInputs.InI W T₁ c y ∧
        ∃ hB : W.Q ^ Bn • W.map F y ∈ W.N T₂,
        ∀ (ζ : LL), IsPrimitiveRoot ζ PD.p → ∀ (u : PowerSeries LL),
          W.lev c ζ W.q = X * u → constantCoeff u ≠ 0 →
        ∀ (dd : ℤ → T₂.V ⊗[Qp] BdR), (∃ m₀, LB m₀ dd) →
          W.levN T₂ c ζ ⟨W.Q ^ Bn • W.map F y, hB⟩ = smulS ((X * u) ^ Bn) dd →
          (∀ i : ℤ, i < (Bn : ℤ) → i ≠ 0 → dd i = 0) ∧
          dd 0 = ((PD.p : LL) ^ κ) • ιV PD (LL := LL) (V := T₂.V) (φVB PD (LL := LL) (V := T₂.V) ell) ∧
          ∀ i : ℤ, dd i ∈ Formalism.MainNotions.DeltaInvariantLattices.ιDi W T₂ c)
    (hζ₀ : IsPrimitiveRoot ζ₀ PD.p) :
    ∃ (F4 : Submodule O FF) (hF4 : F4 ≤ F3) (y : ↥F4 →ₗ[O] W.DD T₁),
      Formalism.MainNotions.RamifiedCoefficientChains.S9.PChain (lenOl PD (O := O)) m cc F3 F4 1 0 ∧
      ∀ f : ↥F4, Formalism.MainNotions.CrystallineLiftingInputs.InI W T₁ c (y f) ∧
        Formalism.MainNotions.RamifiedCoefficientChains.S9.Hyp6 W T₂ c (((PD.p : O) ^ e₂) • w (Submodule.inclusion hF4 f) - W.map F (y f)) := by
  classical
  have hp : (PD.p : LL) ≠ 0 := Formalism.MainNotions.UnusedSlot80.ArcF.p_ne_zero W
  have hQ : W.Q = W.q := Q_eq_q W hs
  set Fη := Formalism.MainNotions.WachCoordinates.FilLev W T₂ c 0 (-(η : ℤ)) with hFη
  set F0 := Formalism.MainNotions.WachCoordinates.FilLev W T₂ c 0 0 with hF0

  let dH : ↥F3 →+ (ℤ → T₂.V ⊗[Qp] BdR) :=
    { toFun := d, map_zero' := by
        have h := hda 0 0
        rw [add_zero] at h
        have := congrArg (fun z => z - d 0) h
        simpa using this.symm
      map_add' := hda }

  obtain ⟨r, bF⟩ := Submodule.basisOfPid (Module.Free.chooseBasis O FF) F3
  have hk : ∀ k : Fin r, ∃ ell, ell ∈ (fun z => φVB PD (LL := LL) (V := T₂.V)
      (φVB PD (LL := LL) (V := T₂.V) z)) '' Formalism.MainNotions.CrystallineLiftingInputs.Dlat W T₂ (c - 1 - 1 - 1) ∧ ell ∈ C ∧
      (PD.p : LL) ^ e₂ • d (bF k) 0 - (PD.p : LL) ^ κ •
        ιV PD (LL := LL) (V := T₂.V) (φVB PD (LL := LL) (V := T₂.V) ell) ∈ Fη := fun k => by
    obtain ⟨ell, h1, h2, h3⟩ := hell (bF k)
    exact ⟨ell, h1, h2, h3⟩
  choose ell hellD hellC hellF using hk
  have hky : ∀ k : Fin r, ∃ y : W.DD T₁, Formalism.MainNotions.CrystallineLiftingInputs.InI W T₁ c y ∧
      ∃ hB : W.Q ^ Bn • W.map F y ∈ W.N T₂,
      ∀ (ζ : LL), IsPrimitiveRoot ζ PD.p → ∀ (u : PowerSeries LL),
        W.lev c ζ W.q = X * u → constantCoeff u ≠ 0 →
      ∀ (dd : ℤ → T₂.V ⊗[Qp] BdR), (∃ m₀, LB m₀ dd) →
        W.levN T₂ c ζ ⟨W.Q ^ Bn • W.map F y, hB⟩ = smulS ((X * u) ^ Bn) dd →
        (∀ i : ℤ, i < (Bn : ℤ) → i ≠ 0 → dd i = 0) ∧
        dd 0 = ((PD.p : LL) ^ κ) • ιV PD (LL := LL) (V := T₂.V) (φVB PD (LL := LL) (V := T₂.V) (ell k)) ∧
        ∀ i : ℤ, dd i ∈ Formalism.MainNotions.DeltaInvariantLattices.ιDi W T₂ c := fun k => hL41 (ell k) (hellD k) (hellC k)
  choose yk hykI hykB hykE using hky
  set yL : ↥F3 →ₗ[O] W.DD T₁ := bF.constr O yk with hyL
  set ellF : ↥F3 → T₂.V ⊗[Qp] B := fun f => ∑ k, algebraMap O LL (bF.repr f k) • ell k with hellFdef
  have hyLf : ∀ f, yL f = ∑ k, bF.repr f k • yk k := fun f =>
    (bF.constr_apply O yk f).trans (Finsupp.sum_fintype _ _ (by simp))
  have hdsum : ∀ f, d f = ∑ k, algebraMap O LL (bF.repr f k) • d (bF k) := by
    intro f
    conv_lhs => rw [← bF.sum_repr f]
    show dH (∑ k, bF.repr f k • bF k) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => hds _ _

  have hA : ∀ f, (PD.p : LL) ^ e₂ • d f 0 - (PD.p : LL) ^ κ •
      ιV PD (LL := LL) (V := T₂.V) (φVB PD (LL := LL) (V := T₂.V) (ellF f)) ∈ Fη := by
    intro f
    have e1 : d f 0 = ∑ k, algebraMap O LL (bF.repr f k) • d (bF k) 0 := by
      rw [hdsum f, Finset.sum_apply]; rfl
    have e2 : ιV PD (LL := LL) (V := T₂.V) (φVB PD (LL := LL) (V := T₂.V) (ellF f)) =
        ∑ k, algebraMap O LL (bF.repr f k) •
          ιV PD (LL := LL) (V := T₂.V) (φVB PD (LL := LL) (V := T₂.V) (ell k)) := by
      simp only [hellFdef, map_sum, map_smul]
    rw [e1, e2, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun k _ => ?_
    have := Fη.smul_mem (algebraMap O LL (bF.repr f k)) (hellF k)
    convert this using 1
    rw [smul_sub, smul_comm _ (algebraMap O LL (bF.repr f k)),
      smul_comm _ (algebraMap O LL (bF.repr f k))]
  have hellF0 : ellF 0 = 0 := by simp [hellFdef]
  have hellFa : ∀ f g, ellF (f + g) = ellF f + ellF g := by
    intro f g
    simp only [hellFdef, map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
  have hellFs : ∀ (o : O) f, ellF (o • f) = algebraMap O LL o • ellF f := by
    intro o f
    simp only [hellFdef, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, mul_smul, Finset.smul_sum]
  let ψ4 : ↥F3 →+ (T₂.V ⊗[Qp] BdR) ⧸ F0 :=
    { toFun := fun f => F0.mkQ ((PD.p : LL) ^ e₂ • d f 0 - (PD.p : LL) ^ κ •
        ιV PD (LL := LL) (V := T₂.V) (φVB PD (LL := LL) (V := T₂.V) (ellF f)))
      map_zero' := by
        have h0 : d 0 = 0 := dH.map_zero
        simp [h0, hellF0]
      map_add' := fun f g => by
        rw [← map_add]
        congr 1
        rw [hda, hellFa]
        simp only [Pi.add_apply, map_add, smul_add]
        abel }
  have hψ4 : ∀ (o : O) (x : ↥F3), ψ4 (o • x) = algebraMap O LL o • ψ4 x := by
    intro o x
    show F0.mkQ _ = algebraMap O LL o • F0.mkQ _
    have hX : (PD.p : LL) ^ e₂ • d (o • x) 0 - (PD.p : LL) ^ κ •
        ιV PD (LL := LL) (V := T₂.V) (φVB PD (LL := LL) (V := T₂.V) (ellF (o • x))) =
        algebraMap O LL o • ((PD.p : LL) ^ e₂ • d x 0 - (PD.p : LL) ^ κ •
        ιV PD (LL := LL) (V := T₂.V) (φVB PD (LL := LL) (V := T₂.V) (ellF x))) := by
      rw [hds, hellFs]
      simp only [Pi.smul_apply, map_smul, smul_sub]
      rw [smul_comm _ (algebraMap O LL o), smul_comm _ (algebraMap O LL o)]
    rw [hX, map_smul]
  have hrank4 : Module.finrank LL ↥(Submodule.span LL (Set.range ψ4)) ≤ m := by
    have hsub : Submodule.span LL (Set.range ψ4) ≤ Fη.map F0.mkQ := by
      rw [Submodule.span_le]
      rintro _ ⟨f, rfl⟩
      exact ⟨_, hA f, rfl⟩
    exact (Submodule.finrank_mono hsub).trans hrk
  have ch4 := pchain_of_gen (pstep_rank (lenO := lenOl PD (O := O)) (m := m) (c := cc) F3 ψ4 hψ4 hrank4)
  set F4 := zeroSub F3 ψ4 hψ4 with hF4def
  have hF4 : F4 ≤ F3 := zeroSub_le F3 ψ4 hψ4
  refine ⟨F4, hF4, yL.comp (Submodule.inclusion hF4), ch4, fun f => ⟨?_, ?_⟩⟩
  · show Formalism.MainNotions.CrystallineLiftingInputs.InI W T₁ c (yL (Submodule.inclusion hF4 f))
    rw [hyLf]
    exact inI_sum W T₁ c _ _ _ (fun k _ => hykI k)
  · set f3 := Submodule.inclusion hF4 f with hf3
    show Formalism.MainNotions.RamifiedCoefficientChains.S9.Hyp6 W T₂ c (((PD.p : O) ^ e₂) • w f3 - W.map F (yL f3))
    have hyI : Formalism.MainNotions.CrystallineLiftingInputs.InI W T₁ c (yL f3) := by
      rw [hyLf]; exact inI_sum W T₁ c _ _ _ (fun k _ => hykI k)
    have hmapy : W.map F (yL f3) = ∑ k, bF.repr f3 k • W.map F (yk k) := by
      rw [hyLf, map_sum]
      exact Finset.sum_congr rfl fun k _ => Formalism.MainNotions.UnusedSlot80.ArcC.map_smulO W F _ _
    have hFyD : Formalism.MainNotions.CrystallineLiftingInputs.DL W T₂ c (W.map F (yL f3)) :=
      ⟨by rw [← Formalism.MainNotions.UnusedSlot80.ArcC.map_smulA, hyI.1.1], fun δ hδ => by rw [← W.map_γ, hyI.1.2 δ hδ]⟩
    have hwD' := hwD f3
    have hw'D : Formalism.MainNotions.CrystallineLiftingInputs.DL W T₂ c (((PD.p : O) ^ e₂) • w f3 - W.map F (yL f3)) := by
      refine ⟨?_, fun δ hδ => ?_⟩
      · rw [smul_sub, osmul_comm W T₂, hwD'.1, hFyD.1]
      · rw [map_sub, map_smul, hwD'.2 δ hδ, hFyD.2 δ hδ]
    have hB : W.Q ^ Bn • W.map F (yL f3) ∈ W.N T₂ := by
      rw [hmapy, Finset.smul_sum]
      refine Submodule.sum_mem _ fun k _ => ?_
      rw [osmul_comm W T₂, ← algebraMap_smul (LetA O n)]
      exact (W.N T₂).smul_mem _ (hykB k)
    have hKy : W.Q ^ (η + Bn) • W.map F (yL f3) ∈ W.N T₂ := by
      rw [pow_add, mul_smul]; exact (W.N T₂).smul_mem _ hB
    have hK' : W.Q ^ (η + Bn) • (((PD.p : O) ^ e₂) • w f3 - W.map F (yL f3)) ∈ W.N T₂ := by
      rw [smul_sub, osmul_comm W T₂]
      refine (W.N T₂).sub_mem ?_ hKy
      rw [← algebraMap_smul (LetA O n)]
      exact (W.N T₂).smul_mem _ (hwK f3)

    have hexk : ∀ k, ∃ dk : ℤ → T₂.V ⊗[Qp] BdR, (∃ m₀, LB m₀ dk) ∧
        W.levN T₂ c ζ₀ ⟨W.Q ^ Bn • W.map F (yk k), hykB k⟩ = smulS ((X * u₀) ^ Bn) dk := by
      intro k
      obtain ⟨m₁, hm₁⟩ := W.levN_supp T₂ c ζ₀ ⟨W.Q ^ Bn • W.map F (yk k), hykB k⟩
      obtain ⟨dk, h1, h2⟩ := div_exists hm₁ u₀ hu0 Bn
      exact ⟨dk, ⟨_, h1⟩, h2.symm⟩
    choose dk hdkLB hdke using hexk
    have hdkP := fun k => hykE k ζ₀ hζ₀ u₀ hu₀ hu0 (dk k) (hdkLB k) (hdke k)
    choose mk hmk using hdkLB
    obtain ⟨md, hmd⟩ := hdLB f3
    set M : ℤ := -(|md| + ∑ k, |mk k|) with hM
    have hMk : ∀ k, M ≤ mk k := fun k => by
      have h1 : |mk k| ≤ ∑ j, |mk j| :=
        Finset.single_le_sum (f := fun j => |mk j|) (fun j _ => abs_nonneg _) (Finset.mem_univ k)
      have h2 := neg_abs_le (mk k)
      have h3 := abs_nonneg md
      omega
    have hMd : M ≤ md := by
      have h1 : 0 ≤ ∑ j, |mk j| := Finset.sum_nonneg fun j _ => abs_nonneg _
      have h2 := neg_abs_le md
      omega
    have hLBk : ∀ k, LB M (dk k) := fun k => LB_mono (hmk k) (hMk k)
    set ddy : ℤ → T₂.V ⊗[Qp] BdR := ∑ k, algebraMap O LL (bF.repr f3 k) • dk k with hddy
    have hLBy : LB M ddy := by
      intro j hj
      simp only [hddy, Finset.sum_apply, Pi.smul_apply, hLBk _ j hj, smul_zero, Finset.sum_const_zero]
    have hsumS : ∀ (g : PowerSeries LL) (s : Finset (Fin r)),
        smulS g (∑ k ∈ s, algebraMap O LL (bF.repr f3 k) • dk k) =
          ∑ k ∈ s, algebraMap O LL (bF.repr f3 k) • smulS g (dk k) := by
      intro g s
      induction s using Finset.induction_on with
      | empty => funext j; simp [smulS]
      | insert k s hk ih =>
        have hLBs : LB M (∑ k ∈ s, algebraMap O LL (bF.repr f3 k) • dk k) := by
          intro j hj
          simp only [Finset.sum_apply, Pi.smul_apply, hLBk _ j hj, smul_zero, Finset.sum_const_zero]
        rw [Finset.sum_insert hk, Finset.sum_insert hk, smulS_add (LB_smul (hLBk k) _) hLBs,
          smulS_smul (hLBk k), ih]
    have hlevB : W.levN T₂ c ζ₀ ⟨W.Q ^ Bn • W.map F (yL f3), hB⟩ = smulS ((X * u₀) ^ Bn) ddy := by
      have e1 : (⟨W.Q ^ Bn • W.map F (yL f3), hB⟩ : ↥(W.N T₂)) =
          ∑ k, bF.repr f3 k • (⟨W.Q ^ Bn • W.map F (yk k), hykB k⟩ : ↥(W.N T₂)) := by
        apply Subtype.ext
        show W.Q ^ Bn • W.map F (yL f3) = ((∑ k, bF.repr f3 k •
          (⟨W.Q ^ Bn • W.map F (yk k), hykB k⟩ : ↥(W.N T₂)) : ↥(W.N T₂)) : W.DD T₂)
        rw [hmapy, Finset.smul_sum, Submodule.coe_sum]
        exact Finset.sum_congr rfl fun k _ => by
          show W.Q ^ Bn • (bF.repr f3 k • W.map F (yk k)) =
            bF.repr f3 k • (W.Q ^ Bn • W.map F (yk k))
          exact osmul_comm W T₂ _ _ _
      rw [e1, map_sum, hddy, hsumS]
      exact Finset.sum_congr rfl fun k _ => by rw [levN_osmul W T₂ c ζ₀, hdke k]
    have hlevy : W.levN T₂ c ζ₀ ⟨W.Q ^ (η + Bn) • W.map F (yL f3), hKy⟩ =
        smulS ((X * u₀) ^ (η + Bn)) ddy := by
      have e1 : (⟨W.Q ^ (η + Bn) • W.map F (yL f3), hKy⟩ : ↥(W.N T₂)) =
          W.Q ^ η • (⟨W.Q ^ Bn • W.map F (yL f3), hB⟩ : ↥(W.N T₂)) :=
        Subtype.ext (by
          show W.Q ^ (η + Bn) • W.map F (yL f3) = W.Q ^ η • (W.Q ^ Bn • W.map F (yL f3))
          rw [pow_add, mul_smul])
      have e2 : W.levN T₂ c ζ₀ (W.Q ^ η • (⟨W.Q ^ Bn • W.map F (yL f3), hB⟩ : ↥(W.N T₂))) =
          smulS (W.lev c ζ₀ (W.Q ^ η)) (W.levN T₂ c ζ₀ ⟨W.Q ^ Bn • W.map F (yL f3), hB⟩) :=
        funext fun j => W.levN_smul T₂ c ζ₀ _ _ j
      rw [e1, e2, hlevB, map_pow, hQ, hu₀, ← smulS_mul hLBy, ← pow_add]
    have hlev' : W.levN T₂ c ζ₀ ⟨W.Q ^ (η + Bn) • (((PD.p : O) ^ e₂) • w f3 - W.map F (yL f3)), hK'⟩ =
        smulS ((X * u₀) ^ (η + Bn)) (((PD.p : LL) ^ e₂) • d f3 - ddy) := by
      have e1 : (⟨W.Q ^ (η + Bn) • (((PD.p : O) ^ e₂) • w f3 - W.map F (yL f3)), hK'⟩ : ↥(W.N T₂)) =
          ((PD.p : O) ^ e₂) • (⟨W.Q ^ (η + Bn) • w f3, hwK f3⟩ : ↥(W.N T₂)) -
            ⟨W.Q ^ (η + Bn) • W.map F (yL f3), hKy⟩ :=
        Subtype.ext (by
          show W.Q ^ (η + Bn) • (((PD.p : O) ^ e₂) • w f3 - W.map F (yL f3)) =
            ((PD.p : O) ^ e₂) • (W.Q ^ (η + Bn) • w f3) - W.Q ^ (η + Bn) • W.map F (yL f3)
          rw [smul_sub, osmul_comm W T₂])
      rw [e1, map_sub, levN_osmul W T₂ c ζ₀, hde f3, hlevy, smulS_sub (LB_smul (LB_mono hmd hMd) _) hLBy,
        smulS_smul (LB_mono hmd hMd), map_pow, map_natCast]
    have hFil : ∀ i : ℤ, ((((PD.p : LL) ^ e₂) • d f3 - ddy) i) ∈ Formalism.MainNotions.WachCoordinates.FilLev W T₂ c 0 (-i) := by
      intro i
      have hddyi : ddy i = ∑ k, algebraMap O LL (bF.repr f3 k) • dk k i := by
        simp only [hddy, Finset.sum_apply, Pi.smul_apply]
      simp only [Pi.sub_apply, Pi.smul_apply]
      by_cases hi0 : i = 0
      · subst hi0
        have hz : ψ4 f3 = 0 := (mem_zeroSub_coe F3 ψ4 hψ4 f3).1 f.2
        have hz' : (PD.p : LL) ^ e₂ • d f3 0 - (PD.p : LL) ^ κ •
            ιV PD (LL := LL) (V := T₂.V) (φVB PD (LL := LL) (V := T₂.V) (ellF f3)) ∈ F0 :=
          (Submodule.Quotient.mk_eq_zero F0).1 hz
        have hd0 : ddy 0 = (PD.p : LL) ^ κ •
            ιV PD (LL := LL) (V := T₂.V) (φVB PD (LL := LL) (V := T₂.V) (ellF f3)) := by
          rw [hddyi]
          simp only [hellFdef, map_sum, map_smul, Finset.smul_sum]
          exact Finset.sum_congr rfl fun k _ => by rw [(hdkP k).2.1, smul_comm]
        rw [hd0, neg_zero]
        exact hz'
      · by_cases hiB : i < (Bn : ℤ)
        · have h0 : ddy i = 0 := by
            rw [hddyi]
            exact Finset.sum_eq_zero fun k _ => by rw [(hdkP k).1 i hiB hi0, smul_zero]
          rw [h0, sub_zero]
          exact Submodule.smul_mem _ _ (hdF f3 i hi0)
        · have hD : ddy i ∈ Formalism.MainNotions.DeltaInvariantLattices.ιDi W T₂ c := by
            rw [hddyi]
            exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ((hdkP k).2.2 i)
          exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (hdF f3 i hi0))
            (hlow i (by omega) hD)
    exact ⟨mem_of_exp W T₂ hs hR hMC hT₂ c ζ₀ hTr u₀ hu₀ hw'D.1 hw'D.2 hK'
      ⟨M, LB_sub (LB_smul (LB_mono hmd hMd) _) hLBy⟩ hlev' hFil, hw'D⟩
end Formalism.MainNotions.N.Pv.LocalLengthBound
