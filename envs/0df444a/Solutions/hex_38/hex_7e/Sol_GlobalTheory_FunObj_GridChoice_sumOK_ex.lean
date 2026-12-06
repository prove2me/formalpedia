-- Prove2me | solution 1 for GlobalTheory.FunObj.GridChoice.sumOK_ex
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:23:33.234246+00:00
-- url     : https://prove2.me/submissions/a6eee4a5-efcd-4300-8efc-2f604c75b971

import Mathlib
import Definitions.hex_5f.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSBArgs
import Definitions.hex_92.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridMovedTensorBoundedSupportLocallyConstantStatement
import Definitions.hex_64.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorDependsBelowAndSmallTranslationInvariaStatement
import Definitions.hex_e0.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorSupportBoundedByUniformizerPowStatement
import Definitions.hex_d9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorVanishesUnlessLastRowBoundedStatement
import Definitions.hex_de.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetCosetRepsBoundedHalfPointsStatement
import Definitions.hex_ef.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorSmallCosetHalfIsSchwartzBruhatStatement
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOKEx
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Theorems.hex_db.hex_03.Thm_GlobalTheory_ChiGrid_Chars_basePlace_not_mem_chiGridBadPlaces
import Theorems.hex_9d.hex_89.Thm_GlobalTheory_ChiGrid_GridData_isV
import Theorems.hex_43.hex_ba.Thm_GlobalTheory_ChiGrid_Places_mem_S0_of_sum_eq
import Theorems.hex_6e.hex_a6.Thm_GlobalTheory_ChiGrid_S1_mem_OmF
import Theorems.hex_db.hex_0a.Thm_GlobalTheory_ChiGrid_colY_lt
import Theorems.hex_0f.hex_5e.Thm_GlobalTheory_ChiGrid_colY_m
import Theorems.hex_c6.hex_39.Thm_GlobalTheory_ChrEqUnique_isUnitary_of_chrEq
import Theorems.hex_28.hex_bd.Thm_GlobalTheory_FrameDepth_HasDepth_mul_glLatCong
import Theorems.hex_22.hex_03.Thm_GlobalTheory_FrameDepth_invT_mem_of_dual
import Theorems.hex_f1.hex_9b.Thm_GlobalTheory_FrameDepth_mem_glLatCong_of_smul
import Theorems.hex_4a.hex_a0.Thm_GlobalTheory_FunObj_GivenAdm_givenLevel_open
import Theorems.hex_81.hex_7e.Thm_GlobalTheory_FunObj_GivenAdm_givenStage_isAdmissible
import Theorems.hex_be.hex_8a.Thm_GlobalTheory_FunObj_Good_badInt_notMem
import Theorems.hex_7d.hex_c2.Thm_GlobalTheory_FunObj_Good_condLE_loc
import Theorems.hex_36.hex_c8.Thm_GlobalTheory_FunObj_Good_condLE_pow
import Theorems.hex_54.hex_b4.Thm_GlobalTheory_FunObj_Good_hasConductor_psiAt
import Theorems.hex_9b.hex_1f.Thm_GlobalTheory_FunObj_Good_isEquiv_Kw
import Theorems.hex_e2.hex_28.Thm_GlobalTheory_FunObj_Good_isUnram_loc
import Theorems.hex_a5.hex_06.Thm_GlobalTheory_FunObj_Good_locPl_cases
import Theorems.hex_98.hex_25.Thm_GlobalTheory_FunObj_Good_natCast_mem_under
import Theorems.hex_b0.hex_5d.Thm_GlobalTheory_FunObj_Good_under_injOn
import Theorems.hex_e5.hex_d7.Thm_GlobalTheory_FunObj_IsSBArgs_mono
import Theorems.hex_32.hex_1b.Thm_GlobalTheory_FunObj_IsSmall_sub
import Theorems.hex_3c.hex_7b.Thm_GlobalTheory_FunObj_canFlip_flipOrder
import Theorems.hex_02.hex_4c.Thm_GlobalTheory_FunObj_colAt_add
import Theorems.hex_d9.hex_54.Thm_GlobalTheory_FunObj_colAt_eq
import Theorems.hex_d8.hex_ab.Thm_GlobalTheory_FunObj_cosLoc_eq_ite
import Theorems.hex_e2.hex_92.Thm_GlobalTheory_FunObj_cosLoc_of_ne_zero
import Theorems.hex_0e.hex_52.Thm_GlobalTheory_FunObj_cosLoc_self
import Theorems.hex_53.hex_2d.Thm_GlobalTheory_FunObj_depthAt_w
import Theorems.hex_73.hex_87.Thm_GlobalTheory_FunObj_exists_isSBArgs_flat
import Theorems.hex_4e.hex_ab.Thm_GlobalTheory_FunObj_flipStage_path_level
import Theorems.hex_85.hex_0c.Thm_GlobalTheory_FunObj_hasConductor_inv
import Theorems.hex_d3.hex_eb.Thm_GlobalTheory_FunObj_isNatDatum_sliceB
import Theorems.hex_81.hex_a7.Thm_GlobalTheory_FunObj_isSBHalf_cosLoc_chi
import Theorems.hex_81.hex_c6.Thm_GlobalTheory_FunObj_isSBHalf_cosLoc_top
import Theorems.hex_2d.hex_da.Thm_GlobalTheory_FunObj_isUnif_unifAt
import Theorems.hex_b9.hex_a9.Thm_GlobalTheory_FunObj_isUnitVol_unitVol
import Theorems.hex_bb.hex_cd.Thm_GlobalTheory_FunObj_rowAt_add
import Theorems.hex_cf.hex_88.Thm_GlobalTheory_FunObj_rowAt_eq
import Theorems.hex_62.hex_48.Thm_GlobalTheory_FunObj_squareFlip_zero
import Theorems.hex_ec.hex_d1.Thm_GlobalTheory_FunObj_sum_reps_eq
import Theorems.hex_d0.hex_00.Thm_GlobalTheory_IdemSupport_isConjPl_iff
import Theorems.hex_72.hex_15.Thm_GlobalTheory_IdemSupport_under_cP
import Theorems.hex_08.hex_39.Thm_GlobalTheory_PrimFrameMove_exists_glLatCong_move
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_f5.hex_27.Thm_GlobalTheory_SplitFlip_FourierDepth_fourier_exchange
import Theorems.hex_9f.hex_fe.Thm_GlobalTheory_SplitFlip_FourierDepth_mem_matLat_smul_stdLat
import Theorems.hex_fe.hex_1f.Thm_GlobalTheory_SplitFlip_Grid_alpha_div_beta
import Theorems.hex_48.hex_d9.Thm_GlobalTheory_SplitFlip_Model_isPrimFrame_mul
import Theorems.hex_63.hex_20.Thm_GlobalTheory_SplitFlip_apow_of_valuation_eq_one
import Theorems.hex_63.hex_b4.Thm_GlobalTheory_SplitFlip_condLE_of_isUnram
import Theorems.hex_33.hex_f1.Thm_GlobalTheory_SplitFlip_dualLat_diagLat
import Theorems.hex_54.hex_cc.Thm_GlobalTheory_SplitFlip_gdet_mul
import Theorems.hex_59.hex_b8.Thm_GlobalTheory_SplitFlip_isOpen_map_invT
import Theorems.hex_91.hex_6b.Thm_GlobalTheory_SplitFlip_latA_blockLat
import Theorems.hex_47.hex_58.Thm_GlobalTheory_SplitFlip_mem_matLat_stdLat
import Theorems.hex_88.hex_ff.Thm_GlobalTheory_SplitFlip_rank_eq_card_iff_exists_frameMatrixFirstColumnBlock
import Theorems.hex_37.hex_7e.Thm_GlobalTheory_SplitFlip_smul_diagLat
import Theorems.hex_94.hex_5e.Thm_GlobalTheory_SplitFlip_splitTheta_fFun_frameFirstBlock_mul
import Theorems.hex_9b.hex_13.Thm_GlobalTheory_SplitWeil_Model_isCompact_int
import Theorems.hex_88.hex_5c.Thm_GlobalTheory_SplitWeil_Model_isOpen_int
import Theorems.hex_06.hex_18.Thm_GlobalTheory_SplitWeil_Model_secondCountable_and_t2_local_field
import Theorems.hex_f7.hex_43.Thm_GlobalTheory_T_exists_finset_cosetReps_bounded_half_points
import Theorems.hex_f5.hex_55.Thm_P2M_GlobalTheory_FunObj_exists_idemSum_locPl__1ce6c07bdc5b
import Theorems.hex_79.hex_2a.Thm_P2M_GlobalTheory_SplitFlip_IsRightTranslationIsometric_cond__7d1c9e0e004a
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
namespace GlobalTheory.ChiGrid
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.SignedHC Finset
variable (D)
end GlobalTheory.ChiGrid
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
namespace GlobalTheory.ChiGrid
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.SignedHC Finset
variable (D)
end GlobalTheory.ChiGrid
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
namespace GlobalTheory.FunObj.Good
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
open GlobalTheory.HalfCompare (badInt exists_prime_under mem_of_dvd not_mem_of_coprime)
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA (Dinv xi_mem_Dinv int_of_xi normCc_mem_AA int_of_mem_b)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
  GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts}
theorem isGood_of_notMem {μ₀ : T} (hL : L.Is μ₀) {G : GridData L sc} (W : G.Weil) {t : T} {w : Pl D.host.E}
    (hw : w ∈ locPl G t) (hb : ((badInt D : ℕ) : 𝓞 D.host.E) ∉ w.asIdeal) :
    (locGrid G t w).IsGood (unifAt w) (psiAt W w) (depthAt G w) := by
  have hη : IsUnram (locGrid G t w).eta := isUnram_loc.2 (L.C.isEta.unr w)
  refine ⟨D.R.t_odd, odd_sLen D, hη, fun i hi j hj => ?_⟩
  replace hi : i < D.R.m := hi
  replace hj : j < D.R.m := hj
  have i1 : 1 ≤ D.R.m - i := by omega
  have i2 : D.R.m - i ≤ D.R.m := by omega
  have hμ := L.C.isMu0 ⟨j, hj⟩
  have emu : (locGrid G t w).mu (j + 1) = (L.C.mu0 ⟨j, hj⟩).loc w * (L.xiH t).loc w := by
    change (muBase L (j + 1) * L.xiH t).loc w = _
    rw [muBase, dif_pos hj]
    rfl
  have echi : (locGrid G t w).chi ((locGrid G t w).m - i) = (G.ch.chiH (D.R.m - i)).loc w := rfl
  have enu : ∀ x, ((locGrid G t w).alpha i j / (locGrid G t w).beta i j) x =
      (L.C.mu0 ⟨j, hj⟩).loc w x * (L.xiH t).loc w x / (G.ch.chiH (D.R.m - i)).loc w x := fun x => by
    rw [Grid.alpha_div_beta, Grid.nu, emu, echi]
    rfl
  have h1 : 1 ≤ depthAt G w := le_max_right _ _
  have hμ1 : w.under (𝓞 D.host.F) ∉ S1 D → (L.C.mu0 ⟨j, hj⟩).UnrAt w := fun h => hμ.unr w fun k hk => h (by
    rw [S1_mem_OmF, natCast_mem_under, natCast_mem_under]
    fin_cases k
    · exact .inl hk
    · exact .inr (.inl hk))
  have key : ¬ IsUnram ((locGrid G t w).alpha i j / (locGrid G t w).beta i j) ∧
      CondLE (unifAt w) (depthAt G w) ((G.ch.chiH (D.R.m - i)).loc w) := by
    have hun : IsUnram ((locGrid G t w).alpha i j / (locGrid G t w).beta i j) → ∀ x, IsUnitAt w x →
        (L.C.mu0 ⟨j, hj⟩).loc w x * (L.xiH t).loc w x = (G.ch.chiH (D.R.m - i)).loc w x := fun h x hx =>
      div_eq_one.1 ((enu x).symm.trans (h x ((isEquiv_Kw w).eq_one_iff_eq_one.2 hx)))
    rcases locPl_cases hw with ⟨a, b⟩ | ⟨a, b, c⟩
    · rcases G.pl.mem_S0_of_sum_eq.1 a with a0 | a1
      · obtain ⟨l1, l2⟩ := G.ch.lev0 _ i1 i2 w a0
        have hξ : (L.xiH t).UnrAt w := by
          by_contra h
          rcases (hL.Q_ram t w).1 h with h | ⟨P, hP, h⟩
          · exact G.pl.levelPlace_ne_basePlace t w h a0
          · exact G.pl.levelPlace_ne_basePlace t P hP (by
              rw [← a0, (GlobalTheory.IdemSupport.isConjPl_iff _ _).1 h, GlobalTheory.IdemSupport.under_cP])
        exact ⟨fun h => l2 fun x hx => by
          rw [← hun h x hx, hμ1 (a0 ▸ G.ch.basePlace_not_mem_chiGridBadPlaces) x hx, hξ x hx, one_mul], condLE_loc l1 h1⟩
      · obtain ⟨l1, l2⟩ := G.ch.lev1 _ i1 i2 w a1
        refine ⟨fun h => l2 fun x hx hx' => by
          rw [← hun h x hx, hμ.tame w x hx hx', hL.xi_tame t w x hx hx', one_mul], condLE_loc l1 ?_⟩
        have := (depthAt_w G a).2
        rw [← b, Places.depth, if_neg fun e : _ = G.pl.v0 => G.ch.basePlace_not_mem_chiGridBadPlaces (e ▸ a1)] at this
        exact this.ge
    · have hχ := G.ch.unr _ i1 i2 w a
      refine ⟨fun h => (hL.Q_ram t w).2 (.inl c) fun x hx => ?_, condLE_of_isUnram _ _ (isUnram_loc.2 hχ)⟩
      have := hun h x hx
      rwa [hμ1 (fun h => a (G.pl.mem_S0_of_sum_eq.2 (.inr h))) x hx, hχ x hx, one_mul] at this
  refine ⟨isUnif_unifAt w, hasConductor_psiAt W hb, key.1, fun x => ?_, h1, ?_, ?_⟩
  · have u1 : ‖((L.C.mu0 ⟨j, hj⟩).loc w x : ℂ)‖ = 1 := hμ.unitary _
    have u2 : ‖((L.xiH t).loc w x : ℂ)‖ = 1 := GlobalTheory.ChrEqUnique.isUnitary_of_chrEq D _ _ (hL.xi t) _
    have u3 : ‖((G.ch.chiH (D.R.m - i)).loc w x : ℂ)‖ = 1 :=
      GlobalTheory.ChrEqUnique.isUnitary_of_chrEq D _ _ (G.ch.chi_eq _ i1 i2) _
    rw [enu, Units.val_div_eq_div_val, Units.val_mul, norm_div, norm_mul, u1, u2, u3, one_mul, div_one]
  · rw [Grid.alpha, emu]
    exact ((condLE_loc (hμ.tame w) h1).mul (condLE_loc (hL.xi_tame t w) h1)).mul (condLE_pow hη _)
  · exact key.2.mul (condLE_pow hη _)
end GlobalTheory.FunObj.Good
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
namespace GlobalTheory.FunObj.Good
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
open GlobalTheory.HalfCompare (badInt exists_prime_under mem_of_dvd not_mem_of_coprime)
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA (Dinv xi_mem_Dinv int_of_xi normCc_mem_AA int_of_mem_b)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
  GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts}
theorem locGrid_isGood {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {μ₀ : T} (hL : L.Is μ₀) (G : GridData L sc)
    (W : G.Weil) (t : T) (hde : Nat.Coprime D.host.pde (D.host.QS * D.host.q) ∧ Nat.Coprime D.host.pde' (D.host.QS * D.host.q))
    (hc : ∀ P ∈ L.Q t, ((Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal) :
    (∀ w ∈ locPl G t, (locGrid G t w).IsGood (unifAt w) (psiAt W w) (depthAt G w)) ∧
      Set.InjOn (fun w : Pl D.host.E => w.under (𝓞 D.host.F)) (locPl G t) :=
  ⟨fun _ hw => isGood_of_notMem hL W hw (badInt_notMem hL hde hc hw), under_injOn hL G t⟩
end GlobalTheory.FunObj.Good
end
end
section
open Matrix MeasureTheory GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model ValuativeRel
open scoped Pointwise
noncomputable section
namespace GlobalTheory.FrameDepth
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {D : Type*} [Fintype D] [DecidableEq D]
theorem hasDepth_phiA (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [MeasurableSpace k] [BorelSpace k] (A A' D : Type) [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype D] [DecidableEq D] (μ : Measure (GL A' k)) [hμ : μ.IsHaarMeasure] (σ : A ⊕ A' ≃ D) (ν : kˣ →* ℂˣ)
    (ϖ : kˣ) (e : ℕ) (c : D → kˣ) (Ψ : Matrix A' D k → ℂ) (hϖ : IsUnif ϖ) (he : 1 ≤ e) (hν : CondLE ϖ e ν)
    (hΨ : HasDepth ϖ e (diagLat c) Ψ) :
    HasDepth ϖ e (latA ϖ e (diagLat c)) (phiA μ σ ν ϖ e (diagLat c) Ψ) := by
  have hlt : valuation k ((ϖ ^ e : kˣ) : k) < 1 := by
    rw [Units.val_pow_eq_pow_val, map_pow]
    exact pow_lt_one₀ zero_le' (hϖ ▸ uniformizer_lt_one) (by omega)
  have key : ∀ X Z : Matrix A D k, IsPrimFrame (latA ϖ e (diagLat c)) X →
      Z ∈ matLat A (ϖ ^ e • latA ϖ e (diagLat c)) → ∃ κ ∈ glLatCong (ϖ ^ e) (latA ϖ e (diagLat c)),
        X + Z = X * κ.val := by
    rw [latA, dualLat_diagLat, smul_diagLat]
    exact GlobalTheory.PrimFrameMove.exists_glLatCong_move k A D _ _ hlt
  have prim : ∀ X Z : Matrix A D k, IsPrimFrame (latA ϖ e (diagLat c)) X →
      Z ∈ matLat A (ϖ ^ e • latA ϖ e (diagLat c)) → IsPrimFrame (latA ϖ e (diagLat c)) (X + Z) := by
    intro X Z hX hZ
    obtain ⟨κ, hκ, h⟩ := key X Z hX hZ
    rw [h]
    exact GlobalTheory.SplitFlip.Model.isPrimFrame_mul hX κ hκ.1
  refine ⟨fun X hX => if_neg fun h => hX h.2.1, fun X Z hZ => ?_⟩
  by_cases hX : IsPrimFrame (latA ϖ e (diagLat c)) X
  · unfold phiA
    rw [if_pos hX, if_pos (prim X Z hX hZ)]
    obtain ⟨κ, hκ, h⟩ := key X Z hX hZ
    obtain ⟨h1, h2⟩ := invT_mem_of_dual (mem_glLatCong_of_smul hκ)
    obtain ⟨g, rfl⟩ := (rank_eq_card_iff_exists_frameMatrixFirstColumnBlock σ X).1 hX.1
    have h3 : X0 k σ * (invT g).val * κ.val = X0 k σ * (invT (g * invT κ)).val := by
      rw [map_mul, invT_invT, Units.val_mul, Matrix.mul_assoc]
    have hf := @splitTheta_fFun_frameFirstBlock_mul k _ _ _ _ A A' D _ _ _ _ _ _ _ _ μ hμ σ ν Ψ
    rw [h, h3, hf, hf, gdet_mul, map_mul, apow_mul, hν _ h2, apow_of_valuation_eq_one h2.1,
      mul_one, mul_one]
    congr 1
    simp only [smallF, Units.val_mul, ← Matrix.mul_assoc, HasDepth.mul_glLatCong hΨ h1]
  · have hX' : ¬ IsPrimFrame (latA ϖ e (diagLat c)) (X + Z) := fun h => hX (by
      simpa using prim _ (-Z) h (neg_mem hZ))
    unfold phiA
    rw [if_neg hX, if_neg hX']
end GlobalTheory.FrameDepth
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory ValuativeRel
open scoped TensorProduct nonZeroDivisors
namespace GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
section Flip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k] {G : Grid k}
theorem isNatDatum_squareFlip {A A' Dd : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype Dd]
    [DecidableEq Dd] (μ : Measure (GL A' k)) [μ.IsHaarMeasure] (σ : A ⊕ A' ≃ Dd) {ψ : AddChar k Circle} (ν : kˣ →* ℂˣ)
    {ϖ : kˣ} {e : ℕ} (P : Finset Dd) (hϖ : IsUnif ϖ) (hψ : HasConductor ψ 1) (he : 1 ≤ e) (hν : CondLE ϖ e ν)
    {Φ : Matrix A' Dd k → ℂ} (hΦ : IsNatDatum ϖ e Φ) : IsNatDatum ϖ e (squareFlip μ σ ψ ν ϖ e P Φ) := by
  have h1 := (FourierDepth.fourier_exchange k A' Dd ψ ϖ e P hϖ hψ).1 Φ hΦ
  have h2 := @FrameDepth.hasDepth_phiA k _ _ _ _ _ _ A A' Dd _ _ _ _ _ _ μ (by assumption) σ ν ϖ e (blockUnits ϖ e P) _ hϖ he hν h1
  have h3 : HasDepth ϖ e (blockLat ϖ e Pᶜ) (phiA μ σ ν ϖ e (blockLat ϖ e P) (fourierSum ψ ϖ e P Φ)) := by
    rw [← latA_blockLat]; exact h2
  exact (FourierDepth.fourier_exchange k A Dd ψ⁻¹ ϖ e Pᶜ hϖ (hasConductor_inv hψ)).2 _ h3
end Flip
end GlobalTheory.FunObj
end
end
section
open MeasureTheory ValuativeRel Matrix
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace Grid
variable (G : Grid k)
section
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end
end Grid
end GlobalTheory.SplitFlip
end
end
section
open MeasureTheory ValuativeRel Matrix Topology
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type*} [Fintype n] [DecidableEq n]
omit [DecidableEq n] [Fintype n]
end GlobalTheory.SplitFlip
end
end
section
open MeasureTheory ValuativeRel Matrix Topology
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type*} [Fintype n] [DecidableEq n]
end GlobalTheory.SplitFlip
end
end
section
open MeasureTheory ValuativeRel Matrix Topology
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type*} [Fintype n] [DecidableEq n]
end GlobalTheory.SplitFlip
end
end
section
open MeasureTheory ValuativeRel Matrix Topology
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable [MeasurableSpace k] [BorelSpace k]
end GlobalTheory.SplitFlip
end
end
section
open MeasureTheory ValuativeRel Matrix Topology
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable [MeasurableSpace k] [BorelSpace k]
end GlobalTheory.SplitFlip
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory ValuativeRel
open scoped TensorProduct nonZeroDivisors
namespace GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
section Flip2
open scoped Pointwise
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k] {G : Grid k}
theorem isTensor_flipTensor {ψ : AddChar k Circle} {ϖ : kˣ} {e : ℕ} (hϖ : IsUnif ϖ) (hψ : HasConductor ψ 1) (he : 1 ≤ e)
    {i j : ℕ} (hν : CondLE ϖ e (G.nu i j)) {J : G.Level} (hJ : IsOpen (J (i, j) : Set (GL (Fin (G.rank (i, j))) k)))
    (hK : J (i, j) ≤ KO k _) {γ : List Edge} (h1 : Edge.theta i j ∈ γ) (h2 : Edge.ex i j ∈ γ) {T : G.Args → ℂ}
    (hT : G.IsTensor ϖ e γ T) : G.IsTensor ϖ e (flipPath i j γ) (G.flipTensor .one ψ ϖ e i j J T) := by
  have hJ' := isOpen_map_invT hJ hK
  haveI := isHaarMeasure_haarVol hJ'.1 hJ'.2
  have hne : Edge.theta i j ≠ Edge.ex i j := by simp
  have hN : ∀ x, IsNatDatum ϖ e (squareFlip (haarVol ((J (i, j)).map invT)) (stdSplit (G.rank_square i j)) ψ (G.nu i j) ϖ e
      (Assignment.one.block _ _) (G.sliceB i j T x)) := fun x =>
    isNatDatum_squareFlip _ _ _ _ hϖ hψ he hν (isNatDatum_sliceB hT h1 h2 x)
  have hfl : ∀ x, G.flipTensor .one ψ ϖ e i j J T x = squareFlip (haarVol ((J (i, j)).map invT))
      (stdSplit (G.rank_square i j)) ψ (G.nu i j) ϖ e (Assignment.one.block _ _) (G.sliceB i j T x) (G.joinA i j x) :=
    fun _ => rfl
  have m1 : Edge.ex i (j + 1) ∈ flipPath i j γ := List.mem_map.2 ⟨_, h1, by simp⟩
  have m2 : Edge.theta (i + 1) j ∈ flipPath i j γ := List.mem_map.2 ⟨_, h2, by simp⟩
  have mo : ∀ b ∈ γ, b ≠ .theta i j → b ≠ .ex i j → b ∈ flipPath i j γ := fun b hb hb1 hb2 =>
    List.mem_map.2 ⟨b, hb, by simp [hb1, hb2]⟩

  have hs0 : ∀ x : G.Args, ∀ b ∈ γ, b ≠ .theta i j → b ≠ .ex i j → x b ∉ matLat _ (SplitFlip.stdLat k _) →
      G.sliceB i j T x = 0 := fun x b hb hb1 hb2 hx => funext fun Z =>
    hT.2.1 _ b hb (by simpa [Function.update_of_ne hb1, Function.update_of_ne hb2] using hx)
  refine ⟨fun x y hxy => ?_, fun x b hb hx => ?_, fun x z hz => ?_⟩
  · have e1 : G.sliceB i j T x = G.sliceB i j T y := funext fun Z => hT.1 fun b hb => by
      by_cases hb2 : b = .ex i j
      · subst hb2; simp
      · by_cases hb1 : b = .theta i j
        · subst hb1; simp [Function.update_of_ne hne]
        · simp only [Function.update_of_ne hb2, Function.update_of_ne hb1]
          exact hxy b (mo b hb hb1 hb2)
    have e2 : G.joinA i j x = G.joinA i j y := by
      simp only [Grid.joinA, hxy _ m1, hxy _ m2]
    rw [hfl, hfl, e1, e2]
  · rw [hfl]
    have hcase : b = .ex i (j + 1) ∨ b = .theta (i + 1) j ∨ (b ∈ γ ∧ b ≠ .theta i j ∧ b ≠ .ex i j) := by
      obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
      split_ifs with k1 k2
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr ⟨hb₀, k1, k2⟩)
    rcases hcase with rfl | rfl | ⟨hb₀, hb1, hb2⟩
    · refine (hN x).1 _ fun H => hx ?_
      rw [mem_matLat_stdLat] at H ⊢
      intro r s
      simpa [Grid.joinA] using H r (Sum.inl s)
    · refine (hN x).1 _ fun H => hx ?_
      rw [mem_matLat_stdLat] at H ⊢
      intro r s
      simpa [Grid.joinA] using H s (Sum.inr r)
    · rw [hs0 x b hb₀ hb1 hb2 hx, squareFlip_zero]
      rfl
  · have e1 : G.sliceB i j T (x + z) = G.sliceB i j T x := funext fun Z => by
      have key : (Function.update (Function.update (x + z) (.theta i j) Z.toCols₁) (.ex i j) Z.toCols₂ᵀ : G.Args) =
          Function.update (Function.update x (.theta i j) Z.toCols₁) (.ex i j) Z.toCols₂ᵀ +
            Function.update (Function.update z (.theta i j) 0) (.ex i j) 0 := by
        funext b
        by_cases hb : b = .ex i j
        · subst hb; simp
        · by_cases hb' : b = .theta i j
          · subst hb'; simp [Function.update_of_ne hne]
          · simp [Function.update_of_ne hb, Function.update_of_ne hb']
      refine (congrArg T key).trans (hT.2.2 _ _ fun b => ?_)
      by_cases hb : b = .ex i j
      · subst hb; simp
      · by_cases hb' : b = .theta i j
        · subst hb'; simp [Function.update_of_ne hne]
        · simpa [Function.update_of_ne hb, Function.update_of_ne hb'] using hz b
    have e2 : G.joinA i j (x + z) = G.joinA i j x + G.joinA i j z := by
      ext r (s | s) <;> simp [Grid.joinA]
    have hj : G.joinA i j z ∈ matLat (Fin (G.rank (i + 1, j + 1))) (ϖ ^ e • SplitFlip.stdLat k (G.Cols i j)) := by
      rw [FourierDepth.mem_matLat_smul_stdLat]
      have h3 := FourierDepth.mem_matLat_smul_stdLat.1 (hz (.ex i (j + 1)))
      have h4 := FourierDepth.mem_matLat_smul_stdLat.1 (hz (.theta (i + 1) j))
      rintro r (s | s)
      · simpa [Grid.joinA] using h3 r s
      · simpa [Grid.joinA] using h4 s r
    rw [hfl, hfl, e1, e2, (hN x).2 _ _ hj]
end Flip2
end GlobalTheory.FunObj
end
end
section
open MeasureTheory ValuativeRel Matrix Topology
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type*} [Fintype n] [DecidableEq n]
omit [DecidableEq n]
end GlobalTheory.SplitFlip
end
end
section
open MeasureTheory ValuativeRel Matrix Topology
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type*} [Fintype n] [DecidableEq n]
end GlobalTheory.SplitFlip
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory ValuativeRel
open scoped TensorProduct nonZeroDivisors
namespace GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
section Flip2
open scoped Pointwise
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k] {G : Grid k}
theorem isTensor_flips {ψ : AddChar k Circle} {ϖ : kˣ} {e : ℕ} (hϖ : IsUnif ϖ) (hψ : HasConductor ψ 1) (he : 1 ≤ e) :
    ∀ (l : List (ℕ × ℕ)) (S : G.PiLocalization₂), (∀ x ∈ l, CondLE ϖ e (G.nu x.1 x.2)) → CanFlip S.path l →
      (∀ X, IsOpen (S.level X : Set (GL (Fin (G.rank X)) k)) ∧ S.level X ≤ KO k _) → G.IsTensor ϖ e S.path S.tensor →
      G.IsTensor ϖ e (S.flips .one ψ ϖ e l).path (S.flips .one ψ ϖ e l).tensor := by
  intro l
  induction l with
  | nil => intro S _ _ _ hT; exact hT
  | cons x l ih =>
    intro S hν hc hJ hT
    obtain _ | ⟨hp, hc'⟩ := hc
    have hsub := hp.subset
    refine ih (S.flip .one ψ ϖ e x) (fun y hy => hν y (List.mem_cons_of_mem _ hy)) hc' (fun X => ?_) ?_
    · change IsOpen (G.flipLevel x.1 x.2 S.level X : Set (GL (Fin (G.rank X)) k)) ∧ G.flipLevel x.1 x.2 S.level X ≤ _
      by_cases hX : X = (x.1 + 1, x.2 + 1)
      · subst hX; simp only [Grid.flipLevel, Function.update_self]; exact ⟨isOpen_KO, le_rfl⟩
      · simp only [Grid.flipLevel, Function.update_of_ne hX]; exact hJ X
    · exact isTensor_flipTensor hϖ hψ he (hν x List.mem_cons_self) (hJ _).1 (hJ _).2 (hsub (by simp))
        (hsub (by simp)) hT
end Flip2
end GlobalTheory.FunObj
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory ValuativeRel
open scoped TensorProduct nonZeroDivisors
namespace GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
theorem isTensor_Tflip {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {μ₀ : T} (hL : L.Is μ₀) {G : GridData L sc}
    (W : G.Weil) (B : Frames G) (t : T) (Φ : G.Datum) (hde : Nat.Coprime D.host.pde (D.host.QS * D.host.q) ∧ Nat.Coprime D.host.pde' (D.host.QS * D.host.q))
    (hc : ∀ P ∈ L.Q t, ((Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal) {w : Pl D.host.E} (hw : w ∈ locPl G t) :
    (locGrid G t w).IsTensor (unifAt w) (depthAt G w) (oppositePath D.R.m) (Tflip W B t Φ w) := by
  have hg := (Good.locGrid_isGood hL G W t hde hc).1 w hw
  have hadm := GivenAdm.givenStage_isAdmissible hL B t Φ hw
  have hm : 0 < D.R.m := by have := D.R.two_le_m; omega
  have h00 := hg.square 0 hm 0 hm
  have hν : ∀ x ∈ flipOrder D.R.m, CondLE (unifAt w) (depthAt G w) ((locGrid G t w).nu x.1 x.2) := by
    intro x hx
    simp only [flipOrder, List.mem_flatMap, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, j, hj, rfl⟩ := hx
    rw [← Grid.alpha_div_beta]
    exact (hg.square i hi j hj).condν
  rw [← (flipStage_path_level t w B W Φ).1]
  exact isTensor_flips h00.unif h00.cond h00.one_le (flipOrder D.R.m) (givenStage t w B Φ) hν (canFlip_flipOrder _).1
    (fun X => GivenAdm.givenLevel_open hL hw X) hadm.tensor
end GlobalTheory.FunObj
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors
namespace GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
end GlobalTheory.FunObj
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
namespace GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
attribute [local instance] borelKw
attribute [local instance] borelSpaceKw
end GlobalTheory.FunObj
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors
namespace GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
variable {G : GridData L sc} (W : G.Weil)
variable (G)
end GlobalTheory.FunObj
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory ValuativeRel
open scoped TensorProduct nonZeroDivisors
namespace GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
section Main
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}
set_option maxHeartbeats 1000000
theorem GridChoice.exists_isCosExpansion {μ₀ : T} (hL : L.Is μ₀) (S : GridChoice W U) (t : T) (Φ : G.Datum)
    (hde : Nat.Coprime D.host.pde (D.host.QS * D.host.q) ∧ Nat.Coprime D.host.pde' (D.host.QS * D.host.q))
    (hc : ∀ P ∈ L.Q t, ((Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal) (β : CosFam G t) :
    ∃ τ, S.IsCosExpansion t Φ β τ := by
  classical
  obtain ⟨e, he⟩ := exists_idemSum_locPl' hL G t
  have hm : 2 ≤ D.R.m := D.R.two_le_m
  have hSB : ∀ w : locPl G t, ∃ n, IsSBArgs (locGrid G t w.1) (unifAt w.1) n (S.term t Φ β w).datum := fun w => by
    have hg := (Good.locGrid_isGood hL G W t hde hc).1 w.1 w.2
    have h00 := hg.square 0 (by change 0 < D.R.m; omega) 0 (by change 0 < D.R.m; omega)
    haveI := (isUnitVol_unitVol w.1).1
    exact exists_isSBArgs_flat (locGrid G t w.1) one_le_sLen (psiAt W w.1) (unitVol w.1) (unifAt w.1) (depthAt G w.1)
      (Tflip W S.B t Φ w.1) (keepAt G w.1) ((repsAt G t w.1).elt (β w)) hm h00.unif h00.cond
      (isTensor_Tflip hL W S.B t Φ hde hc w.2)
  choose n hn using hSB
  set N := Finset.univ.sup n with hN
  have hF : ∀ w : locPl G t, IsSBArgs (locGrid G t w.1) (unifAt w.1) N (S.term t Φ β w).datum := fun w =>
    (hn w).mono (isUnif_unifAt w.1) (Finset.le_sup (f := n) (Finset.mem_univ w))
  choose R hR1 hR2 hR3 using fun j : Fin D.R.m => GlobalTheory.T.exists_finset_cosetReps_bounded_half_points (S.βp (j + 1)) (S.βp j) (locPl G t) e N he
  choose R' hR1' hR2' hR3' using fun i : Fin D.R.m =>
    GlobalTheory.T.exists_finset_cosetReps_bounded_half_points (S.B.β i D.R.m) (S.B.β (i + 1) D.R.m) (locPl G t) e N he
  let Ix := (∀ j : Fin D.R.m, R j) × (∀ i : Fin D.R.m, R' i)
  let rX : Ix → ∀ j : Fin D.R.m, WO (G.V (.top j)) (G.V (.top (j + 1))) := fun κ j => (κ.1 j).1
  let rY : Ix → ∀ i : Fin D.R.m, WO (G.pS (.chi i D.R.m : Pair T)) (G.pT (.chi i D.R.m : Pair T)) := fun κ i => (κ.2 i).1
  let d : Ix → PureDat G t := fun κ =>
    (fun j => finDatOf G t (.top t j) he _ (isSBHalf_cosLoc_top S t he N j (hR1 j _ (κ.1 j).2).1),
      fun i => finDatOf G t (.chi i D.R.m) he _ (isSBHalf_cosLoc_chi hL S t he N i (hR1' i _ (κ.2 i).2).1))
  let val : Ix → ℂ := fun κ => ∏ w, (S.term t Φ β w).datum (S.colAt t w (rX κ)) (S.rowAt t w (rY κ))
  have hinj : Function.Injective d := by
    intro κ₁ κ₂ h
    refine Prod.ext (funext fun j => Subtype.ext ?_) (funext fun i => Subtype.ext ?_)
    · have h1 := congrFun (congrArg (fun D : PureDat G t => (D.1 j).fn) h) (rX κ₁ j)
      change cosLoc _ _ _ _ _ (rX κ₁ j) (rX κ₁ j) = cosLoc _ _ _ _ _ (rX κ₂ j) (rX κ₁ j) at h1
      rw [cosLoc_self (hR1 j _ (κ₁.1 j).2).1] at h1
      exact hR3 j _ (κ₁.1 j).2 _ (κ₂.1 j).2 (cosLoc_of_ne_zero (h1 ▸ one_ne_zero)).2
    · have h1 := congrFun (congrArg (fun D : PureDat G t => (D.2 i).fn) h) (rY κ₁ i)
      change cosLoc _ _ _ _ _ (rY κ₁ i) (rY κ₁ i) = cosLoc _ _ _ _ _ (rY κ₂ i) (rY κ₁ i) at h1
      rw [cosLoc_self (hR1' i _ (κ₁.2 i).2).1] at h1
      exact hR3' i _ (κ₁.2 i).2 _ (κ₂.2 i).2 (cosLoc_of_ne_zero (h1 ▸ one_ne_zero)).2
  refine ⟨Finsupp.mapDomain d (Finsupp.equivFunOnFinite.symm val), ⟨e, he, ?_, ?_⟩, e, N, he, ?_⟩
  · intro d' hd'
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hd')
    exact ⟨fun j => ⟨rfl, rfl, rfl⟩, fun i => ⟨rfl, rfl, rfl⟩⟩
  · intro x y hx hy

    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring), Finsupp.sum_fintype _ _ (fun _ => by simp)]
    have hper : ∀ (x : ∀ j : Fin D.R.m, WO (G.V (.top j)) (G.V (.top (j + 1))))
        (y : ∀ i : Fin D.R.m, WO (G.pS (.chi i D.R.m : Pair T)) (G.pT (.chi i D.R.m : Pair T)))
        (a : ∀ j : Fin D.R.m, WO (G.V (.top j)) (G.V (.top (j + 1))))
        (b : ∀ i : Fin D.R.m, WO (G.pS (.chi i D.R.m : Pair T)) (G.pT (.chi i D.R.m : Pair T))),
        (∀ j : Fin D.R.m, IsSmall (locPl G t) (S.βp ((j : ℕ) + 1)) (S.βp j) N (a j)) →
        (∀ i : Fin D.R.m, IsSmall (locPl G t) (S.B.β i D.R.m) (S.B.β ((i : ℕ) + 1) D.R.m) N (b i)) →
        ∏ w, (S.term t Φ β w).datum (S.colAt t w (x + a)) (S.rowAt t w (y + b)) =
          ∏ w, (S.term t Φ β w).datum (S.colAt t w x) (S.rowAt t w y) := fun x y a b ha hb =>
      Finset.prod_congr rfl fun w _ => by
        rw [colAt_add, rowAt_add]
        refine (hF w).per _ _ _ _ (fun j hj r s => ?_) (fun i hi r s => ?_)
        · rw [colAt_eq S t w _ hj]
          have := ha ⟨j, hj⟩ w.1 w.2 (Fin.cast (topRank_eq G t w hj) r) (Fin.cast (topRank_eq G t w hj.le) s)
          rw [zpow_natCast] at this
          exact this
        · rw [rowAt_eq S t w _ hi]
          have := hb ⟨i, hi⟩ w.1 w.2 (Fin.cast (rank_vertex G t w (X := (i, D.R.m)) ⟨hi.le, le_rfl⟩) r)
            (Fin.cast (rank_vertex G t w (X := (i + 1, D.R.m)) ⟨hi, le_rfl⟩) s)
          rw [zpow_natCast] at this
          exact this
    have hsupp : ∏ w, (S.term t Φ β w).datum (S.colAt t w x) (S.rowAt t w y) ≠ 0 →
        (∀ j : Fin D.R.m, IsHalf e (x j) ∧ IsSmall (locPl G t) (S.βp ((j : ℕ) + 1)) (S.βp j) (-(N : ℤ)) (x j)) ∧
        ∀ i : Fin D.R.m, IsHalf e (y i) ∧ IsSmall (locPl G t) (S.B.β i D.R.m) (S.B.β ((i : ℕ) + 1) D.R.m) (-(N : ℤ)) (y i) := by
      intro hne
      have hw : ∀ w : locPl G t, (S.term t Φ β w).datum (S.colAt t w x) (S.rowAt t w y) ≠ 0 := fun w h0 =>
        hne (Finset.prod_eq_zero (Finset.mem_univ w) h0)
      refine ⟨fun j => ⟨hx j, fun w hwP r s => ?_⟩, fun i => ⟨hy i, fun w hwP r s => ?_⟩⟩
      · have := ((hF ⟨w, hwP⟩).supp _ _ (hw ⟨w, hwP⟩)).1 j j.2 (Fin.cast (topRank_eq G t w j.2).symm r)
          (Fin.cast (topRank_eq G t w j.2.le).symm s)
        rw [colAt_eq S t w x j.2] at this
        rw [_root_.zpow_neg, zpow_natCast]
        exact this
      · have := ((hF ⟨w, hwP⟩).supp _ _ (hw ⟨w, hwP⟩)).2 i i.2
          (Fin.cast (rank_vertex G t w (X := (i, D.R.m)) ⟨i.2.le, le_rfl⟩).symm r)
          (Fin.cast (rank_vertex G t w (X := (i + 1, D.R.m)) ⟨i.2, le_rfl⟩).symm s)
        rw [rowAt_eq S t w y i.2] at this
        rw [_root_.zpow_neg, zpow_natCast]
        exact this
    have key := sum_reps_eq (ι := Fin D.R.m) (κ := Fin D.R.m)
      (A := fun j : Fin D.R.m => WO (G.V (.top j)) (G.V (.top (j + 1))))
      (B := fun i : Fin D.R.m => WO (G.pS (.chi i D.R.m : Pair T)) (G.pT (.chi i D.R.m : Pair T))) (fun j a => IsSmall (locPl G t) (S.βp ((j : ℕ) + 1)) (S.βp j) N a)
      (fun i a => IsSmall (locPl G t) (S.B.β i D.R.m) (S.B.β ((i : ℕ) + 1) D.R.m) N a)
      (fun j a => IsHalf e a ∧ IsSmall (locPl G t) (S.βp ((j : ℕ) + 1)) (S.βp j) (-(N : ℤ)) a)
      (fun i a => IsHalf e a ∧ IsSmall (locPl G t) (S.B.β i D.R.m) (S.B.β ((i : ℕ) + 1) D.R.m) (-(N : ℤ)) a)
      (fun _ _ _ h h' => h.sub h') (fun _ _ _ h h' => h.sub h') R R' (fun j x h => hR2 j x h.1 h.2)
      (fun i y h => hR2' i y h.1 h.2) hR3 hR3' (fun x y => ∏ w, (S.term t Φ β w).datum (S.colAt t w x) (S.rowAt t w y))
      hper x y hsupp
    refine (Finset.sum_congr rfl fun q _ => ?_).trans key
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun j _ => cosLoc_eq_ite (hx j)))
      (Finset.prod_congr rfl fun i _ => cosLoc_eq_ite (hy i))
  · intro d' hd'
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hd')
    refine ⟨rX κ, rY κ, fun j => (hR1 j _ (κ.1 j).2).1, fun i => (hR1' i _ (κ.2 i).2).1, fun j => rfl, fun i => rfl, ?_⟩
    rw [Finsupp.mapDomain_apply hinj]
    rfl
end Main
end GlobalTheory.FunObj
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory ValuativeRel
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}
theorem solution {μ₀ : T} (hL : L.Is μ₀) (S : GridChoice W U) (t : T) (Φ : G.Datum)
    (hde : Nat.Coprime D.host.pde (D.host.QS * D.host.q) ∧ Nat.Coprime D.host.pde' (D.host.QS * D.host.q))
    (hc : ∀ P ∈ L.Q t, ((Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal) :
    ∀ β ∈ S.supp t Φ, ∃ τ, S.IsExpansion t Φ β τ := by
  exact fun β _ =>
  let ⟨τ, h⟩ := S.exists_isCosExpansion hL t Φ hde hc β
  ⟨τ, h.1⟩
