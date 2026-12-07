-- Prove2me | solution 2 for GlobalTheory.GridJoin.exists_weil_ordered
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:52:21.772404+00:00
-- url     : https://prove2.me/submissions/3e376460-9b3c-4e32-a5e7-79d5ee03d7fb

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_54.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Foundations_UnitarySixTwoHarishChandraParameter
import Definitions.hex_16.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridParameterRegularCardEqRankFormulaStatement
import Definitions.hex_be.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridParamRegularCardMinusCountStatement
import Definitions.hex_9b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardWeightSetGridEqGridRowSpaceRankStatement
import Definitions.hex_97.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPermOfCardFalse
import Theorems.hex_eb.hex_d9.Thm_GlobalTheory_GridJoin_exists_perm_onb
import Theorems.hex_63.hex_df.Thm_GlobalTheory_GridJoin_cart_eq_one
import Theorems.hex_da.hex_12.Thm_GlobalTheory_GridJoin_parV_counts
import Theorems.hex_5e.hex_82.Thm_GlobalTheory_GridJoin_parP_counts
import Theorems.hex_39.hex_01.Thm_GlobalTheory_GridJoin_parXp_counts
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_b8.hex_08.Thm_Formalism_L2_Ker_TorS_neg
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg
import Theorems.hex_5a.hex_39.Thm_Formalism_L2_Th1_F_EtaEis_core
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_e4.hex_f4.Thm_Formalism_L2_Th1_F_ThreeTermRelation_core
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_9d.hex_89.Thm_GlobalTheory_ChiGrid_GridData_isV
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.ChiGrid GlobalTheory.SignedHC
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GridJoin
namespace GlobalTheory.GridJoin
theorem _root_.solution : ∀ {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
    {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {sc : GlobalTheory.ChiGrid.Consts},
    HostHyp D → sc.cGap = 1 → ∀ {G' : GlobalTheory.ChiGrid.GridData R.toLevCh sc} (W : G'.Weil), W.Over R →
    ∃ W' : G'.Weil, W'.Over R ∧ W'.ψ = W.ψ ∧ W'.θ = W.θ ∧ W'.cart = W.cart ∧ W'.om = W.om ∧ W'.vac = W.vac ∧
      W'.cosVec = W.cosVec ∧ (∀ j, W'.onb (.grid 0 j) = W.onb (.grid 0 j)) ∧
      (∀ X : GlobalTheory.ChiGrid.Node, X.InRange D.R.m → (∀ j, X ≠ .grid 0 j) → X ≠ .top 0 → ∀ τ,
        ∃ σ : Equiv.Perm (Fin (G'.V X).rank), W'.onb X τ = (W.onb X τ).submatrix id σ) ∧
      (∀ τ, ∃ σ : Equiv.Perm (Fin (G'.V (.core D.R.m)).rank),
        W'.onb (.top 0) τ = (W.onb (.core D.R.m) τ).submatrix id σ) ∧
      (∀ i j, 1 ≤ i → i ≤ D.R.m → j ≤ D.R.m → ∀ τ, ∃ (lam : Fin (G'.V (.grid i j)).rank → ℝ)
        (ε : Fin (G'.V (.grid i j)).rank → Bool), IsEnum (GlobalTheory.Grid.parV D i j τ) lam ε ∧
        (W'.onb (.grid i j) τ)ᴴ * gramAt D (G'.V (.grid i j)) τ * W'.onb (.grid i j) τ = Formalism.REAL.Jm ε) ∧
      (∀ i, i ≤ D.R.m → ∀ τ, ∃ (lam : Fin (G'.V (.core i)).rank → ℝ) (ε : Fin (G'.V (.core i)).rank → Bool),
        IsEnum (GlobalTheory.Grid.parP D i τ) lam ε ∧
        (W'.onb (.core i) τ)ᴴ * gramAt D (G'.V (.core i)) τ * W'.onb (.core i) τ = Formalism.REAL.Jm ε) ∧
      (∀ j, 1 ≤ j → j ≤ D.R.m → ∀ τ, ∃ (lam : Fin (G'.V (.top j)).rank → ℝ) (ε : Fin (G'.V (.top j)).rank → Bool),
        IsEnum (GlobalTheory.Grid.parXp D j τ) lam ε ∧
        (W'.onb (.top j) τ)ᴴ * gramAt D (G'.V (.top j)) τ * W'.onb (.top j) τ = Formalism.REAL.Jm ε) ∧
      W'.cart (.top 0) = W'.cart (.core D.R.m) ∧ W'.onb (.top 0) = W'.onb (.core D.R.m) := by
  intro D Γ _ _ Pl0 T A Ks _ _ _ R sc hH _ G' W hW
  classical
  let Good : ∀ X : GlobalTheory.ChiGrid.Node, SPar → D.what₂.Tau → Equiv.Perm (Fin (G'.V X).rank) → Prop := fun X S τ σ =>
    ∃ (lam : Fin (G'.V X).rank → ℝ) (ε : Fin (G'.V X).rank → Bool), IsEnum S lam ε ∧
      ((W.onb X τ).submatrix id σ)ᴴ * gramAt D (G'.V X) τ * (W.onb X τ).submatrix id σ = Formalism.REAL.Jm ε ∧
      W.cart X τ * (W.onb X τ).submatrix id σ = (W.onb X τ).submatrix id σ * Formalism.REAL.Jm ε
  have key : ∀ X : GlobalTheory.ChiGrid.Node, X.InRange D.R.m → (∀ j, X ≠ .grid 0 j) → ∀ (S : SPar) τ,
      SignedHC.IsRegular S → S.card = X.rank D → SignedHC.nMinus S = X.neg D.R.m → ∃ σ, Good X S τ σ := by
    intro X hX h0 S τ hS hc hm
    have hv := G'.isV hX h0
    exact exists_perm_onb hv.sigOK τ hS (hc.trans hv.rank.symm) (by rw [hv.sig, hm]) (W.onb_is X hX τ)
  have eV : ∀ i j τ, ∃ σ, (1 ≤ i ∧ i ≤ D.R.m ∧ j ≤ D.R.m) → Good (.grid i j) (GlobalTheory.Grid.parV D i j τ) τ σ := by
    intro i j τ
    by_cases h : 1 ≤ i ∧ i ≤ D.R.m ∧ j ≤ D.R.m
    · obtain ⟨hr, hc, hm⟩ := parV_counts D hH τ h.1 h.2.1 h.2.2
      obtain ⟨σ, hσ⟩ := key (.grid i j) ⟨h.2.1, h.2.2⟩ (fun j' e => by cases e; omega) _ τ hr hc hm
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  have eP : ∀ i τ, ∃ σ, i ≤ D.R.m → Good (.core i) (GlobalTheory.Grid.parP D i τ) τ σ := by
    intro i τ
    by_cases h : i ≤ D.R.m
    · obtain ⟨hr, hc, hm⟩ := parP_counts D hH τ h
      obtain ⟨σ, hσ⟩ := key (.core i) h (fun j' e => GlobalTheory.ChiGrid.Node.noConfusion e) _ τ hr hc hm
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  have eX : ∀ j τ, ∃ σ, (1 ≤ j ∧ j ≤ D.R.m) → Good (.top j) (GlobalTheory.Grid.parXp D j τ) τ σ := by
    intro j τ
    by_cases h : 1 ≤ j ∧ j ≤ D.R.m
    · obtain ⟨hr, hc, hm⟩ := parXp_counts D hH τ h.1 h.2
      obtain ⟨σ, hσ⟩ := key (.top j) h.2 (fun j' e => GlobalTheory.ChiGrid.Node.noConfusion e) _ τ hr hc hm
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose σV hσV using eV
  choose σP hσP using eP
  choose σX hσX using eX

  have hcartP : ∀ τ, W.cart (.core D.R.m) τ = 1 := fun τ => by
    have hv := G'.isV (X := .core D.R.m) le_rfl (fun j e => GlobalTheory.ChiGrid.Node.noConfusion e)
    refine cart_eq_one hv.sigOK τ ?_ (W.onb_is _ le_rfl τ)
    rw [hv.sig]
    show (D.R.m - D.R.m + 1) / 2 = 0
    omega
  have hcart0 : ∀ τ, W.cart (.top 0) τ = 1 := fun τ => by
    have hv := G'.isV (X := .top 0) (Nat.zero_le _) (fun j e => GlobalTheory.ChiGrid.Node.noConfusion e)
    exact cart_eq_one hv.sigOK τ (by rw [hv.sig]; rfl) (W.onb_is _ (Nat.zero_le _) τ)
  let onb' : ∀ X : GlobalTheory.ChiGrid.Node, D.what₂.Tau → Matrix (Fin (G'.V X).rank) (Fin (G'.V X).rank) ℂ := fun X =>
    match X with
    | .grid 0 j => W.onb (.grid 0 j)
    | .grid (i + 1) j => fun τ => (W.onb (.grid (i + 1) j) τ).submatrix id (σV (i + 1) j τ)
    | .core i => fun τ => (W.onb (.core i) τ).submatrix id (σP i τ)
    | .top 0 => fun τ => (W.onb (.core D.R.m) τ).submatrix id (σP D.R.m τ)
    | .top (j + 1) => fun τ => (W.onb (.top (j + 1)) τ).submatrix id (σX (j + 1) τ)
  have honb : ∀ X : GlobalTheory.ChiGrid.Node, X.InRange D.R.m → ∀ τ, ∃ ε : Fin (G'.V X).rank → Bool,
      (onb' X τ)ᴴ * gramAt D (G'.V X) τ * onb' X τ = Formalism.REAL.Jm ε ∧
        W.cart X τ * onb' X τ = onb' X τ * Formalism.REAL.Jm ε := by
    intro X hX τ
    rcases X with ⟨_ | i, j⟩ | i | _ | j
    · exact W.onb_is _ hX τ
    · obtain ⟨-, ε, -, h1, h2⟩ := hσV (i + 1) j τ ⟨by omega, hX.1, hX.2⟩
      exact ⟨ε, h1, h2⟩
    · obtain ⟨-, ε, -, h1, h2⟩ := hσP i τ hX
      exact ⟨ε, h1, h2⟩
    · obtain ⟨-, ε, -, h1, h2⟩ := hσP D.R.m τ le_rfl
      refine ⟨ε, h1, ?_⟩
      rw [hcartP] at h2
      rw [hcart0]
      exact h2
    · obtain ⟨-, ε, -, h1, h2⟩ := hσX (j + 1) τ ⟨by omega, hX⟩
      exact ⟨ε, h1, h2⟩
  let W' : G'.Weil := { W with onb := onb', onb_is := honb }
  refine ⟨W', ⟨hW.ψ, hW.θ, hW.cartY, hW.cartX, hW.onbY, hW.onbX, hW.omY, hW.omX⟩, rfl, rfl, rfl, rfl, rfl, rfl,
    fun j => rfl, ?_, fun τ => ⟨σP D.R.m τ, rfl⟩, ?_, ?_, ?_, ?_, funext fun τ => rfl⟩
  · intro X hX h0 h1 τ
    rcases X with ⟨_ | i, j⟩ | i | _ | j
    · exact absurd rfl (h0 j)
    · exact ⟨σV (i + 1) j τ, rfl⟩
    · exact ⟨σP i τ, rfl⟩
    · exact absurd rfl h1
    · exact ⟨σX (j + 1) τ, rfl⟩
  · intro i j h1 h2 h3 τ
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    obtain ⟨lam, ε, hE, he, -⟩ := hσV (i + 1) j τ ⟨h1, h2, h3⟩
    exact ⟨lam, ε, hE, he⟩
  · intro i h τ
    obtain ⟨lam, ε, hE, he, -⟩ := hσP i τ h
    exact ⟨lam, ε, hE, he⟩
  · intro j h1 h2 τ
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨lam, ε, hE, he, -⟩ := hσX (j + 1) τ ⟨h1, h2⟩
    exact ⟨lam, ε, hE, he⟩
  · funext τ
    show W.cart (.top 0) τ = W.cart (.core D.R.m) τ
    rw [hcart0, hcartP]
    rfl
end GlobalTheory.GridJoin
