-- Prove2me | Definitions.hex_7e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_YsOfFi
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_YsOfFi
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T23:51:13.677572+00:00
-- url     : https://prove2.me/theorems/7ed9a323-4b57-544b-a7c2-a95997874887
-- title:
--   Ys Of Fi
-- statement:
--   Definitions and structural lemmas for Ys Of Fi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/YsOfFi.lean

import Mathlib
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_7b.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistList
import Definitions.hex_96.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OmPinsTr
import Definitions.hex_2d.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideTw
import Definitions.hex_94.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleTwistOfTwistingCharacter
import Definitions.hex_97.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KeepSideBMtVPlaces
import Definitions.hex_0a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideBTies
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_e5.hex_23.Thm_Formalism_FourierDecayAlt_P_GeometricRayBounds_nexp
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_3e.hex_76.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_MW
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e0.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_scalar
import Theorems.hex_f8.hex_18.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_scalar
import Theorems.hex_d6.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_good
import Theorems.hex_6c.hex_18.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OD_good
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_d7.hex_3a.Thm_Formalism_IndefR_NX_idxOf_succ
import Theorems.hex_1b.hex_17.Thm_Formalism_L2_Col_GFamS_PosH_good
import Theorems.hex_8c.hex_d7.Thm_Formalism_L2_Col_GFam_PosH_good
import Theorems.hex_ee.hex_55.Thm_Formalism_L2_Col_GSD_PosH_good
import Theorems.hex_9d.hex_ee.Thm_Formalism_L2_DIV_IsBaseChar_good
import Theorems.hex_f5.hex_d9.Thm_Formalism_L2_DIV_Tup_good
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_2c.hex_f6.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_sg0
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_a6.hex_15.Thm_Formalism_MainNotions_LatticeVariant_Pack_good
import Theorems.hex_68.hex_a6.Thm_Formalism_MainNotions_LemmaBAlt_B2_Dat_low
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_5e.hex_7b.Thm_GlobalTheory_ActValues_good
import Theorems.hex_0c.hex_12.Thm_GlobalTheory_EX_SpaceAt_real
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Ex_FamVal_good
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_Ex_GtValues_good
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_ae.hex_ce.Thm_GlobalTheory_Ex_ThetaSeries_good
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_85.hex_08.Thm_GlobalTheory_IsoValConst_good
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_e8.hex_34.Thm_GlobalTheory_Reg_LiftUnique_vec
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_2a.hex_f1.Thm_GlobalTheory_ThetaInValues_good
import Theorems.hex_94.hex_61.Thm_GlobalTheory_ThetaInversion_chi
import Theorems.hex_fd.hex_e9.Thm_GlobalTheory_TwInputs_SideTies_fiOf_eG
import Theorems.hex_73.hex_9d.Thm_GlobalTheory_TwistChoice_SameExport_good
import Theorems.hex_0f.hex_af.Thm_GlobalTheory_ValuesPullIso_good
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_f4.hex_c9.Thm_PI_QmIndepW_scalar
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.StandardLattice Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.TwInputs GlobalTheory.SeriesTie GlobalTheory.ExportSeries NumberField IsDedekindDomain
open Formalism.MainNotions.IntegralHeckeForms (TwOK HkIdx)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
namespace GlobalTheory.HeightCounting.SerCopy
def NoOff (D : D7) : Prop := ∀ i j b, ¬ (1 ≤ j ∧ j ≤ D.R.m) → Subsingleton (D.nexp.Fm i j b)
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type}
  [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
def HkAd (R : RealDat3 D A3 Ks) (Sb : Finset (PlE D.host))
    (hL : ∀ j, ℕ → PlE D.host → Module.End D.what₂.LL (Fin (R.nW (idxOf D j)) → D.what₂.LL)) : Prop :=
  ∀ j k P α Rr, 1 ≤ j → j ≤ D.R.m → HkDat R Sb (idxOf D j) k P α Rr → ∀ x : Fin (R.nW (idxOf D j)) → D.what₂.LL,
    (R.HW (idxOf D j) (sg0 D A3.A)).e ((R.FW (idxOf D j)).j (sg0 D A3.A) (hL j k P x)) =
      hkNorm R (idxOf D j) k P • Mult.heckeOn (R.MW (idxOf D j) (sg0 D A3.A)) Rr
        ((R.HW (idxOf D j) (sg0 D A3.A)).e ((R.FW (idxOf D j)).j (sg0 D A3.A) x))
variable {R : RealDat3 D A3 Ks} {cG : G0 R.Pg D.R.r ≃* G0g D.nd}
def ysOf {kKs : Ks →+* ↥D.LL0} {hk : ∀ x : Ks, ((kKs x : ↥D.LL0) : D.what₂.LL) = algebraMap Ks D.what₂.LL x} {cf Rw low Pq hL eig θ}
    (Bs : SideB D cf Rw low Pq (ratDatR R cG kKs hk) hL eig θ) : NExpRealS R cG (ratDatR R cG kKs hk) where
  fi := fun i => SideTies.fiOf R (idxOf D ((i : ℕ) + 1)) i (idxOf_succ D i)
  geq := fun i g => congrArg (fun y => cG (R.eG y)) (SideTies.fiOf_eG R _ i (idxOf_succ D i) g)
  rho := Bs.rho
  chi := Bs.chiL
  eF := Bs.eF
  bsup := fun i j b h1 h2 => ⟨1, one_ne_zero, fun x hx => by
    rw [one_smul]; exact (Bs.bsup i j b h1 h2 x).1 hx, fun x hx => by
    rw [one_smul]; exact (Bs.bsup i j b h1 h2 x).2 hx⟩
  act := Bs.act
variable {S : RatDat D.ntw}
set_option genInjectivity false in
set_option genSizeOfSpec false in

structure PreTie (YS : NExpRealS R cG S) (v₀ : ∀ (j : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW j σ).Vec) (X : NExpTied D)
    (hF : D.host.F = maximalRealSubfield D.host.E)
    (Pq : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)) → PlE D.host) : Type 1 where
  Dat : D.ntw.Tw → ℕ → Bool → Type
  th : ∀ i j b, Dat i j b → D.nexp.Fm i j b
  lev : ∀ i j b, Dat i j b → Finset (PlE D.host)
  thPsi : ∀ i j b k (_ : Finset (PlE D.host)) (_ : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om →* (D.ntw.Ok i k)ˣ), Dat i j b →
    Set (D.ntw.Ok i k ⊗[D.ntw.O i] D.nexp.Fm i j b)
  h1 : ∀ i j b k (d : Dat i j b), thPsi i j b k ∅ 1 d = {(1 : D.ntw.Ok i k) ⊗ₜ[D.ntw.O i] th i j b d}
  thU : ∀ i j b (Q : Finset (PlE D.host)) (M : ℕ), Dat i j b →
    D.nexp.Fm i j b ⊗[D.ntw.O i] AddMonoidAlgebra (D.ntw.O i) (DelQM D.host (D.ntw.l i) Q M)
  thP : ∀ i j b k Q ψ, D.nexp.MtV i j b k Q ψ →ₗ[D.ntw.Ok i k] (D.ntw.Ok i k ⊗[D.ntw.O i] D.nexp.Fm i j b)
  MtLat : ∀ i j b k Q ψ, Submodule (D.ntw.Ok i k) (D.nexp.MtV i j b k Q ψ)
  h2 : ∀ i j b k Q ψ, (MtLat i j b k Q ψ).FG
  h3 : ∀ i j b k Q ψ,
    Submodule.span (FractionRing (D.ntw.Ok i k)) (MtLat i j b k Q ψ : Set (D.nexp.MtV i j b k Q ψ)) = ⊤
  ρ : Setup D.ntw
  good : ρ.Good
  pin : RealPin R cG ρ
  vec : ∀ j, FWT.IsChosenExtremalVector R.toRealDat j (sg0 D A3.A) (v₀ j _)
  ν : D.ntw.Tw → Fin D.R.m → Bool → ℂ
  scalar : ∀ i j b, IsScalar YS v₀ good i j b (ν i j b)
  tie : Comparison₂ good (Y := keepEx D Dat th lev thPsi h1 thU thP MtLat h2 h3) fun i j b => realRd YS v₀ good i j b (ν i j b)
  hecke : ∀ i j b, HeckeTie (realRd YS v₀ good i j b (ν i j b))
  bad : ∀ i, ρ.bad i = normProd (D.ntw.S0 i)
  ch : ∀ i P, IsSplitPl D.host P → (P ∈ ρ.ch i ↔ P ∈ Set.range Pq)
  join : ∀ PV : ∀ j : Fin D.R.m, principalLevelFrame.RowPsi (Vc D j) D.R.nV, (∀ j, GlobalTheory.MtRead.IdFrame hF (PV j)) →
    ∀ i (j : Fin D.R.m) b k Q ψ (hA : NX.AdmTw D i k Q ψ), TwOK i k Q ψ →
      ∃ ω : (X.mtV i (j.1 + 1) b k Q ψ (by omega) (by omega) hA).W →ₛₗ[ρ.ek i b k] PolF D (Wc D j).rank (Vc D j).rank,
        Function.Injective ω ∧ ∀ f g, (tie i j b).rdV k Q ψ f ((finHom _).rangeRestrict ((PV j).ψ g)) =
          ω (((X.mtV i (j.1 + 1) b k Q ψ (by omega) (by omega) hA).real f).1 g)
namespace PreTie
variable {YS : NExpRealS R cG S} {v₀ : ∀ (j : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW j σ).Vec} {X : NExpTied D} {hF Pq}
  (p : PreTie YS v₀ X hF Pq)
abbrev ex : NExp D.R D.host D.what₂ D.LL0 D.nd D.ntw := keepEx D p.Dat p.th p.lev p.thPsi p.h1 p.thU p.thP p.MtLat p.h2 p.h3
def nth : NTh D.R D.host D.what₂ D.LL0 D.nd D.ntw p.ex :=
  { D.nth with datPhi := fun _ _ _ _ => 0, datP := fun _ _ _ _ => 0 }
end PreTie
end GlobalTheory.HeightCounting.SerCopy
end


