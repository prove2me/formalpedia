-- Prove2me | Definitions.hex_6e.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocStOfLoc
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocStOfLoc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T18:26:41.166107+00:00
-- url     : https://prove2.me/theorems/6e2b1031-c700-54a3-8731-826535fac176
-- title:
--   Loc St Of Loc
-- statement:
--   Definitions and structural lemmas for Loc St Of Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/LocStOfLoc.lean

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtensionPropertyPi
import Definitions.hex_97.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RankOneBaseWeightEqCmTheta
import Definitions.hex_b3.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PushInvertibleModelOfIso
import Definitions.hex_5c.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ScaledTwistingSheafSpec
import Definitions.hex_32.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocExtANat
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_d8.hex_4a.Thm_Formalism_FrobeniusOrbits_Cond_fix
import Theorems.hex_90.hex_f8.Thm_Formalism_L2_Geo_plL_ne
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_5e.hex_7b.Thm_GlobalTheory_ActValues_good
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Ex_FamVal_good
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_Ex_GtValues_good
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_ae.hex_ce.Thm_GlobalTheory_Ex_ThetaSeries_good
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_85.hex_08.Thm_GlobalTheory_IsoValConst_good
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_db.hex_fb.Thm_GlobalTheory_LocM_exists_loc_extA_nat
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_RigidGeneric_Agr_zero
import Theorems.hex_9c.hex_57.Thm_GlobalTheory_SymLin_Rep_zero
import Theorems.hex_2a.hex_f1.Thm_GlobalTheory_ThetaInValues_good
import Theorems.hex_0f.hex_af.Thm_GlobalTheory_ValuesPullIso_good
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Geo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
namespace GlobalTheory.LocM
variable {D : D7} {A : Amb D} {N j : ℕ}
structure StFam (S : Sig A N j) (κ : Lv A) : Type 1 where
  st : ∀ {p : ℕ} (ct : At S κ p), Stages ct
  α : ℕ → ℕ → 𝓞 D.host.E
  hα : ∀ {p : ℕ} (ct : At S κ p), (st ct).locB.alp = α p
abbrev Ats (S : Sig A N j) (κ : Lv A) : Type := ∀ (p : ℕ) [Fact p.Prime], PlL D p → At S κ p
variable {S : Sig A N j} {κ : Lv A}
def Ats.Over (cts : Ats S κ) (jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (v : PlL D p), (cts p v).W = placeW D p v (jC p v)
def Stages.fix {p : ℕ} {ct : At S κ p} (st : Stages ct) : Stages ct := { st with mo := motTrue ct, ky := keyTrue ct }
structure LocAt (S : Sig A N j) (κ : Lv A) (p : ℕ) : Type 1 where
  loc : ModuliIntegralCharts.Loc D N j p
  ex : ModuliIntegralCharts.ExtA D loc
  locB : p.Prime → BoundaryLocalData.LocB D loc
  pbKF : ∀ {c : ℕ}, ngTrue.KF (D.R.f * N) c → loc.Sec (loc.keySh c)
  bc : CodeAt S κ → loc.Mdl
open Classical in

def bcAt {p : ℕ} (ct : At S κ p) (Z : CodeAt S κ) : ct.Mdl :=
  if h : ∃ Z', IsBCAt ct Z Z' then h.choose else ct.Xm
def primeAt (F : StFam S κ) (cts : Ats S κ) (p : ℕ) [Fact p.Prime] : LocAt S κ p :=
  haveI : Fintype (PlL D p) := finPl D p
  haveI : Nonempty (PlL D p) := plL_ne D p
  { loc := Loc.pi fun v => (F.st (cts p v)).fix.loc
    ex := ExtA.pi fun v => (F.st (cts p v)).fix.ex
    locB := fun _ => LocB.pi (fun v => (F.st (cts p v)).fix.locB) (F.α p) fun v => F.hα (cts p v)
    pbKF := fun kf v => (cts p v).pbKF kf
    bc := fun Z v => bcAt (cts p v) Z }
def fillAt (S : Sig A N j) (κ : Lv A) (p : ℕ) (hp : ¬ p.Prime) : LocAt S κ p where
  loc := (exists_loc_extA_nat D N j p).choose
  ex := (exists_loc_extA_nat D N j p).choose_spec.some
  locB h := absurd h hp
  pbKF _ := @Zero.zero _ (((exists_loc_extA_nat D N j p).choose.secAdd _).toZero)
  bc _ := (exists_loc_extA_nat D N j p).choose.Xm
def locAt (F : StFam S κ) (cts : Ats S κ) (p : ℕ) : LocAt S κ p :=
  if hp : p.Prime then @primeAt _ _ _ _ _ _ F cts p ⟨hp⟩ else fillAt S κ p hp
def locStOf (F : StFam S κ) (cts : Ats S κ) : LocSt D N j ngTrue where
  loc p := (locAt F cts p).loc
  ex p := (locAt F cts p).ex
  locB p := (locAt F cts p).locB
  pbKF p := (locAt F cts p).pbKF
def globStOf (F : StFam S κ) (cts : Ats S κ) : GlobSt fun p => ((locStOf F cts).loc p).Mdl where
  Xg := CodeAt S κ
  bc p := (locAt F cts p).bc
  DivG Z := CDiv Z.X
  effD B := B.Eff
  noVertD {Z} B := Z.NoVert B
  posBdD {Z} B := Z.PosBd B
  ampleOnAbelianBase Z m B := Z.AmpleHodge m B
  Met := QLB S.sys.Y κ.c κ.good
  nefFibM := QLB.NefFib
  ampleGen := QLB.AmpleGen
  limRA := QLB.LimRA
end GlobalTheory.LocM


