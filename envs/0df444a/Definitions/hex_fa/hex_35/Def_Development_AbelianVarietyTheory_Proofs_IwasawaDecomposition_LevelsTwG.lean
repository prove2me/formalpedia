-- Prove2me | Definitions.hex_fa.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelsTwG
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelsTwG
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:11:53.750764+00:00
-- url     : https://prove2.me/theorems/fa35eaa5-5cc0-521d-bb39-b06a3db29ae6
-- title:
--   Levels Tw G
-- statement:
--   Definitions and structural lemmas for Levels Tw G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelsTwG.lean

import Mathlib
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_4a.hex_bf.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ComparisonZeroEmbedding
import Definitions.hex_75.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ClsChartedLabAt
import Definitions.hex_e0.hex_20.Def_Formalism_SharpRestriction_GrowthBounds_TwistedLevelAgreement_StepInTwK
import Definitions.hex_c8.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_BaseLevels_LevelsGEmpty
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_b1.hex_24.Thm_Formalism_MainNotions_G_ChartsLv_levelsG_cover
import Theorems.hex_0c.hex_5b.Thm_Formalism_MainNotions_G_KAat_IsCG_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_d0.hex_31.Thm_GlobalTheory_EX_HostVal_one_le
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_e5.hex_36.Thm_GlobalTheory_QNormal_IntHom_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.Top.KerTwLv
open Formalism.MainNotions.G Formalism.L2.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.ChartsLv Formalism.MainNotions.G.CmpJ.AgreeLv Formalism.L2.Forms Formalism.UG
open scoped TensorProduct
variable {D : D7} {inQ : D.what₂.Tup → HeightOneSpectrum (𝓞 D.host.F) → Prop} (T : Formalism.L2.Herm.TwChTied D inQ)
  (X0 : Formalism.L2.Herm.Herm0 D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl)
  (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
def frOf {N : ℕ} (B : GL (Fin N) D.host.E) (w' : HeightOneSpectrum (𝓞 D.host.F))
    (h : ((D.what₂.places.resChar w : ℕ) : 𝓞 D.host.F) ∈ w'.asIdeal) : GL (Fin N) (w'.adicCompletion D.host.F) :=
  bc (((RingHom.fst _ _).comp ((X0.g u w hg).spl w' h).toRingHom).comp
    (inclE (F := D.host.F) (w'.adicCompletion D.host.F))) B
def chartTw (i : ℕ) (hi : i + 1 ≤ D.R.m) (β : T.Ch u μ (i + 1)) (B : GL (Fin (D.sp.X (i + 1)).rank) D.host.E)
    (fr_lat : ∀ w' h (x : Fin (D.sp.X (i + 1)).rank → w'.adicCompletion D.host.F),
      (∃ y ∈ Formalism.L2.Herm.locL w' (T.lev u μ (i + 1) (one_le i) hi β).Lb, ∀ a, ((X0.g u w hg).spl w' h (y a)).1 = x a) ↔
        ∀ a, (((frOf X0 u w hg B w' h)⁻¹ : GL (Fin (D.sp.X (i + 1)).rank) (w'.adicCompletion D.host.F)) :
          Matrix (Fin (D.sp.X (i + 1)).rank) (Fin (D.sp.X (i + 1)).rank) (w'.adicCompletion D.host.F)).mulVec x a ∈
            w'.adicCompletionIntegers D.host.F)
    (ψ : awayG D.sp.cm.sig (D.sp.X (i + 1)).gram (T.lev u μ (i + 1) (one_le i) hi β).Uloc (D.what₂.places.resChar w) →*
      (D.gat u w hg).Oˣ)
    (fin : Finite (compG D.sp.cm.sig (D.sp.X (i + 1)).gram (T.lev u μ (i + 1) (one_le i) hi β).Uloc (D.what₂.places.resChar w))) :
    ChartG (X0.g u w hg) (D.sp.X (i + 1)).rank where
  J := (D.sp.X (i + 1)).gram
  Lb := (T.lev u μ (i + 1) (one_le i) hi β).Lb
  Uloc := (T.lev u μ (i + 1) (one_le i) hi β).Uloc
  fr := frOf X0 u w hg B
  fr_lat := fr_lat
  ψ := ψ
  eps := 1
  fin := fin
theorem rank_lv (Gt : GatTies D) (Fl : Fills (D.gat u w hg)) (ht : Fl.t = D.R.t) (i : ℕ) (hi : i < D.R.m) :
    (D.gat u w hg).P.m + (i + 1) * (Fl.t + 1) + 1 = (D.sp.X (i + 1)).rank := by
  have hk := Gt.gat_k u w hg
  rw [← rank_step D i hi, ht]
  omega
instance chFin (i : ℕ) : Finite (T.Ch u μ i) := T.ChFin u μ i
abbrev levelsTwG (Gt : GatTies D) (Fl : Fills (D.gat u w hg)) (ht : Fl.t = D.R.t)
    (St : ∀ i (_ : i < D.R.m), T.Ch u μ (i + 1) → ChartG (X0.g u w hg) (D.sp.X (i + 1)).rank) : Levels Fl :=
  levelsG (X0.g u w hg) Fl D.R.m (fun i => (D.sp.X (i + 1)).rank) (rank_lv u w hg Gt Fl ht) (fun i _ => T.Ch u μ (i + 1)) St
structure ChData where
  B : ∀ i (_ : i + 1 ≤ D.R.m), GL (Fin (D.sp.X (i + 1)).rank) D.host.E
  fr_lat : ∀ i (hi : i + 1 ≤ D.R.m) (β : T.Ch u μ (i + 1)) w' h (x : Fin (D.sp.X (i + 1)).rank → w'.adicCompletion D.host.F),
      (∃ y ∈ Formalism.L2.Herm.locL w' (T.lev u μ (i + 1) (one_le i) hi β).Lb, ∀ a, ((X0.g u w hg).spl w' h (y a)).1 = x a) ↔
        ∀ a, (((frOf X0 u w hg (B i hi) w' h)⁻¹ : GL (Fin (D.sp.X (i + 1)).rank) (w'.adicCompletion D.host.F)) :
          Matrix (Fin (D.sp.X (i + 1)).rank) (Fin (D.sp.X (i + 1)).rank) (w'.adicCompletion D.host.F)).mulVec x a ∈
            w'.adicCompletionIntegers D.host.F
  ψ : ∀ i (hi : i + 1 ≤ D.R.m) (β : T.Ch u μ (i + 1)),
    awayG D.sp.cm.sig (D.sp.X (i + 1)).gram (T.lev u μ (i + 1) (one_le i) hi β).Uloc (D.what₂.places.resChar w) →* (D.gat u w hg).Oˣ
  fin : ∀ i (hi : i + 1 ≤ D.R.m) (β : T.Ch u μ (i + 1)),
    Finite (compG D.sp.cm.sig (D.sp.X (i + 1)).gram (T.lev u μ (i + 1) (one_le i) hi β).Uloc (D.what₂.places.resChar w))
variable {T X0 u μ w hg}
abbrev ChData.St (Cd : ChData T X0 u μ w hg) (i : ℕ) (hi : i < D.R.m) (β : T.Ch u μ (i + 1)) :
    ChartG (X0.g u w hg) (D.sp.X (i + 1)).rank :=
  chartTw T X0 u μ w hg i hi β (Cd.B i hi) (Cd.fr_lat i hi β) (Cd.ψ i hi β) (Cd.fin i hi β)
abbrev ChData.Lv (Cd : ChData T X0 u μ w hg) (Gt : GatTies D) (Fl : Fills (D.gat u w hg)) (ht : Fl.t = D.R.t) : Levels Fl :=
  levelsTwG T X0 u μ w hg Gt Fl ht Cd.St
def ChData.Lc (Cd : ChData T X0 u μ w hg) (Gt : GatTies D) (Fl : Fills (D.gat u w hg)) (ht : Fl.t = D.R.t) (i : ℕ)
    (hi : i + 1 ≤ D.R.m) : LocIn X0 u w hg (Cd.Lv Gt Fl ht) i (T.Ch u μ (i + 1)) :=
  haveI : ∀ β, Fintype (Cd.St i hi β).comp := fun β => haveI := (Cd.St i hi β).fin; Fintype.ofFinite _
  locInOf (fun β => (Cd.St i hi β).comp) (fun β a => ⟨hi, β, a⟩)
    (levelsG_cover (X0.g u w hg) Fl D.R.m _ (rank_lv u w hg Gt Fl ht) (fun i _ => T.Ch u μ (i + 1)) Cd.St i hi)
    (fun β => (T.lev u μ (i + 1) (one_le i) hi β).Lb) (fun β => (T.lev u μ (i + 1) (one_le i) hi β).Uloc) (Cd.ψ i hi)
    (fun β => levelsG_tie (X0.g u w hg) Fl D.R.m _ (rank_lv u w hg Gt Fl ht) (fun i _ => T.Ch u μ (i + 1)) Cd.St i hi β)
    (Cd.B i hi)
section Ties
variable {Tw : TwForms D} {H : Formalism.L2.Herm.HermColsCh D} {J : Formalism.L2.Herm.TwChJointS T H}
  {F : ∀ u, FormsTiedSym D u (H.Ch u) (H.chOf u)} (W : TwFormsTiedS D Tw T J F) (hμ : μ ≠ D.what₂.mu0)
  (Cd : ChData T X0 u μ w hg) (Gt : GatTies D) (Fl : Fills (D.gat u w hg)) (ht : Fl.t = D.R.t)
  (dt : ∀ j (hj : j + 1 ≤ D.R.m) β, DetTie (W.ch u μ hμ (j + 1) (one_le j) hj β).lev)
end Ties
end GlobalTheory.Mem.Top.KerTwLv


