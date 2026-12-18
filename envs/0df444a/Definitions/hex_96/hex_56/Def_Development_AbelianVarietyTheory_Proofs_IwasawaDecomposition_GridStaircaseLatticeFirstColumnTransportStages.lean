-- Prove2me | Definitions.hex_96.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GridStaircaseLatticeFirstColumnTransportStages
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GridStaircaseLatticeFirstColumnTransportStages
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T10:31:15.88058+00:00
-- url     : https://prove2.me/theorems/965637ab-4e22-5113-966c-3185f08baa93
-- title:
--   Grid Staircase Lattice First Column Transport Stages
-- statement:
--   Definitions and structural lemmas for Grid Staircase Lattice First Column Transport Stages, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GridStaircaseLatticeFirstColumnTransportStages.lean

import Mathlib
import Definitions.hex_7b.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistList
import Definitions.hex_a2.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsPrincipalMapOfAlgHom_99e15ce9d6e304c2
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_1b.hex_15.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StrictHenselianAcyclic
import Definitions.hex_e8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PositionMv
import Definitions.hex_8c.hex_07.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotGeoClFalse
import Definitions.hex_65.hex_09.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_UpLReStage
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_72.hex_54.Thm_Formalism_L2_DIV_FirstCols_isom
import Theorems.hex_a2.hex_66.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqLoc_triv
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_df.hex_a4.Thm_GlobalTheory_BigTop_PtAt_Realised_sp
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_c8.hex_9c.Thm_GlobalTheory_PresBasic_isom
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_af.hex_07.Thm_GlobalTheory_ShFam_LocTie_lat
import Theorems.hex_94.hex_61.Thm_GlobalTheory_ThetaInversion_chi
import Theorems.hex_1e.hex_df.Thm_GlobalTheory_TrivSubscheme_TrivOver_triv
import Theorems.hex_98.hex_bb.Thm_GlobalTheory_UT_SymFrame_GRep_triv
import Theorems.hex_77.hex_ca.Thm_PI_TCS_TrE_perp
import Theorems.hex_a3.hex_df.Thm_PI_TCS_Tr_inf
import Theorems.hex_39.hex_42.Thm_PI_TermsAtPtFiniteW_LeviW_gram
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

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
open GlobalTheory.HeightCounting.Up GlobalTheory.Mem.SRe GlobalTheory.Mem.R3.Rw
open GlobalTheory.Mem.R3.Tr Formalism.BasicNotions.TH
set_option maxHeartbeats 4000000
noncomputable section
namespace GlobalTheory.Mem.GridMove
open GlobalTheory.ChiGrid
variable {B : Base} {C : Cols B} {a : Late B C} (b : Late B C) {T : Type}
def plC {L : Formalism.IndefR.Links.LevCh a.D T} (P : Places L) : Places (levCh b L) where
  v0 := (by with_unfolding_all exact (P.v0 :))
  basePlace_over_qZero := (by with_unfolding_all exact (P.basePlace_over_qZero :))
  w := (by with_unfolding_all exact (P.w :))
  w_over := (by with_unfolding_all exact (P.w_over :))
  w_split := (by with_unfolding_all exact (P.w_split :))
  w_g := (by with_unfolding_all exact (P.w_g :))
  w_de := (by with_unfolding_all exact (P.w_de :))
  w_Q := (by with_unfolding_all exact (P.w_Q :))
  levelPlace_ne_basePlace := (by with_unfolding_all exact (P.levelPlace_ne_basePlace :))
def chC {L : Formalism.IndefR.Links.LevCh a.D T} {P : Places L} {c : ℝ} (X : Chars P c) : Chars (plC b P) c where
  chiH := (by with_unfolding_all exact (X.chiH :))
  chi := (by with_unfolding_all exact (X.chi :))
  chi_eq := (by with_unfolding_all exact (X.chi_eq :))
  triv := (by with_unfolding_all exact (X.triv :))
  inf := (by with_unfolding_all exact (X.inf :))
  unr := (by with_unfolding_all exact (X.unr :))
  lev1 := (by with_unfolding_all exact (X.lev1 :))
  wild := (by with_unfolding_all exact (X.wild :))
  lev0 := (by with_unfolding_all exact (X.lev0 :))
def lsC (X : LSp a.D) : LSp b.D := ⟨(by with_unfolding_all exact (X.sp :)), (by with_unfolding_all exact (X.lat :))⟩
theorem isVC {X : LSp a.D} {ν q : ℕ} (h : X.IsV ν q) : (lsC b X).IsV ν q :=
  ⟨(by with_unfolding_all exact (h.rank :)), (by with_unfolding_all exact (h.sigOK :)), (by with_unfolding_all exact (h.sig :)), (by with_unfolding_all exact (h.sd :))⟩
def adC {A B' : HSp a.D} {c : ℕ} {ε : a.D.host.E} (d : HermitianOrthogonalExtensionData A B' c ε) :
    @HermitianOrthogonalExtensionData b.D ((A)) ((B')) c ((ε)) where
  ι := (by with_unfolding_all exact (d.ι :))
  isom := (by with_unfolding_all exact (d.isom :))
  a := (by with_unfolding_all exact (d.a :))
  gram := (by with_unfolding_all exact (d.gram :))
  perp := (by with_unfolding_all exact (d.perp :))
  rank := (by with_unfolding_all exact (d.rank :))
section V
open scoped nonZeroDivisors
variable {L : Formalism.IndefR.Links.LevCh a.D T} (Vs : ℕ → ℕ → LSp a.D) (Xs : ℕ → LSp a.D)
def gridColumnVertexDecompTransport (P : ℕ → LSp a.D) : ∀ (i : ℕ) (_ : 1 ≤ i) (_ : HermitianOrthogonalExtensionData (P i).sp (vtxOf L Vs i 0).sp (i - 1) (-1)),
    HermitianOrthogonalExtensionData (lsC b (P i)).sp (vtxOf (levCh b L) (fun i j => lsC b (Vs i j)) i 0).sp (i - 1) (-1)
  | 0, h, _ => absurd h (by omega)
  | _ + 1, _, d => (adC b d :)
theorem gridStaircaseLattice_firstColumn_transportStages (P : ℕ → LSp a.D) : ∀ (i : ℕ) (h : 1 ≤ i) (d : HermitianOrthogonalExtensionData (P i).sp (vtxOf L Vs i 0).sp (i - 1) (-1))
    (𝔟 : Fin (i - 1) → FractionalIdeal (𝓞 a.D.host.E)⁰ a.D.host.E),
    (vtxOf L Vs i 0).lat = d.lat (P i).lat 𝔟 →
    (vtxOf (levCh b L) (fun i j => lsC b (Vs i j)) i 0).lat = (gridColumnVertexDecompTransport b Vs P i h d).lat (lsC b (P i)).lat ((𝔟))
  | 0, h, _, _, _ => absurd h (by omega)
  | _ + 1, _, _, _, e => (e)
def gridInteriorVertexDecompTransport (j : ℕ) : ∀ (n : ℕ) (_ : j + 1 < n) (_ : HermitianOrthogonalExtensionData (Xs (j + 1)).sp (vtxOf L Vs n (j + 1)).sp (n - 1 - (j + 1)) (-1)),
    HermitianOrthogonalExtensionData (lsC b (Xs (j + 1))).sp (vtxOf (levCh b L) (fun i j => lsC b (Vs i j)) n (j + 1)).sp (n - 1 - (j + 1)) (-1)
  | 0, h, _ => absurd h (by omega)
  | _ + 1, _, d => (adC b d :)
theorem gridLastRowVertexLattice_transportStages (j : ℕ) : ∀ (n : ℕ) (h : j + 1 < n) (d : HermitianOrthogonalExtensionData (Xs (j + 1)).sp (vtxOf L Vs n (j + 1)).sp (n - 1 - (j + 1)) (-1))
    (𝔟 : Fin (n - 1 - (j + 1)) → FractionalIdeal (𝓞 a.D.host.E)⁰ a.D.host.E),
    (vtxOf L Vs n (j + 1)).lat = d.lat (Xs (j + 1)).lat 𝔟 →
    (vtxOf (levCh b L) (fun i j => lsC b (Vs i j)) n (j + 1)).lat = (gridInteriorVertexDecompTransport b Vs Xs j n h d).lat (lsC b (Xs (j + 1))).lat ((𝔟))
  | 0, h, _, _, _ => absurd h (by omega)
  | _ + 1, _, _, _, e => (e)
def gridDiagonalVertexDecompTransport (X0 : LSp a.D) : ∀ (n : ℕ) (_ : 1 ≤ n) (_ : HermitianOrthogonalExtensionData (vtxOf L Vs n n).sp (xOf X0 Xs n).sp 1 1),
    HermitianOrthogonalExtensionData (vtxOf (levCh b L) (fun i j => lsC b (Vs i j)) n n).sp (xOf (lsC b X0) (fun j => lsC b (Xs j)) n).sp 1 1
  | 0, h, _ => absurd h (by omega)
  | _ + 1, _, d => (adC b d :)
theorem gridTopVertexLattice_transportStages (X0 : LSp a.D) : ∀ (n : ℕ) (h : 1 ≤ n) (d : HermitianOrthogonalExtensionData (vtxOf L Vs n n).sp (xOf X0 Xs n).sp 1 1),
    (xOf X0 Xs n).lat = d.lat (vtxOf L Vs n n).lat (fun _ => 1) →
    (xOf (lsC b X0) (fun j => lsC b (Xs j)) n).lat = (gridDiagonalVertexDecompTransport b Vs Xs X0 n h d).lat (vtxOf (levCh b L) (fun i j => lsC b (Vs i j)) n n).lat (fun _ => 1)
  | 0, h, _, _ => absurd h (by omega)
  | _ + 1, _, _, e => (e)
end V
section W
open scoped nonZeroDivisors
variable {L : Formalism.IndefR.Links.LevCh a.D T}
def vtC {𝔞 𝔞' : FractionalIdeal (𝓞 a.D.host.E)⁰ a.D.host.E} (V : Vertices L 𝔞 𝔞') :
    Vertices (levCh b L) ((𝔞)) ((𝔞')) where
  Vs i j := lsC b (V.Vs i j)
  P i := lsC b (V.P i)
  Xs j := lsC b (V.Xs j)
  V_is i j h1 h2 h3 := (by with_unfolding_all exact ((isVC b (V.V_is i j h1 h2 h3)) :))
  P_is i h := (by with_unfolding_all exact ((isVC b (V.P_is i h)) :))
  X_is j h1 h2 := (by with_unfolding_all exact ((isVC b (V.X_is j h1 h2)) :))
  dec0 := (by with_unfolding_all exact ((adC b V.dec0) :))
  lat0 := (by with_unfolding_all exact (V.lat0 :))
  colDec i h h' := gridColumnVertexDecompTransport b V.Vs V.P i h (V.colDec i h h')
  colLat i h h' := (by with_unfolding_all exact ((gridStaircaseLattice_firstColumn_transportStages b V.Vs V.P i h (V.colDec i h h') _ (V.colLat i h h')) :))
  rowDecS j h := (by with_unfolding_all exact ((gridInteriorVertexDecompTransport b V.Vs V.Xs j a.D.R.m h (V.rowDecS j h)) :))
  rowLat j h := (by with_unfolding_all exact ((gridLastRowVertexLattice_transportStages b V.Vs V.Xs j a.D.R.m h (V.rowDecS j h) _ (V.rowLat j h)) :))
  topDec := (by with_unfolding_all exact ((gridDiagonalVertexDecompTransport b V.Vs V.Xs (V.P a.D.R.m) a.D.R.m (by have := a.D.R.two_le_m; omega) V.topDec) :))
  topLat := (by with_unfolding_all exact ((gridTopVertexLattice_transportStages b V.Vs V.Xs (V.P a.D.R.m) a.D.R.m (by have := a.D.R.two_le_m; omega) V.topDec V.topLat) :))
def gdC {sc : Consts} (G : GridData L sc) : GridData (levCh b L) sc where
  pl := plC b G.pl
  ch := chC b G.ch
  sp := (by with_unfolding_all exact ((vtC b G.sp) :))
end W
section Y
variable {L : Formalism.IndefR.Links.LevCh a.D T}
end Y
end GlobalTheory.Mem.GridMove
end


