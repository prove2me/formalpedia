-- Prove2me | Definitions.hex_8f.hex_29.Def_Formalism_LocalToGlobal_Columns_ColumnDeterminants_ColsTiedD
-- name    : Formalism_LocalToGlobal_Columns_ColumnDeterminants_ColsTiedD
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:53:01.594773+00:00
-- url     : https://prove2.me/theorems/8f29f01e-5f22-52e3-8ac8-9ce3f6c61a9d
-- title:
--   Cols Tied D
-- statement:
--   Definitions and structural lemmas for Cols Tied D, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnDeterminants/ColsTiedD.lean

import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_97.hex_af.Def_Formalism_LocalToGlobal_Columns_TiedFv
import Definitions.hex_27.hex_30.Def_Formalism_LocalToGlobal_Columns_TiedValAll
import Definitions.hex_57.hex_61.Def_Formalism_LocalToGlobal_Columns_TiedUpDnRec
import Definitions.hex_51.hex_52.Def_Formalism_LocalToGlobal_Columns_TiedGlExt
import Definitions.hex_5a.hex_21.Def_Formalism_LocalToGlobal_Columns_TiedGlChi
import Definitions.hex_73.hex_08.Def_Formalism_LocalToGlobal_Columns_TiedGlSplit
import Definitions.hex_19.hex_21.Def_Formalism_LocalToGlobal_Columns_TiedXpX
import Definitions.hex_84.hex_ab.Def_Formalism_LocalToGlobal_Columns_TiedXpB
import Definitions.hex_3f.hex_42.Def_Formalism_LocalToGlobal_Columns_TiedPtSurj
import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_Columns_TiedTilC
import Definitions.hex_9c.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedPerDat
import Definitions.hex_95.hex_93.Def_Formalism_LocalToGlobal_Columns_LevPackFrLat
import Definitions.hex_0f.hex_43.Def_Formalism_LocalToGlobal_Columns_CharactersLevelZeroAgree
import Definitions.hex_65.hex_7c.Def_Formalism_LocalToGlobal_Columns_CoordLatticeSelfDualEqStd
import Definitions.hex_b1.hex_15.Def_Formalism_LocalToGlobal_Columns_TiedHIw
import Definitions.hex_64.hex_71.Def_Formalism_LocalToGlobal_Columns_TiedHDisc
import Definitions.hex_8b.hex_a6.Def_Formalism_LocalToGlobal_Columns_TiedHFv
import Definitions.hex_ab.hex_80.Def_Formalism_LocalToGlobal_Columns_TiedMvC
import Definitions.hex_fa.hex_4a.Def_Formalism_LocalToGlobal_Columns_HsExtUHLast
import Definitions.hex_22.hex_bf.Def_Formalism_LocalToGlobal_Columns_TiedAll
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_b5.hex_ab.Thm_Formalism_L2_Col_Val_bw
import Theorems.hex_e8.hex_ba.Thm_Formalism_L2_Col_Val_norm
import Theorems.hex_00.hex_04.Thm_Formalism_L2_Col_XpV_norm
import Theorems.hex_d7.hex_e9.Thm_Formalism_L2_Col_adTied
import Theorems.hex_ca.hex_a9.Thm_Formalism_L2_Col_attDisc
import Theorems.hex_7f.hex_f9.Thm_Formalism_L2_Col_characters_level_zero_agree
import Theorems.hex_09.hex_06.Thm_Formalism_L2_Col_evzTied
import Theorems.hex_f9.hex_2d.Thm_Formalism_L2_Col_fvTied
import Theorems.hex_dd.hex_2b.Thm_Formalism_L2_Col_iXc_eq
import Theorems.hex_cf.hex_ba.Thm_Formalism_L2_Col_iwAll
import Theorems.hex_48.hex_0b.Thm_Formalism_L2_Col_jointLevel_frame_zero
import Theorems.hex_b9.hex_21.Thm_Formalism_L2_Col_joint_lastVector
import Theorems.hex_fa.hex_8d.Thm_Formalism_L2_Col_localLevelIsKOne_everywhere
import Theorems.hex_fd.hex_d2.Thm_Formalism_L2_Col_normPTied
import Theorems.hex_54.hex_fe.Thm_Formalism_L2_Col_perTied
import Theorems.hex_58.hex_08.Thm_Formalism_L2_Col_per_onto_dat
import Theorems.hex_6f.hex_47.Thm_Formalism_L2_Col_piGConst
import Theorems.hex_9c.hex_06.Thm_Formalism_L2_Col_points_surjective
import Theorems.hex_3e.hex_c9.Thm_Formalism_L2_Col_ptSurj_holds
import Theorems.hex_cd.hex_65.Thm_Formalism_L2_Col_recFrExt
import Theorems.hex_ca.hex_c3.Thm_Formalism_L2_Col_recGLevP_fr
import Theorems.hex_03.hex_d1.Thm_Formalism_L2_Col_recGLev_fr_const
import Theorems.hex_33.hex_f0.Thm_Formalism_L2_Col_recGLoc_K
import Theorems.hex_88.hex_7f.Thm_Formalism_L2_Col_recGLoc_chi
import Theorems.hex_e3.hex_8c.Thm_Formalism_L2_Col_stabMapTied
import Theorems.hex_c7.hex_ac.Thm_Formalism_L2_Col_stepBwTie
import Theorems.hex_5c.hex_3a.Thm_Formalism_L2_Col_stepDnNatTied
import Theorems.hex_fc.hex_46.Thm_Formalism_L2_Col_stepNormTie
import Theorems.hex_d1.hex_12.Thm_Formalism_L2_Col_stepUpNatTied
import Theorems.hex_71.hex_c1.Thm_Formalism_L2_Col_stepValTied_eY
import Theorems.hex_03.hex_d8.Thm_Formalism_L2_Col_th_carI
import Theorems.hex_96.hex_3c.Thm_Formalism_L2_Col_th_carP
import Theorems.hex_28.hex_ab.Thm_Formalism_L2_Col_th_ga
import Theorems.hex_3a.hex_b2.Thm_Formalism_L2_Col_th_joint_piG
import Theorems.hex_05.hex_02.Thm_Formalism_L2_Col_th_joint_sp
import Theorems.hex_6e.hex_5e.Thm_Formalism_L2_Col_th_latP
import Theorems.hex_c9.hex_63.Thm_Formalism_L2_Col_th_pr
import Theorems.hex_38.hex_e8.Thm_Formalism_L2_Col_th_prk
import Theorems.hex_7e.hex_d8.Thm_Formalism_L2_Col_tilBaseFv
import Theorems.hex_fe.hex_9a.Thm_Formalism_L2_Col_tilBaseLat
import Theorems.hex_d5.hex_08.Thm_Formalism_L2_Col_tilMove

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col.V1
open Formalism.BasicNotions Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
structure ColHyp (d : ColDat) : Prop where
  sp : SpStd d.toColBase
  host : HostHyp d
  row : RowSame d
  ch : d.Ch.Ok

  lev : d.lev = colLevS d.Ch
  levP : d.levP = (rowTyG d.Ch (rPsharp d.Ch)).inv
variable {d : ColDat} (a : ColArgs d) (h : ColHyp d)
abbrev spl (d : ColDat) : GSplit (X := d.X) (Pr := d.Pr) d.sp.cm := gSplit (X := d.X) (Pr := d.Pr) d.sp.cm d.hPr
abbrev tCls (u : d.what₂.Word) (i : ℕ) (hi : i ≤ d.R.m) : CF.ClsTied (D := d.colRec a) u i hi :=
  classAgreement a h.sp h.host (ptSurj_holds d) u i hi
abbrev tLv (u : d.what₂.Word) (i : ℕ) (hi : i ≤ d.R.m) : CF.LvTied (D := d.colRec a) u (atTTied a h.host u) i hi :=
  levelAgreement a h.sp h.host u i hi
abbrev tTil (u : d.what₂.Word) := tildeLatticeAgreement a h.sp h.host (points_surjective d) u
set_option maxHeartbeats 2000000 in

def formsTied (u : d.what₂.Word) : CF.FormsTied (d.colRec a) u where
  atT := atTTied a h.host u
  cls := fun i hi => tCls a h u i hi
  val := fun i hi => valuationAgreementConcrete a h.sp h.host (ptSurj_holds d) u i hi
  gl := recGLoc a (spl d) h.ch
  gl_K := recGLoc_K a (spl d) h.ch h.host
  glev := fun i hi => recGLev a (spl d) h.ch h.lev h.sp h.host (ptSurj_holds d) u i hi
  lv := fun i hi => tLv a h u i hi
  fMe := fun i hi => formModuleEquivAtPlace a h.sp h.host (ptSurj_holds d) u i hi
  fv := fun i hi => fvTied a h.sp h.host (ptSurj_holds d) u i hi
  upN := fun i hi => stepUpNatTied a h.sp h.host (ptSurj_holds d) u i hi
  dnN := fun i hi => stepDnNatTied a h.sp h.host (ptSurj_holds d) u i hi
  norm := fun i hi => stepNormTie a h.sp h.host (ptSurj_holds d) u i hi
  bw := fun i hi => stepBwTie a h.sp h.host (ptSurj_holds d) u i hi
  clsP := parabolicClassAgreement a h.sp h.host (points_surjective d) u
  valP := parabolicValuationAgreement a h.sp h.host (points_surjective d) u h.row
  normP := normPTied a h.sp h.host (points_surjective d) u h.row
  glevP := recGLevP a (spl d) h.ch h.levP h.sp h.host (points_surjective d) u
  til := tTil a h u
  tilLat := tilBaseLat a h.sp h.host (points_surjective d) (ptSurj_holds d) u
  tilFv := tilBaseFv a h.sp h.host (points_surjective d) (ptSurj_holds d) u
  tilAd := tilAd a h.sp h.host (points_surjective d) (ptSurj_holds d) u
    (tilMove a h.sp (points_surjective d) (ptSurj_holds d) u)
  frExt := recFrExt a (spl d) h.ch h.lev h.levP h.sp h.host (ptSurj_holds d) (points_surjective d) u
    (fun y x => by rw [iXc_eq a h.sp]; rfl)
  eWz := tieEWz a u
  evz := evzTied a h.sp h.host (points_surjective d) (ptSurj_holds d) u
    (tilMove a h.sp (points_surjective d) (ptSurj_holds d) u) _
    (fun s => by rw [stepValTied_eY]; rfl)
  jM := tieJM a u
  per := perTied a u (per_onto_dat d a)
  DGam := rfl
abbrev tAtO : AtTOwed a h.sp h.host :=
  ⟨attDisc a h.sp, atTMoves a h.sp h.host, levelExponentAtT a h.sp h.host (points_surjective d)⟩
abbrev tHermCols : CH.HermCols (d.colRec a) := hermCols a h.sp (ptSurj_holds d) (localLevelIsKOne_everywhere d) (spl d) (iwAll d (spl d))
abbrev tLev0 : LevelZeroConditions a h.sp h.host (ptSurj_holds d) (localLevelIsKOne_everywhere d) (spl d) (iwAll d (spl d)) (tAtO a h) :=
  baseLevelConditions a h.sp h.host (ptSurj_holds d) (localLevelIsKOne_everywhere d) (spl d) (iwAll d (spl d)) (tAtO a h)
def tHerm : CH.ColsHerm (d.colRec a) :=
  colsHerm a h.sp h.host (ptSurj_holds d) (localLevelIsKOne_everywhere d) (spl d) (iwAll d (spl d)) (tAtO a h)
    { levelZeroCompatibility := levelZeroCompatibility a h.sp h.host (ptSurj_holds d) (localLevelIsKOne_everywhere d) (spl d) (iwAll d (spl d)) (tAtO a h) (tLev0 a h)
      ad := adTied a h.sp h.host (ptSurj_holds d) (localLevelIsKOne_everywhere d) (spl d) (iwAll d (spl d)) (tAtO a h) rfl
      piG := piGConst a h.sp h.host (ptSurj_holds d) (localLevelIsKOne_everywhere d) (spl d) (iwAll d (spl d)) (tAtO a h) (tLev0 a h)
      stabMap := stabMapTied a h.sp h.host (points_surjective d) (ptSurj_holds d) (localLevelIsKOne_everywhere d) (spl d) (iwAll d (spl d)) _ _
      fvI := formValueAgreement a h.sp h.host (ptSurj_holds d) (localLevelIsKOne_everywhere d) (spl d) (iwAll d (spl d)) (tAtO a h) }
set_option maxHeartbeats 4000000 in

theorem tJoint (u : d.what₂.Word) : CF.Joint (tHerm a h) u (formsTied a h u) where
  eV := rfl
  piU := rfl
  res := rfl
  car0 := characters_level_zero_agree a h.sp h.host (ptSurj_holds d) (localLevelIsKOne_everywhere d) (spl d) (iwAll d (spl d)) u
  carI := fun i h1 hm => th_carI a h.sp h.host (ptSurj_holds d) (localLevelIsKOne_everywhere d) (spl d) (iwAll d (spl d)) u i h1 hm
  carP := th_carP a h.sp h.host (points_surjective d) u
  lattice₂ := th_latP a h.sp h.host (points_surjective d) u
  pr := fun i hi v c z z' hz => th_pr (atTTied a h.host u) (fun i hi => levelAgreement a h.sp h.host u i hi) i hi v c z z' hz
  prk := fun i hi v c z z' hz => th_prk (atTTied a h.host u) (fun i hi => levelAgreement a h.sp h.host u i hi) i hi v c z z' hz
  z0 := joint_lastVector a h.sp h.host (points_surjective d) u
  ga := th_ga a h.sp h.host (points_surjective d) u
  sp := th_joint_sp a h.sp (ptSurj_holds d) (localLevelIsKOne_everywhere d) (spl d) (iwAll d (spl d)) h.ch u
  piG := th_joint_piG a h.sp h.host (ptSurj_holds d) (localLevelIsKOne_everywhere d) (spl d) (iwAll d (spl d)) (tAtO a h) h.ch (tLev0 a h) u
  fr0 := jointLevel_frame_zero a h.sp h.host (ptSurj_holds d) (localLevelIsKOne_everywhere d) (spl d) (iwAll d (spl d)) h.ch h.lev u
def colsTied : CF.ColsTied (d.colRec a) where
  herm := tHerm a h
  forms := fun u => formsTied a h u
  joint := fun u => tJoint a h u
  gl_const := fun _ _ => rfl
  chi := recGLoc_chi a (spl d) h.ch
  fr_const := fun u u' i hi him => recGLev_fr_const a (spl d) h.ch h.lev h.sp h.host (ptSurj_holds d) u u' i hi him
  frP_const := fun u u' => (recGLevP_fr a (spl d) h.ch h.levP h.sp h.host (points_surjective d) u).trans
    (recGLevP_fr a (spl d) h.ch h.levP h.sp h.host (points_surjective d) u').symm
def formsOwed (u : d.what₂.Word) : Formalism.L2.Col.FormsOwed a h.sp h.host (ptSurj_holds d) u where
  gl := (formsTied a h u).gl
  gl_K := (formsTied a h u).gl_K
  glev := (formsTied a h u).glev
  fMe := (formsTied a h u).fMe
  fv := (formsTied a h u).fv
  upN := (formsTied a h u).upN
  dnN := (formsTied a h u).dnN
  clsP := (formsTied a h u).clsP
  valP := (formsTied a h u).valP
  normP := (formsTied a h u).normP
  glevP := (formsTied a h u).glevP
  til := (formsTied a h u).til
  tilLat := (formsTied a h u).tilLat
  tilFv := (formsTied a h u).tilFv
  tilAd := (formsTied a h u).tilAd
  frExt := (formsTied a h u).frExt
  eWz := (formsTied a h u).eWz
  evz := (formsTied a h u).evz
  jM := (formsTied a h u).jM
  per := (formsTied a h u).per
set_option maxHeartbeats 4000000 in

def colsOwed : Formalism.L2.Col.ColsOwed a h.sp h.host (ptSurj_holds d) where
  forms := formsOwed a h
  herm := tHerm a h
  joint := tJoint a h
  gl_const := (colsTied a h).gl_const
  chi := (colsTied a h).chi
  fr_const := (colsTied a h).fr_const
  frP_const := (colsTied a h).frP_const
def colsTiedD {D : D7} (e : D.colRec = d.colRec a) : Formalism.L2.Forms.ColsTied D :=
  columnsAgreement_of_eq e (colsTied a h)
end Formalism.L2.Col.V1


