-- Prove2me | Definitions.hex_65.hex_09.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_UpLReStage
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_UpLReStage
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T06:24:02.880747+00:00
-- url     : https://prove2.me/theorems/6509a4cb-a6f3-59a9-95b3-c0939a5b4175
-- title:
--   Up LRe Stage
-- statement:
--   Definitions and structural lemmas for Up LRe Stage, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/UpLReStage.lean

import Mathlib
import Definitions.hex_78.hex_00.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RelabelledWeight
import Definitions.hex_88.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsBIffCoreB
import Theorems.hex_65.hex_67.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_up
import Theorems.hex_13.hex_35.Thm_Formalism_FourierDecayAlt_P_Dual_alg
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_68.hex_88.Thm_Formalism_G0_AllButLESmithP_up
import Theorems.hex_2c.hex_4f.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_up
import Theorems.hex_c3.hex_73.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Pieri_up
import Theorems.hex_25.hex_38.Thm_Formalism_L2_DIV_QLocJoint_div
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_21.hex_95.Thm_Formalism_L2_Forms_Joint_to0
import Theorems.hex_a1.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_div
import Theorems.hex_c6.hex_7e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_up
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_23.hex_f7.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorLiftingHypotheses_fld
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_99.hex_56.Thm_Formalism_MainNotions_S_ThB_LocOk_to0
import Theorems.hex_9a.hex_7e.Thm_Formalism_MainNotions_S_ThB_StdHyp_to0
import Theorems.hex_be.hex_24.Thm_GlobalTheory_CubeFace_face
import Theorems.hex_2c.hex_d4.Thm_GlobalTheory_DatumLaw_IsMul_div
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_Mem_Chr_HChar_HasInfQ_div
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_Mem_Chr_HChar_HasInf_div
import Theorems.hex_71.hex_25.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_div
import Theorems.hex_41.hex_b8.Thm_GlobalTheory_Mem_Top_LayOfCore_fin
import Theorems.hex_ea.hex_69.Thm_NFOne_nf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem.SRe
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.L2.DIV
  Formalism.MainNotions Formalism.L2.Forms NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.R3.Tr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option genInjectivity false in
set_option genSizeOfSpec false in

structure RowPk (D : D7) : Type 1 where
  G' : Type
  [grp : Group G']
  [fin : Fintype G']
  Pl0 : Type
  T : Type
  A : FamIn D.what₂.LL G' Pl0 T D.R.m
  Ks : Type
  [fld : Field Ks]
  [nf : NumberField Ks]
  [iK : Algebra Ks D.what₂.LL]
  R : RealDat D A Ks
  F : Face D A
  eE : D.what₂.EE →ₗ[ℂ] R.HE.H
attribute [instance] RowPk.grp RowPk.fin RowPk.fld RowPk.nf RowPk.iK
def RowPk.SAt {D : D7} (p : RowPk D) (F₀ : ∀ u, Forms0 D u) : Type 1 := Top.Bl.SAt p.R p.F p.eE F₀
def upL {B : Base} {C : Cols B} (a : Late B C) (S' : SStage B C a.W) (N : ∀ u, Submodule (𝓞 B.LL) (a.V.div.Nu u).V)
    (h : B.Word → ℝ) : Late B C := ⟨a.W, (Db.setDivZ a N h).V, S', a.N, a.G⟩
set_option maxHeartbeats 4000000 in

def RowPk.up {B : Base} {C : Cols B} (a : Late B C) (S' : SStage B C a.W) (N : ∀ u, Submodule (𝓞 B.LL) (a.V.div.Nu u).V)
    (h : B.Word → ℝ) (p : RowPk a.D) : RowPk (upL a S' N h).D :=
  @RowPk.mk (upL a S' N h).D p.G' p.grp p.fin p.Pl0 p.T (famM (upL a S' N h) p.A) p.Ks p.fld p.nf (alg (upL a S' N h) p.iK)
    (real (upL a S' N h) p.R) (face (upL a S' N h) p.F) ((p.eE))
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B}
set_option maxHeartbeats 4000000 in

def pkOf {w : ColW B f T} {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)} (r : RowsT K w Z Wt p0) : RowPk (Late.D Z) where
  G' := _
  Pl0 := _
  T := _
  Ks := _
  A := _
  R := r.r.z.R.toRealDat
  F := r.r.z.F.lv2
  eE := r.r.Y.eE
set_option maxHeartbeats 4000000 in

def LevelThreeCondition (𝒮 : Slots) : Prop :=
  ∀ (K : Ctx) (B : Base) (f : Fr B.toPre) (T : TwDat B) (w : ColW B f T) (Z : w.Lt) (l : Lv3 𝒮 K w Z) (S' : SStage B w.C Z.W)
    (N : ∀ u, Submodule (𝓞 B.LL) (Z.V.div.Nu u).V) (h : B.Word → ℝ),
    ∃ l' : Lv3 𝒮 K w (upL Z S' N h), pkOf l'.what₂ = (pkOf l.what₂).up Z S' N h
set_option maxHeartbeats 4000000 in

def SxMv : Prop :=
  ∀ (K : Ctx) (B : Base) (f : Fr B.toPre) (T : TwDat B) (w : ColW B f T) (Z : w.Lt) (Wt : Set B.places.Pl) (p0 : BaseLevelRowSide (w.D Z))
    (r : RowsT K w Z Wt p0) (col : ColT w Z) (N : ∀ u, Submodule (𝓞 B.LL) (Z.V.div.Nu u).V) (h : B.Word → ℝ)
    (p0' : BaseLevelRowSide (w.D (Db.setDivZ Z N h))) (t : RowsT K w (Db.setDivZ Z N h) Wt p0') (col' : ColT w (Db.setDivZ Z N h)),
    HEq (pkOf t) ((pkOf r).up Z Z.S N h) → Nonempty (SX K B f T w Z Wt p0 r col) →
      Nonempty (SX K B f T w (Db.setDivZ Z N h) Wt p0' t col')
set_option maxHeartbeats 4000000 in

def SameCar {D : D7} (F F' : ∀ u, Forms0 D u) : Prop :=
  ∀ u : D.what₂.Word, (F' u).cls0.lev.Lb = (F u).cls0.lev.Lb ∧ (F' u).cls0.lev.U = (F u).cls0.lev.U ∧
    HEq (F' u).cls0.lev.chi (F u).cls0.lev.chi ∧ (F' u).cls0.y = (F u).cls0.y ∧ (F' u).val0.eY = (F u).val0.eY
set_option maxHeartbeats 4000000 in

def SameStd : Prop :=
  ∀ (B : Base) (f : Fr B.toPre) (T : TwDat B) (w : ColW B f T) (Z : w.Lt) (Zn : New (Late.D Z)) (col : ColT w Z)
    (col' : ColT w (reL Z Zn)) (F₁ : ∀ u, Forms0 (reL Z Zn).D u), SameL Z Zn (fun u => (col.C.forms u).to0) F₁ →
      SameCar F₁ fun u => (col'.C.forms u).to0
end GlobalTheory.Mem.SRe
end


