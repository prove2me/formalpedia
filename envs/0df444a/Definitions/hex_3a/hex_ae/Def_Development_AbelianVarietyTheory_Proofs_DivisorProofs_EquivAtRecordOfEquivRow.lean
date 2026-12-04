-- Prove2me | Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivAtRecordOfEquivRow
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivAtRecordOfEquivRow
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T03:46:43.719611+00:00
-- url     : https://prove2.me/theorems/3aaec05c-86cb-51cc-a176-192f7577034e
-- title:
--   Equiv At Record Of Equiv Row
-- statement:
--   Definitions and structural lemmas for Equiv At Record Of Equiv Row, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivAtRecordOfEquivRow.lean

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_34.hex_6c.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnDefC
import Definitions.hex_1b.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ColumnDataLaws
import Definitions.hex_37.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ActLevAndActBC
import Definitions.hex_d6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEmbExt
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LevelEquivCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.FieldBC GlobalTheory.IndefiniteRowSideFullHecke.ColumnDataLaws
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Field
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c c' : Coeff l} (hle : c.F ≤ c'.F) {r : ℕ}
end Field
section Action
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c c' : Coeff l} (hle : c.F ≤ c'.F) {r : ℕ} {G : Type} [Group G]
  {lev : G → (Dw.La →ₗ[𝓞 D.host.E] Dw.La) × (Dw.La →ₗ[𝓞 D.host.E] Dw.La)}
end Action
section Weights
variable {D : D7}
def wtOf (j : ℕ) {a : (D.host.E →+* ℂ) × ℕ → ℕ} {n : ℕ} (ha : Dom a n) : WeightFamilies.Wt D j where
  aP t i := a (DV.tauEmb D t, i)
  aM t i := a (ComplexEmbedding.conjugate (DV.tauEmb D t), i)
  aPlus_antitone _ _ _ hik := ha.1 _ hik
  aM_anti _ _ _ hik := ha.1 _ hik
  n := n
  n_even := ha.2
end Weights
section Compare
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} {i : Fin D.R.m}
section Second
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (Y : RowDat T G i) (R : RealDat D A Ks)
def ClauseBig (cc : Y.U.Comp → ℂ) (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ g : G, ∀ f ∈ cusp (T.Q.Xo ((i : ℕ) + 1)) Y.c' Y.U' a n, Y.act' g f ∈ cusp (T.Q.Xo ((i : ℕ) + 1)) Y.c' Y.U' a n ∧
    ∀ κ, IsLift R i g κ → ∀ x, Y.phi cc (Y.act' g f) x = chiDetW R i g * Y.phi cc f (x * κ)
def phiSmall (cc : Y.U.Comp → ℂ) (f : T.R ((i : ℕ) + 1)) : GA D (Wc D i) → ℂ :=
  adel (Wc D i) Y.dict (muPin (Wc D i) Y.dict Y.mu cc) (rdU Y.U f)
def ClauseSmall (cc : Y.U.Comp → ℂ) (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ g : G, ∀ f ∈ T.cuspA ((i : ℕ) + 1) a n, actLev T.Q.c Y.lev g f ∈ T.cuspA ((i : ℕ) + 1) a n ∧
    ∀ κ, IsLift R i g κ → ∀ x, phiSmall Y cc (actLev T.Q.c Y.lev g f) x = chiDetW R i g * phiSmall Y cc f (x * κ)
end Second
variable [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {Tp : Type} {tup : Tp → T0}
def Match (O : OMDat T.toCore R i Tp tup) (Y : RowDat T G i) : Prop := ∀ g, (Y.lev g).1 = O.lev g
def rowOf (O : OMDat T.toCore R i Tp tup) : RowDat T G i where
  c' := O.c'
  hle := O.hle
  lev := O.lev2
  hV := O.hV
def bigCoeff {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {l : Level H} (c : Coeff l) : Coeff l where
  F := c.F ⊔ D.what₂.embLL.toRatAlgHom.fieldRange
  fin := by
    haveI := c.fin
    haveI : FiniteDimensional ℚ D.what₂.embLL.toRatAlgHom.fieldRange :=
      (AlgEquiv.ofInjectiveField D.what₂.embLL.toRatAlgHom).toLinearEquiv.finiteDimensional
    infer_instance
  conj τ a := (le_sup_left : c.F ≤ _) (c.conj τ a)
  zeta_mem := (le_sup_left : c.F ≤ _) c.zeta_mem
  le := c.le.trans le_sup_left
variable (R) in

def omOf (Y : RowDat T G i) : OMDat T.toCore R i Empty Empty.elim where
  c' := bigCoeff Y.c'
  hle := Y.hle.trans le_sup_left
  jL := D.what₂.embLL.codRestrict (bigCoeff Y.c').F fun x =>
    (le_sup_right : D.what₂.embLL.toRatAlgHom.fieldRange ≤ _) ⟨x, rfl⟩
  hV := Y.hV
  c0' := 0
  lev g := (Y.lev g).1
  dδ t := t.elim
  Cl' t := t.elim
  fCl t := t.elim
  bad t := t.elim
  Lh t := t.elim
  La t := t.elim
  Nc t := t.elim
  gam t := t.elim
  vol t := t.elim
  ep t := t.elim
  B t := t.elim
  epF t := t.elim
  io := 0
  hw := 0
  φ t := t.elim
  w t := t.elim
  U₂ t := t.elim
  dict₂ t := t.elim
  xi t := t.elim
  thAd t := t.elim
  Plc t := t.elim
variable {O : OMDat T.toCore R i Tp tup} {Y : RowDat T G i}
variable (O) in

def TiesFirst (F : Face D A) : Prop :=
  LawsJ T ∧ R.Char F ∧ VStd D i ∧ T.chiW ((i : ℕ) + 1) T.σ₀ = R.mu0 ((i : ℕ) + 1) ∧
    IsModelBaseFrameFamily (R.MW i (sg0 D A)) (rank_Wc i) (T.x₀ ((i : ℕ) + 1) T.σ₀) ∧ T.Q.l.Mb = ∏ PP ∈ R.Pg, PP.asIdeal ∧
    LevIs R i (iotaW T i) T.Q.l.M (Mfr T.Q.l) O.lev ∧ ActLev (Xo := T.Q.Xo ((i : ℕ) + 1)) T.Q.c O.lev2
end Compare
def RowFirst : Prop :=
  ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m) (T : CoreJ D)
    [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (F : Face D A) (i : Fin D.R.m) (Tp : Type) (tup : Tp → T0)
    (O : OMDat T.toCore R i Tp tup), TiesFirst O F →
      ∃ cc, CUnit cc ∧ ∀ κ : WeightFamilies.Wt D ((i : ℕ) + 1), κ.n = (Vc D i).rank → O.EquivAt κ cc
def RowFirstFrame : Prop :=
  ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m) (T : CoreJ D)
    [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (F : Face D A) (i : Fin D.R.m) (Tp : Type) (tup : Tp → T0)
    (O : OMDat T.toCore R i Tp tup), TiesFirst O F →
      ∃ cc, CUnit cc ∧ (rowOf O).FrameConst R cc ∧ ∀ κ : WeightFamilies.Wt D ((i : ℕ) + 1), κ.n = (Vc D i).rank → O.EquivAt κ cc
def RowSecond : Prop :=
  ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m) (T : CoreJ D)
    [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (F : Face D A) (i : Fin D.R.m) (Y : RowDat T G i),
    Y.Ties R F → Y.EquivAt R
def RowSecondFrame : Prop :=
  ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m) (T : CoreJ D)
    [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (F : Face D A) (i : Fin D.R.m) (Y : RowDat T G i),
    Y.Ties R F → Y.EquivFrameAt R
end GlobalTheory.LevelEquivCompare


