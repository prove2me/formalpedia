-- Prove2me | solution 2 for GlobalTheory.LevelEquivCompare.forall_equivAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:28:10.022436+00:00
-- url     : https://prove2.me/submissions/0a9e06d5-4d6b-4118-b9b0-ce865ea74e74

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_34.hex_6c.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnDefC
import Definitions.hex_1b.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ColumnDataLaws
import Definitions.hex_37.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ActLevAndActBC
import Definitions.hex_d6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEmbExt
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivAtRecordOfEquivRow
import Theorems.hex_dc.hex_9a.Thm_GlobalTheory_LevelEquivCompare_cuspA_wtOf
import Theorems.hex_57.hex_3a.Thm_GlobalTheory_LevelEquivCompare_inR
import Theorems.hex_dc.hex_31.Thm_GlobalTheory_LevelEquivCompare_levelEquiv_iff_forall
import Theorems.hex_20.hex_f2.Thm_GlobalTheory_LevelEquivCompare_clauseSmall_iff_big
import Theorems.hex_29.hex_9a.Thm_GlobalTheory_LevelEquivCompare_equivAt_iff_small
import Theorems.hex_1b.hex_60.Thm_GlobalTheory_LevelEquivCompare_equivAt_iff_big
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_76.hex_d6.Thm_Formalism_L2_Pj_dom_wtA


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
open GlobalTheory GlobalTheory.LevelEquivCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.FieldBC GlobalTheory.IndefiniteRowSideFullHecke.ColumnDataLaws
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} {i : Fin D.R.m}
variable [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {Tp : Type} {tup : Tp → T0}
variable {O : OMDat T.toCore R i Tp tup} {Y : RowDat T G i}
namespace GlobalTheory.LevelEquivCompare
theorem _root_.solution (h : LawsM T.toCore) (hM : Match O Y) (hlift : ∀ g, ∃ k, IsLift R i g k)
    (hL : ActLev (Xo := T.Q.Xo ((i : ℕ) + 1)) T.Q.c Y.lev) (cc : Y.U.Comp → ℂ) :
    (∀ κ : WeightFamilies.Wt D ((i : ℕ) + 1), κ.n = (Vc D i).rank → O.EquivAt κ cc) ↔ Y.LevelEquiv R cc := by
  have hA : T.Q.l.A = 1 := h.pins.2.1.2
  rw [levelEquiv_iff_forall]
  constructor
  · intro H a ha
    have h1 := (equivAt_iff_small hA hM hlift _ cc).1 (H (wtOf _ ha) rfl)
    refine (clauseSmall_iff_big Y R hL cc _ _).1 ?_
    unfold ClauseSmall at h1 ⊢
    rw [← cuspA_wtOf h (inR i) ha]
    exact h1
  · intro H κ hκ
    rw [equivAt_iff_big hA hM hlift hL, hκ]
    exact H _ (hκ ▸ dom_wtA κ)
end GlobalTheory.LevelEquivCompare
