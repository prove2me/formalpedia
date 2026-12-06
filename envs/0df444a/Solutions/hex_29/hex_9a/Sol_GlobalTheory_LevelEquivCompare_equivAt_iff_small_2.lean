-- Prove2me | solution 2 for GlobalTheory.LevelEquivCompare.equivAt_iff_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:46:19.006772+00:00
-- url     : https://prove2.me/submissions/3df182b1-a606-4bd2-acf2-fb9dcdee2c13

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_34.hex_6c.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnDefC
import Definitions.hex_1b.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ColumnDataLaws
import Definitions.hex_37.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ActLevAndActBC
import Definitions.hex_d6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEmbExt
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivAtRecordOfEquivRow
import Theorems.hex_88.hex_86.Thm_GlobalTheory_LevelEquivCompare_actLev_congr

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
theorem _root_.solution (hA : T.Q.l.A = 1) (hM : Match O Y) (hlift : ∀ g, ∃ k, IsLift R i g k)
    (κ : WeightFamilies.Wt D ((i : ℕ) + 1)) (cc : Y.U.Comp → ℂ) : O.EquivAt κ cc ↔ ClauseSmall Y R cc (wtA κ) κ.n := by
  have e : actLev (Xo := T.Q.Xo ((i : ℕ) + 1)) T.Q.c Y.lev = actLev T.Q.c O.lev2 := actLev_congr hA hM
  unfold ClauseSmall
  rw [e]
  exact ⟨fun h g f hf => ⟨(h g _ (hlift g).choose_spec f hf).1, fun k hk x => (h g k hk f hf).2 x⟩,
    fun h g k hk f hf => ⟨(h g f hf).1, fun x => (h g f hf).2 k hk x⟩⟩
end GlobalTheory.LevelEquivCompare
