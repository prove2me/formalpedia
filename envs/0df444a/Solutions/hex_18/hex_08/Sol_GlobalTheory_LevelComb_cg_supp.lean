-- Prove2me | solution 1 for GlobalTheory.LevelComb.cg_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T05:41:55.77611+00:00
-- url     : https://prove2.me/submissions/3a645f0e-5af3-4dec-be83-8495b8750d9e

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_c8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisOFinsetSum
import Definitions.hex_8a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceCharacterConductorIntegers
import Definitions.hex_3e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawProdLocalCellsDistinctPlaces
import Definitions.hex_39.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceIdempotentUnderEqOfLiesOver
import Definitions.hex_3c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LambdaZeroEqProduct
import Theorems.hex_5f.hex_44.Thm_GlobalTheory_LevelComb_v_mem_S
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9f.hex_e8.Thm_GlobalTheory_SeeSaw_CellProd_idAt_le
import Theorems.hex_3b.hex_c8.Thm_GlobalTheory_SeeSaw_CellProd_mem_idAt
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SeeSaw ValuativeRel GlobalTheory.LocMod
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.LevelComb
open GlobalTheory.FinPl (MxAt idAt)
variable {D : D7} {u : D.what₂.Word} {d : Dat D u} {τ : ∀ j h, Matrix (Fin (d.bes j 0 h).L.rank) (Fin d.Lz.rank) D.host.E}
namespace GlobalTheory.LevelComb
theorem _root_.solution {PP : d.c.Pg} (G : GAt d τ PP.1) {j : ℕ} (hj : j < D.R.m) :
    ∀ w ∈ (G.cg j).support, MxAt (· ∈ d.c.S) w := by
  have hs := G.hs
  have h : ∀ w ∈ (G.cg j).support, IsHalf (G.q.e + cA D G.q.e) w := by
    rcases (by omega : j + 1 ≤ G.s ∨ j = G.s ∨ j = G.s + 1) with h | rfl | rfl
    · exact (G.cg_mid j (G.s - (j + 1)) (by omega)).1
    · exact G.cg_pen.1
    · exact G.cg_top.1
  exact fun w hw a b => GlobalTheory.SeeSaw.CellProd.idAt_le (fun v (hv : v = G.q.v) => hv ▸ v_mem_S G)
    (GlobalTheory.SeeSaw.CellProd.mem_idAt G.q (h w hw a b))
end GlobalTheory.LevelComb
