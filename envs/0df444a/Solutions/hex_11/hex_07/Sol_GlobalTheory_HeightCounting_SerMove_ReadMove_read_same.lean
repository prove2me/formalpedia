-- Prove2me | solution 1 for GlobalTheory.HeightCounting.SerMove.ReadMove.read_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T11:10:18.712902+00:00
-- url     : https://prove2.me/submissions/35c74780-bb6e-4c1b-9201-5c4620e90944

import Mathlib
import Definitions.hex_32.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RealMoveOfParts
import Definitions.hex_df.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadingCoordinatewiseImageEqExtendedData
import Definitions.hex_93.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedStatesCorrespondingFormsSameAdelicFunction
import Theorems.hex_d5.hex_4d.Thm_GlobalTheory_HeightCounting_SerMove_ReadMove_sameMap_of_heq
import Theorems.hex_3e.hex_76.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_MW
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_b8.hex_09.Thm_GlobalTheory_Mem_R3_LiftRead_read_extN
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.TwistChoice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
open GlobalTheory.HeightCounting.SerMove
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open GlobalTheory.Mem.R3.Tr GlobalTheory.TwInputs.Move
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.SerMove GlobalTheory.HeightCounting.SerMove.ReadMove
set_option maxHeartbeats 4000000
namespace GlobalTheory.HeightCounting.SerMove.ReadMove
theorem _root_.solution {B B' : Base} (q : B'.toPre = B.toPre) {f : Fr B.toPre} {f' : Fr B'.toPre} {T : TwDat B} {T' : TwDat B'}
    {w : ColW B f T} {w' : ColW B' f' T'} {Z : w.Lt} {Z' : w'.Lt} {hX : B.fields.Ok} {hX' : B'.fields.Ok}
    {Wt : Set B.places.Pl} {Wt' : Set B'.places.Pl} {z : Dat (w.st Z) w.I hX T Wt} {z' : Dat (w'.st Z') w'.I hX' T' Wt'}
    (hE : ExtN z z') (j : Fin (w.st Z).toD7.R.m) (j' : Fin (w'.st Z').toD7.R.m) (hj : (j : ℕ) = j')
    (φ : (w.st Z).toD7.what₂.LL →+* (w'.st Z').toD7.what₂.LL)
    (hφ : ∀ x, (w'.st Z').toD7.what₂.embLL (φ x) = (w.st Z).toD7.what₂.embLL x)
    (x : Fin (z.R.nW j) → (w.st Z).toD7.what₂.LL) (x' : Fin (z'.R.nW j') → (w'.st Z').toD7.what₂.LL)
    (hx : ∀ (k : Fin (z.R.nW j)) (k' : Fin (z'.R.nW j')), (k : ℕ) = k' → x' k' = φ (x k)) :
    ∀ (σ : (w.st Z).toD7.what₂.LL →+* ℂ) (σ' : (w'.st Z').toD7.what₂.LL →+* ℂ), σ = (w.st Z).toD7.what₂.embLL →
      σ' = (w'.st Z').toD7.what₂.embLL →
      SameMap ((z.R.HW j σ).e ((z.R.FW j).j σ x)) ((z'.R.HW j' σ').e ((z'.R.FW j').j σ' x')) := by
  rintro σ σ' rfl rfl
  obtain ⟨a, b, c, d, l, e, g, -, hW, -, -⟩ := hE.MW j j' hj
  exact sameMap_of_heq q j j' hj _ _ a b c d l e g _ _ hW _ _
    (GlobalTheory.Mem.R3.LiftRead.read_extN q hE j j' hj φ hφ x x' hx)
end GlobalTheory.HeightCounting.SerMove.ReadMove
