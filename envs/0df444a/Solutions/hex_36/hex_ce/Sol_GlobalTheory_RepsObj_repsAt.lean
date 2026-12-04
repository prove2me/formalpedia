-- Prove2me | solution 1 for GlobalTheory.RepsObj.repsAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:55:45.657591+00:00
-- url     : https://prove2.me/submissions/74aa1d86-2c35-4358-ae80-2c00a73e9a89

import Mathlib
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfFiniteIndex
import Definitions.hex_ca.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SplitOffBadOfSuppSplitOff
import Definitions.hex_c1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardFrameOfDiagonalStages
import Definitions.hex_e1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TendstoSmulZeroOfCompact
import Definitions.hex_d6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitaryOfOrderDvd
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_8f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfOpenCompact
import Theorems.hex_9c.hex_0e.Thm_GlobalTheory_RepsObj_exists_isBad
import Theorems.hex_44.hex_d0.Thm_GlobalTheory_RepsObj_exists_isAdReps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open scoped TensorProduct Matrix ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RepsObj
open GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting hiding levJ
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.DIV
variable {D : D7} {T : Type} (L : LevCh D T) (i : Fin D.R.m) (t : T)
namespace GlobalTheory.RepsObj
theorem _root_.solution (hβ : IsSDFrame (Vc D i) (L.βV i) (L.ΛV i) 1) (hp : (Vc D i).IsPosDef) {N : ℕ} (hN : 0 < N) : RepsAt L i t N := by
  obtain ⟨bad, hb, hd⟩ := exists_isBad L t hN
  obtain ⟨n, h, gam, h1, h2, h3, -⟩ := exists_isAdReps L i t hβ hp hb one_pos
  exact ⟨n, _, _, bad, _, gam, 1, hb, hd, h1, h2, h3⟩
end GlobalTheory.RepsObj
