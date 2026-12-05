-- Prove2me | solution 1 for GlobalTheory.WeilSplit.split_det
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:52:44.890372+00:00
-- url     : https://prove2.me/submissions/ae344c02-15a5-4ff5-ad00-6d7eb7731c4c

import Mathlib
import Definitions.hex_a7.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitSumStabLattice
import Definitions.hex_e1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceWeilRepLatticeVacuumCharacter
import Definitions.hex_60.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepSchrodingerModelHalfSubstitution
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
import Theorems.hex_bd.hex_2d.Thm_GlobalTheory_WeilSplit_det_split
import Theorems.hex_d8.hex_6a.Thm_GlobalTheory_WeilSplit_mul_det_cut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.WeilSplit
variable {D : D7}
open GlobalTheory.AdelicLatMove (mt_mul mt_one)
variable {b : AE D} (hb : b * b = b) (hc : cA D b = b)
variable {S T : HSp D}
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
theorem solution {e e' : AE D} (he : e * e = e) (he' : e' * e' = e') (h0 : e * e' = 0) (h1 : e * b = e)
    (h2 : e' * (1 - b) = e') (hb' : (1 - b) * (1 - b) = 1 - b) (hc' : cA D (1 - b) = 1 - b) {V : HSp D} {g : GA D V}
    {x : (AE D)ˣ} (hx : IsDetAt (e + e') V g x) :
    x = GlobalTheory.VecInv.detAt e he V (cut b hb hc V g) * GlobalTheory.VecInv.detAt e' he' V (cut (1 - b) hb' hc' V g) := by
  exact Units.ext (hx.trans (det_split h0 (mul_det_cut hb hc V g h1) (mul_det_cut hb' hc' V g h2)))
