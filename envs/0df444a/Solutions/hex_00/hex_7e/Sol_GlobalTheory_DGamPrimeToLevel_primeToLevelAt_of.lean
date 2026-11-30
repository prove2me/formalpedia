-- Prove2me | solution 1 for GlobalTheory.DGamPrimeToLevel.primeToLevelAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:30:42.036445+00:00
-- url     : https://prove2.me/submissions/62ab575d-38e4-4209-9640-04813a8d3f42

import Mathlib
import Definitions.hex_2f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LatticeAutomorphismLcm
import Definitions.hex_82.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DGamCoprime
import Definitions.hex_a3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimeLeSuccOfDvdMinkM
import Definitions.hex_dc.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntSmulMem
import Definitions.hex_10.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardDvdSumTracePow
import Definitions.hex_5a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimesLargeOfSizesUsed
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_DGamPrimeToLevel_minkMult_minkM
import Theorems.hex_fb.hex_f8.Thm_GlobalTheory_DGamPrimeToLevel_primeToLevel_of_dvd
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DGamPrimeToLevel
open Formalism.BasicNotions Formalism.MainNotions NumberField GlobalTheory.IndefiniteRowSideFullHecke.LatticeAutomorphismLcm
namespace GlobalTheory.DGamPrimeToLevel
theorem _root_.solution (hM : Formalism.HermitianLatticeCounting.S6.MinkowskiBound) {D : D7} (h : PrimesLarge D) (hD : DGamDef D)
    (hC : DGamChoice_at D) : PrimeToLevelAt D := by
  intro u μ
  rw [hD.one u u μ]
  exact primeToLevel_of_dvd h (hC _ (minkMult_minkM hM _) u)
end GlobalTheory.DGamPrimeToLevel
