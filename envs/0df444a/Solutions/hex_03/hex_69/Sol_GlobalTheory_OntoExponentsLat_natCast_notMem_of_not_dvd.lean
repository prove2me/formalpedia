-- Prove2me | solution 1 for GlobalTheory.OntoExponentsLat.natCast_notMem_of_not_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:28:49.613064+00:00
-- url     : https://prove2.me/submissions/2d7f7ebb-c74b-40f7-beec-7cb5634076b6

import Mathlib
import Definitions.hex_53.hex_39.Def_Formalism_PieriBlockIdeals_StatementLA
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_ee.hex_78.Def_Formalism_LocalToGlobal_Divisibility_RowLat
import Definitions.hex_ca.hex_06.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ProdInitialMinorsMemDetSpan
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_d5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulMemLocPOfVal
import Definitions.hex_49.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeylRowActionMemWeylLatticeSquare
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Definitions.hex_a4.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumExactExponentsSmulMemLocalizedCoeffLattice
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.L2.DIV
noncomputable section
open GlobalTheory GlobalTheory.OntoExponentsLat
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.OntoExponentsLat
theorem _root_.solution [StarRing K] (w : HeightOneSpectrum (𝓞 K)) {m : ℕ}
    (hm : ¬ Formalism.EigenvalueLevelCeiling.plc w ∣ m) : (m : 𝓞 K) ∉ w.asIdeal := by
  intro h
  apply hm
  have h1 : ((m : ℕ) : 𝓞 K ⧸ w.asIdeal) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk w.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
    exact h
  unfold Formalism.EigenvalueLevelCeiling.plc
  exact (CharP.cast_eq_zero_iff (𝓞 K ⧸ w.asIdeal) (ringChar (𝓞 K ⧸ w.asIdeal)) m).1 h1
end GlobalTheory.OntoExponentsLat
