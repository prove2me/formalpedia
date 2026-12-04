-- Prove2me | solution 1 for GlobalTheory.HeckeEps.gaussTerm_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:30:52.051996+00:00
-- url     : https://prove2.me/submissions/00b2aadb-78d4-407b-913d-d8b00e93f6a5

import Mathlib
import Definitions.hex_2d.hex_8c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CompletedLStripBounds
import Definitions.hex_8c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueIsStandardAdeleCharUnramifiedCMBase
import Definitions.hex_61.hex_05.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualLatticeDifferentIndex
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Theorems.hex_c7.hex_44.Thm_P2M_GlobalTheory_HeckeEps_gaussTerm_congr__15e28e7b1742
import Theorems.hex_a4.hex_50.Thm_GlobalTheory_HeckeEps_valuation_sub_le
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes (AF psiV)
open Formalism.L2.Host (unif atFin unif_spec IsUnitAt)
open GlobalTheory GlobalTheory.HeckeEps
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.HeckeEps
theorem _root_.solution {χ : HChar E} {w : HeightOneSpectrum (𝓞 E)} {a : ℕ} (hχ : LevelLe χ w a) {c : Eˣ}
    (hc : w.valuation E (c : E) = WithZero.exp (-((a + diffExp w : ℕ) : ℤ))) {y y' : 𝓞 E} (hy : y ∉ w.asIdeal) (hy' : y' ∉ w.asIdeal)
    (h : y - y' ∈ w.asIdeal ^ a) : gaussTerm χ w c y = gaussTerm χ w c y' :=
  gaussTerm_congr' hχ hc ((w.valuation_eq_one_iff_notMem (K := E)).2 hy) ((w.valuation_eq_one_iff_notMem (K := E)).2 hy')
    (valuation_sub_le h)
end GlobalTheory.HeckeEps
