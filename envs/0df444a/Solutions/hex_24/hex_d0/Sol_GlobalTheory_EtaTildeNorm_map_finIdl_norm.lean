-- Prove2me | solution 1 for GlobalTheory.EtaTildeNorm.map_finIdl_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:40:17.983537+00:00
-- url     : https://prove2.me/submissions/547efff0-0396-4bb7-9230-90d02731b8bc

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_6c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOfBalanced
import Definitions.hex_b1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedEtaCharacterKillsFiniteIdeleNorm
import Theorems.hex_4c.hex_10.Thm_GlobalTheory_EtaTildeNorm_eq_one
import Theorems.hex_fb.hex_30.Thm_Formalism_L2_Col_Occurs_eq_one
import Theorems.hex_0a.hex_0a.Thm_GlobalTheory_SplitWeil_HasConductor_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
namespace GlobalTheory.EtaTildeNorm
theorem _root_.solution : ∀ (D : D7) (χ : HChar D.host.E), Formalism.L2.Host.IsEtaT D.host χ →
    ∀ x : (AE D)ˣ, χ.1 (finIdl D (x * sgU D x)) = 1 :=
  fun D χ hχ x => GlobalTheory.EtaTildeNorm.eq_one D χ hχ x
end GlobalTheory.EtaTildeNorm
