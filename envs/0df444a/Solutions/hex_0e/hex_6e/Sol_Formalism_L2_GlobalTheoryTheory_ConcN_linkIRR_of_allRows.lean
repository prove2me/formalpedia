-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ConcN.linkIRR_of_allRows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T04:46:34.985345+00:00
-- url     : https://prove2.me/submissions/aef97873-cc49-49c8-bd1c-0074e96787fb

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_95.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_DominantNumbersEighthOfSharp
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP
import Theorems.hex_0e.hex_49.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_link_irreducible_all_rows
import Theorems.hex_a7.hex_01.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_dominant_numbers_sharp_holds
import Theorems.hex_7d.hex_f7.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_share_from_count


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ConcN
open Formalism Formalism.LFunctionChainParameters Formalism.L2.Col Formalism.L2.GlobalTheoryTheory.FamCol
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders
namespace Formalism.L2.GlobalTheoryTheory.ConcN
theorem _root_.solution :
    ∀ (eps Cs c : ℝ), 0 < eps → eps ≤ 1 → 0 < c → ∀ (Fm : FamP eps),
      (∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ∃ A : AllRows (Fm.D x i),
        LabelCountGoodInjective A ∧
        CountAllRows A (epsC c (Fm.D x i).R.r (Fm.D x i).R.f) ∧
        WeightAllRows A ∧
        SizesRec (Fm.D x i) x Fm.ez Cs) →
      LinkIRR Fm :=
  link_irreducible_all_rows Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.share_from_count Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.dominant_numbers_sharp_holds
end Formalism.L2.GlobalTheoryTheory.ConcN
