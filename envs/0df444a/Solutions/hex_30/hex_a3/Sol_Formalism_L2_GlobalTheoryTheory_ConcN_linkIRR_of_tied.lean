-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ConcN.linkIRR_of_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:15:29.816477+00:00
-- url     : https://prove2.me/submissions/90b04440-0767-4520-8041-7ff8cb49f0ad

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_95.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_DominantNumbersEighthOfSharp
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP
import Theorems.hex_99.hex_7d.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_link_irreducible_tied
import Theorems.hex_b4.hex_8e.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_bad_rank_union_bound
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
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.L2.GlobalTheoryTheory.ConcN
theorem _root_.solution :
    ∀ (eps Cs c : ℝ), 0 < eps → eps ≤ 1 → 0 < c → ∀ (Fm : FamP eps) (k : Type) [Field k]
      (HH : ∀ x, Fm.Ix x → Type) [∀ x i, AddCommGroup (HH x i)] [∀ x i, Module k (HH x i)]
      [∀ x i, FiniteDimensional k (HH x i)] (e₁ e₂ : ∀ x i, HH x i →ₗ[k] HH x i),
      (∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, SizesRec (Fm.D x i) x Fm.ez Cs ∧
        CountBoundForCompatibleRowsRecursive (Fm.D x i) (HH x i) (e₁ x i) (e₂ x i) (epsC c (Fm.D x i).R.r (Fm.D x i).R.f)
          (Wg (Fm.D x i).R.f (Fm.D x i).R.m (Fm.D x i).R.r ((Fm.D x i).host.g 0) (Fm.D x i).host.q (Fm.D x i).host.d)
          (Wg (Fm.D x i).R.f (Fm.D x i).R.m (Fm.D x i).R.r ((Fm.D x i).host.g 1) (Fm.D x i).host.q (Fm.D x i).host.d)) →
      LinkIRR Fm :=
  link_irreducible_tied Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.share_from_count Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.bad_rank_union_bound Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.dominant_numbers_sharp_holds
end Formalism.L2.GlobalTheoryTheory.ConcN
