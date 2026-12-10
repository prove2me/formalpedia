-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ConcN.linkIRR_of_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:15:27.362201+00:00
-- url     : https://prove2.me/submissions/c1836698-15c9-4f1e-9981-24ffe098afd1

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_95.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_DominantNumbersEighthOfSharp
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP
import Theorems.hex_b3.hex_ca.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_link_irreducible_inputs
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
      [∀ x i, FiniteDimensional k (HH x i)] (e₁ e₂ : ∀ x i, HH x i →ₗ[k] HH x i) (PP : ∀ x, Fm.Ix x → Fin 2 → ℝ),
      (∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
        AllRowsRec (Fm.D x i) (HH x i) (e₁ x i) (e₂ x i) ∧
        CountRec (HH x i) (e₁ x i) (e₂ x i) (epsC c (Fm.D x i).R.r (Fm.D x i).R.f) (PP x i) ∧
        WeightRec (Fm.D x i) (PP x i) ∧
        SizesRec (Fm.D x i) x Fm.ez Cs) →
      LinkIRR Fm :=
  link_irreducible_inputs Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.share_from_count Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.bad_rank_union_bound Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.dominant_numbers_sharp_holds
end Formalism.L2.GlobalTheoryTheory.ConcN
