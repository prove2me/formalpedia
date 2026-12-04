-- Prove2me | solution 1 for GlobalTheory.CharValCompare.isFr_detFr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:20:08.328296+00:00
-- url     : https://prove2.me/submissions/702ec714-f6a1-4944-8e11-6d087b3d97a9

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Counterexamples_PlaceInjectivity_StandardDeterminantUnits
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Theorems.hex_3c.hex_da.Thm_GlobalTheory_CharValCompare_intAt_iff
import Theorems.hex_5e.hex_5f.Thm_GlobalTheory_CharValCompare_dt_ne
import Theorems.hex_ea.hex_8e.Thm_GlobalTheory_CharValCompare_gen_detI
import Theorems.hex_f0.hex_fe.Thm_GlobalTheory_CharValCompare_mem_localization_rank_one_lattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
noncomputable section
open GlobalTheory GlobalTheory.CharValCompare
open Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.Ker GlobalTheory.Survey.StandardDeterminantUnits
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace GlobalTheory.CharValCompare
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {N : Submodule (𝓞 E) (Sp E n)} {f : Sp E n ≃ₗ[E] Sp E n} (hf : IsFr P N f) :
    IsFr P (lat1 (detI N)) (detFr f) := by
  intro x
  rw [mem_localization_rank_one_lattice, (gen_detI hf).2, stdAt, mem_localization_standardLattice, Fin.forall_fin_one, intAt_iff]
  have : detFr f x 0 = dt f * x 0 := rfl
  rw [this, map_mul]
  exact mul_le_iff_le_one_right (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (dt_ne _)))
end GlobalTheory.CharValCompare
