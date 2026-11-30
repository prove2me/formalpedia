-- Prove2me | solution 1 for GlobalTheory.subsingleton_of_stableRangeLe_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:42:04.417985+00:00
-- url     : https://prove2.me/submissions/d783a66e-ee6d-4e4e-b0d7-71138ea4db7f

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_07.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_StabDirectedSystem
import Definitions.hex_c7.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExactAtUnimodularSeqsOfLinkNilCoordSubspace
import Definitions.hex_46.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_LinksUnimodularSeqExactInStableRange
import Definitions.hex_3d.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainCycleBoundedByCone
import Definitions.hex_ca.hex_57.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExactAtUnimodularSeqsOfAddStableRankLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix UpperTheory.V.KL
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (R : Type) [CommRing R] (h : StableRangeLe R 0) :
    Subsingleton R := by
  have hu : Unimodular R (fun _ : Fin 1 => (1 : R)) :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨0, rfl⟩) isUnit_one
  obtain ⟨t, ht⟩ := h 0 le_rfl (fun _ => 1) hu
  have h1 : (1 : R) ∈ Ideal.span (Set.range fun i : Fin 0 => (1 : R) + t i * 1) := by
    rw [show Ideal.span (Set.range fun i : Fin 0 => (1 : R) + t i * 1) = ⊤ from ht]
    exact Submodule.mem_top
  rw [Set.range_eq_empty, Ideal.span_empty, Ideal.mem_bot] at h1
  exact subsingleton_of_zero_eq_one h1.symm
end GlobalTheory
