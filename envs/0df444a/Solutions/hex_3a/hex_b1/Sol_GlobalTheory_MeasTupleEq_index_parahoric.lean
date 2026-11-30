-- Prove2me | solution 1 for GlobalTheory.MeasTupleEq.index_parahoric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:46:03.230373+00:00
-- url     : https://prove2.me/submissions/08cf1a5b-7f52-4ed2-b9e5-f2186d9022f2

import Mathlib
import Definitions.hex_1d.hex_b6.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedMY
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_UnramifiedMeasureTuples
import Definitions.hex_b9.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_IsEmptyPlacesReferenceTuple
import Definitions.hex_0c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MyTiedNotMeasTupleTied
import Theorems.hex_62.hex_ec.Thm_GlobalTheory_MeasTupleEq_map_residue_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta IsDedekindDomain NumberField GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedMeasureTuples Formalism.UG.P
open GlobalTheory GlobalTheory.MeasTupleEq
namespace GlobalTheory.MeasTupleEq
theorem _root_.solution (O : Type) [CommRing O] [IsLocalRing O] (r d : ℕ) :
    (parahoric (IsLocalRing.maximalIdeal O) r d).index =
      (parahoric (⊥ : Ideal (IsLocalRing.ResidueField O)) r d).index := by
  rw [← Subgroup.index_comap_of_surjective _ (map_residue_surjective O (r + d))]
  congr 1
  ext h
  rw [Subgroup.mem_comap]
  refine forall_congr' fun i => forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [Ideal.mem_bot]
  exact (IsLocalRing.residue_eq_zero_iff _).symm
end GlobalTheory.MeasTupleEq
