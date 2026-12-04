-- Prove2me | solution 1 for GlobalTheory.VolAt.ClosureLat.exists_box_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:42:49.866222+00:00
-- url     : https://prove2.me/submissions/d7cf03a4-b781-4f46-bc09-95b000ca121b

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_dd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLat
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemClosureIffMapMemMatrixHomLatticeCompletion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VolAt
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Matrix
open GlobalTheory.VolAt.ClosureLat
variable {X : Type} [TopologicalSpace X]
namespace GlobalTheory.VolAt.ClosureLat
theorem _root_.solution {ι : Type} [Fintype ι] (x : X) (B : ℕ → Set X) (hB : Antitone B)
    (h : ∀ U ∈ nhds x, ∃ n, B n ⊆ U) (V : Set (ι → X)) (hV : V ∈ nhds (fun _ => x)) :
    ∃ n, {d : ι → X | ∀ i, d i ∈ B n} ⊆ V := by
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨I, -, t, ht, hsub⟩ := hV
  choose n hn using fun i => h (t i) (ht i)
  refine ⟨∑ i, n i, fun d hd => hsub fun i _ => hn i (hB ?_ (hd i))⟩
  exact Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
end GlobalTheory.VolAt.ClosureLat
