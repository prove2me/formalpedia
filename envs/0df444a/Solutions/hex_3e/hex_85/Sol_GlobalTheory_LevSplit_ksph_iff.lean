-- Prove2me | solution 1 for GlobalTheory.LevSplit.ksph_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:00:14.183158+00:00
-- url     : https://prove2.me/submissions/acd57be6-4855-4ea8-9594-810c7bed6824

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Theorems.hex_53.hex_71.Thm_GlobalTheory_LevSplit_swp_bij
import Theorems.hex_ea.hex_29.Thm_GlobalTheory_LevSplit_latHat_iff
import Theorems.hex_de.hex_f8.Thm_GlobalTheory_LevSplit_stab_gen
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevSplit
open Formalism.IndefR.Lev Formalism.L2.DIV
variable {D : D7}
namespace GlobalTheory.LevSplit
theorem _root_.solution (V : HSp D) (g : GA D V) : g ∈ KsphC V ∅ ↔ g ∈ GfC V ∧
    (∀ y ∈ Formalism.L2.Herm.hatL (F := D.host.F) (L0sub V),
      (finE V g).1 *ᵥ y ∈ Formalism.L2.Herm.hatL (F := D.host.F) (L0sub V)) ∧
    ∀ y ∈ Formalism.L2.Herm.hatL (F := D.host.F) (L0sub V),
      ((finE V g)⁻¹).1 *ᵥ y ∈ Formalism.L2.Herm.hatL (F := D.host.F) (L0sub V) := by
  have := stab_gen (swp D.host.F D.host.E) swp_bij.2
    (Formalism.MainNotions.StandardLattice.latHat D.host.F D.host.E (L0sub V : Set (Fin V.rank → D.host.E)))
    (Formalism.L2.Herm.hatL (F := D.host.F) (L0sub V)) (latHat_iff (L0sub V)) (finHom V g)
  constructor
  · rintro ⟨h1, h2, _⟩
    exact ⟨h1, this.1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, this.2 h2, fun v hv => absurd hv (Finset.notMem_empty v)⟩
end GlobalTheory.LevSplit
