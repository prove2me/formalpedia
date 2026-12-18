-- Prove2me | solution 1 for GlobalTheory.Fc.row_hTu_cTmin_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T21:49:08.259487+00:00
-- url     : https://prove2.me/submissions/797e8fdc-87af-4c05-9b3c-74b3325bdbc3

import Definitions.hex_d8.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GenusMassEntry
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_01.hex_11.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ColumnChoiceWithTies
import Definitions.hex_8e.hex_de.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_RowHTuCTmin
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_31.hex_5d.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_volume_eq_mass_rank_two
import Theorems.hex_8e.hex_ce.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_volume_mass_of_genus_rank
import Theorems.hex_0c.hex_45.Thm_Formalism_MainNotions_G_ExtremalProjector_R1
import Theorems.hex_f5.hex_ab.Thm_Formalism_MainNotions_GappedMultiplicityBounds_explicit_bound_family
import Theorems.hex_10.hex_c7.Thm_Formalism_MainNotions_Pk_Closed_of_class
import Theorems.hex_46.hex_66.Thm_Formalism_MainNotions_RT_volTie_of_realTied
import Theorems.hex_bf.hex_4b.Thm_Formalism_MainNotions_StandardLattice_HarishChandraReduction_tuSize_min
import Theorems.hex_c7.hex_49.Thm_Formalism_MainNotions_StandardLattice_volumeMass_of_unfolding
import Theorems.hex_c6.hex_4b.Thm_Formalism_MainNotions_family_property_mono
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_75.hex_2c.Thm_GlobalTheory_Fc_built_val
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory Formalism.MainNotions.RT GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc
open GlobalTheory GlobalTheory.Fc
namespace GlobalTheory.Fc
theorem _root_.solution : (∀ D, MassRatioUnderVolume D) → (∀ D, Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.GenusMassAt D 2) → ∀ (Q : V4.Slot) (Lk : LkT _root_.GlobalTheory.Fc.BundleCondition),
    Row Q Lk fun 𝒜 _ => R1.H_hTu (fun _ y => Formalism.MainNotions.StandardLattice.HarishChandraReduction.cTmin y) 𝒜 := by
  intro hU hG Q Lk
  refine Row.of_sel fun 𝒜 σ s => ?_
  refine Closed.of_class fun Fm _ h hle => ?_
  obtain ⟨κ, -, -, t⟩ := s Fm h.1.1.1
  have tVol : flipTwoThree.fam0 Fm StandardLattice.VolTie := ⟨0, fun x _ hx i =>
    volTie_of_realTied _ (built_val _ _ _ _ _ _ _ _ (t x hx i).1).2.2.2.2.2.2.1.some⟩
  exact StandardLattice.HarishChandraReduction.tuSize_min Fm hle
    (family_property_mono tVol fun D hT => GenusMassVolumes.volume_eq_mass_rank_two D (StandardLattice.volumeMass_of_unfolding D (hU D hT)) (GenusMassVolumes.volume_mass_of_genus_rank D 2 hT (hG D)))
    (Formalism.MainNotions.GappedMultiplicityBounds.explicit_bound_family Fm)
end GlobalTheory.Fc
