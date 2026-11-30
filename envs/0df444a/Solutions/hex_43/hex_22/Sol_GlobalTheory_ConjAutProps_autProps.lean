-- Prove2me | solution 1 for GlobalTheory.ConjAutProps.autProps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:58:55.9342+00:00
-- url     : https://prove2.me/submissions/55d0fa9f-8390-45fa-a02b-5e10d5442d70

import Mathlib
import Definitions.hex_55.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_SymplecticTensorMeasures
import Definitions.hex_df.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegralTransport
import Definitions.hex_e4.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousConjA
import Theorems.hex_7c.hex_15.Thm_GlobalTheory_ConjAutProps_continuous_aut
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_ConjAutProps_aut_mem_GfC
import Theorems.hex_33.hex_1c.Thm_GlobalTheory_ConjAutProps_aut_mem_GQ
import Theorems.hex_ff.hex_1f.Thm_GlobalTheory_ConjAutProps_inv_aut_aut
import Theorems.hex_4b.hex_b5.Thm_GlobalTheory_ConjAutProps_aut_inv_aut
import Theorems.hex_f2.hex_1f.Thm_GlobalTheory_ConjAutProps_det_aut
import Theorems.hex_d4.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SymplecticTensorMeasures_cA_cA
import Theorems.hex_96.hex_b8.Thm_GlobalTheory_LocWCompare_aut_mem_GinfC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures (cE cE_cE cA_inc cA_cA ConjIsom conj_map_mem_unitaryGroup)
open GlobalTheory.LocWCompare
open scoped TensorProduct
open GlobalTheory GlobalTheory.ConjAutProps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
namespace GlobalTheory.ConjAutProps
theorem _root_.solution : ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures.AutProps D := by
  intro D V s
  refine ⟨isHomeomorph_iff_exists_inverse.2 ⟨continuous_aut s, (invIsom s).aut, inv_aut_aut s, aut_inv_aut s,
    continuous_aut _⟩, fun g => ⟨⟨fun h => ?_, aut_mem_GQ s⟩, ⟨fun h => ?_, aut_mem_GfC s⟩,
    ⟨fun h => ?_, aut_mem_GinfC s⟩, det_aut s g⟩⟩
  · exact inv_aut_aut s g ▸ aut_mem_GQ (invIsom s) h
  · exact inv_aut_aut s g ▸ aut_mem_GfC (invIsom s) h
  · exact inv_aut_aut s g ▸ aut_mem_GinfC (invIsom s) h
end GlobalTheory.ConjAutProps
