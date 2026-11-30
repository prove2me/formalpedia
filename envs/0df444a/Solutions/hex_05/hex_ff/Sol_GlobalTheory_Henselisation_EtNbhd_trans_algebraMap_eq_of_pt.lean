-- Prove2me | solution 1 for GlobalTheory.Henselisation.EtNbhd.trans_algebraMap_eq_of_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:48:57.105511+00:00
-- url     : https://prove2.me/submissions/a69768cf-369d-46c8-998b-acd06a74a64c

import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_ab.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveResidueCompEtaleHenselian
import Definitions.hex_dc.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointedEtaleNbhdTransitionMapDirectedSystem
import Theorems.hex_7b.hex_12.Thm_GlobalTheory_Henselisation_EtNbhd_algebraMap_comp_eq_of_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Henselisation
open GlobalTheory GlobalTheory.Henselisation GlobalTheory.Henselisation.EtNbhd
variable {R : Type} [CommRing R] [IsLocalRing R]
namespace GlobalTheory.Henselisation.EtNbhd
theorem _root_.solution {i j : EtNbhd R} (h : i ≤ j) (φ : i.A →ₐ[R] j.A)
    (hφ : j.pt.comp φ = i.pt) (a : i.A) :
    trans h (algebraMap i.A i.B a) = algebraMap j.A j.B (φ a) := by
  unfold trans
  rw [Localization.localRingHom_to_map]
  exact algebraMap_comp_eq_of_pt _ _ h.choose_spec hφ a
end GlobalTheory.Henselisation.EtNbhd
