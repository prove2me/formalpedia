-- Prove2me | solution 1 for LateralTheory.EWeil.LerayCut.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:39:55.11986+00:00
-- url     : https://prove2.me/submissions/74bc23a0-5c70-46a1-9028-ffab799ebc20

import Definitions.hex_4a.hex_78.Def_Development_EtaleCohomology_WeilConjectures_ArtinCut
import Definitions.hex_05.hex_b1.Def_Development_EtaleCohomology_WeilConjectures_LerayCut
import Theorems.hex_4f.hex_7b.Thm_LateralTheory_EWeil_LerayCut_enat_lt_add_of_sub_lt
import Theorems.hex_a0.hex_28.Thm_LateralTheory_EWeil_LerayCut_enat_lt_add_of_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory.E.t_E3Cut (Et IE SHExists IEComp pC)
open LateralTheory.EWeil.ArtinCut
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.LerayCut
universe u v w
namespace LateralTheory.EWeil.LerayCut
theorem _root_.solution (hH : Hyper.{2, 1, 1}) (hZ : ZeroSheaf) (hP : Push) : LateralTheory.EWeil.ArtinCut.Leray := by
  intro base q _ A B β hq δ d hsm hst n hn i
  obtain ⟨K, hacy, htor, hstalk, hiso⟩ := hP base q β hq i
  have hn0 : (0 : ℤ) ≤ n := by omega
  obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
  have hdN : d < N := by omega
  obtain ⟨e⟩ := hiso N
  have key : Subsingleton ((gamCx (unitSh A) K).homology N) := by
    refine hH (Sm A) (unitSh A) K d (fun s k hk => hacy s k hk) ?_ N hdN
    intro j m hjm
    by_cases hm : m ≤ d
    · refine hsm (K.homology m) (htor m) (d - m) ?_ j (by omega)
      intro p hp
      exact hstalk p m (fun S D f u v hf hpo => hst p S D f u v hf hpo m (enat_lt_add_of_sub_lt d m _ hm hp))
    · refine hZ A (K.homology m) (fun p => ?_) j
      exact hstalk p m (fun S D f u v hf hpo => hst p S D f u v hf hpo m (enat_lt_add_of_lt d m _ (by omega)))
  exact e.subsingleton
end LateralTheory.EWeil.LerayCut
