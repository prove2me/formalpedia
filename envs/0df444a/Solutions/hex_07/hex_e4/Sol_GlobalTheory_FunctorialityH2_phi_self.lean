-- Prove2me | solution 1 for GlobalTheory.FunctorialityH2.phi_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T20:35:30.690672+00:00
-- url     : https://prove2.me/submissions/e5341905-20fe-40b3-8f74-24e64dc62cdb

import Mathlib
import Definitions.hex_09.hex_e1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_FibreDualStable
import Definitions.hex_22.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveOfRetract
import Theorems.hex_cf.hex_1c.Thm_GlobalTheory_FunctorialityH2_map_H2_id
import Theorems.hex_c2.hex_51.Thm_GlobalTheory_FunctorialityH2_phi_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open GlobalTheory GlobalTheory.FunctorialityH2
variable {O : Type} [CommRing O] [TopologicalSpace O] [IsTopologicalRing O]
  {G : Type} [Group G] [TopologicalSpace G] (ε : G →* Oˣ)
variable (z : H2 (twist ε O))
namespace GlobalTheory.FunctorialityH2
theorem _root_.solution (a : O) : phi ε z O a = a • z := by
  rw [phi_apply, map_H2_congr (twist ε O) (twist ε O)
    (show LinearMap.toSpanSingleton O O a = a • LinearMap.id from
      LinearMap.ext fun b => by simp [mul_comm])
    _ _ (continuous_id.const_smul a) (fun g b => by
      show a * ((ε g : O) * b) = (ε g : O) * (a * b); ring),
    map_H2_smul _ _ a _ continuous_id (fun _ _ => rfl), map_H2_id]
  rfl
end GlobalTheory.FunctorialityH2
