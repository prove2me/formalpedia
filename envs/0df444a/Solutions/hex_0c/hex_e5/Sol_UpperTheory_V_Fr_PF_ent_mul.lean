-- Prove2me | solution 1 for UpperTheory.V.Fr.PF.ent_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:37:23.967122+00:00
-- url     : https://prove2.me/submissions/490014e1-6a47-48dd-84ca-c230441115be

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_6c.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EntryMod
import Theorems.hex_c7.hex_a9.Thm_UpperTheory_V_Fr_PF_span_mul
import Theorems.hex_80.hex_7a.Thm_UpperTheory_V_Fr_PF_entry_mem
import Theorems.hex_bd.hex_24.Thm_UpperTheory_V_Fr_PF_single_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.Fr UpperTheory.V.Fr.PF
variable {G C K : Type} [Monoid G] [CommRing C] [CommRing K] [Algebra C K] {n : ℕ}
  (r : G →* Matrix (Fin n) (Fin n) K)
variable {r}
namespace UpperTheory.V.Fr.PF
theorem _root_.solution (hE : ∀ i, Matrix.single i i (1 : K) ∈ Submodule.span C (Set.range r)) {i j k : Fin n} {x y : K}
    (hx : x ∈ Submodule.span C (Set.range fun g => r g i j))
    (hy : y ∈ Submodule.span C (Set.range fun g => r g j k)) :
    x * y ∈ Submodule.span C (Set.range fun g => r g i k) := by
  have h := entry_mem r (span_mul r (single_mem hE hx) (single_mem hE hy)) i k
  rwa [Matrix.single_mul_single_same, Matrix.single_apply_same] at h
end UpperTheory.V.Fr.PF
