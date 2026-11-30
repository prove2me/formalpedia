-- Prove2me | solution 1 for P2M_UpperTheory_V_abelian__addVal_coeff_lam_05ac2342975c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:03:32.325143+00:00
-- url     : https://prove2.me/submissions/e42a86ad-bd3f-46b8-a850-7fc918cd3e26

import Mathlib
import Definitions.hex_3f.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_IsCharOneOfSubsingleton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries IsLocalRing
open UpperTheory UpperTheory.V UpperTheory.V.abelian₂
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace UpperTheory.V.abelian₂
theorem _root_.solution (f : O⟦X⟧) : IsDiscreteValuationRing.addVal O (coeff (lam f) f) = mu f := by
  have hne : {n | IsDiscreteValuationRing.addVal O (coeff n f) = mu f}.Nonempty := by
    obtain ⟨n, hn⟩ := csInf_mem (Set.range_nonempty fun n => IsDiscreteValuationRing.addVal O (coeff n f))
    exact ⟨n, hn⟩
  exact Nat.sInf_mem hne
end UpperTheory.V.abelian₂
