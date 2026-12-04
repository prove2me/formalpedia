-- Prove2me | solution 1 for GlobalTheory.colRoots_mem_of_mem_divs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:31:38.396842+00:00
-- url     : https://prove2.me/submissions/51cd4cda-29d6-461a-bb83-7b61aacd7daa

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_d7.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsPrimitiveRootOfAddCharNeOne
import Definitions.hex_fb.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsPrimitiveRootOfInjectiveCharacter
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ColRootsExistsPrimitiveRoots

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Col NumberField IsDedekindDomain
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {A : Type} [CommRing A] [IsDedekindDomain A] {a : A}
    {P : HeightOneSpectrum A} (h : P ∈ divs a) : a ∈ P.asIdeal := by
  unfold divs at h
  split_ifs at h with hfin
  · exact (Set.Finite.mem_toFinset hfin).mp h
  · exact absurd h (Finset.notMem_empty P)
end GlobalTheory
