-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_evS_esZ_ne_427e4833f6b3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:03:09.060519+00:00
-- url     : https://prove2.me/submissions/4fc2a0b8-e794-42ae-9e73-745d9dd7058a

import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeE
import Definitions.hex_0d.hex_3c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeC
import Definitions.hex_d6.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeF
import Theorems.hex_88.hex_b9.Thm_P2M_Formalism_BasicNotions_Examples__NZ_evS_zero_1e060cc4a4ba
import Theorems.hex_d6.hex_0a.Thm_P2M_Formalism_BasicNotions_Examples__NZ_evS_sub_9a3f55d4d054
import Theorems.hex_a6.hex_97.Thm_P2M_Formalism_BasicNotions_Examples__NZ_evS_one_8cef7cfb33bc
import Theorems.hex_46.hex_b8.Thm_P2M_Formalism_BasicNotions_Examples__NZ_evS_eT_ne_2dfcaa0d9d00

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open MonoidAlgebra
attribute [local instance] Classical.propDecidable
variable (K : Type) [Field K] (Γ : Type) {Λ : Type} [Group Γ] [Finite Γ] (fA fB : Λ)
variable {K Γ fA fB} [CharZero K] (hAB : fA ≠ fB)
include hAB
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (ψ : Γ →* K) (g : Γ) (hg : ψ g ≠ 1) (f : Λ) :
    evS ψ (esZ K Γ fA fB f) = if f = fA then 1 else 0 := by
  unfold esZ
  by_cases h1 : f = fA
  · rw [if_pos h1, if_pos h1, evS_sub, evS_one, evS_eT_ne ψ g hg, map_one, sub_zero]
  · rw [if_neg h1, if_neg h1]
    split_ifs
    · exact evS_eT_ne ψ g hg
    · exact evS_zero _
end Formalism.BasicNotions.Examples₂.NZ
