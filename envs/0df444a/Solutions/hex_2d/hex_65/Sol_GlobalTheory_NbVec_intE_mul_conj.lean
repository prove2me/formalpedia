-- Prove2me | solution 1 for GlobalTheory.NbVec.intE_mul_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:21:36.386983+00:00
-- url     : https://prove2.me/submissions/de6fbc1e-f2e5-4012-a32d-7725d262bfc5

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceOneIntegerConjDiffPrimeTo
import Definitions.hex_1e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTransvectionVectorsNeighbour
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_08.hex_38.Thm_GlobalTheory_InertSign_conj_conj
import Theorems.hex_26.hex_3f.Thm_GlobalTheory_InertSign_sgO_coe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
open GlobalTheory GlobalTheory.NbVec
namespace GlobalTheory.NbVec
theorem _root_.solution {D : D7} {P : Ideal (𝓞 D.host.E)} (hσ : ∀ a ∈ P, sgO D a ∈ P) {θ : D.host.E}
    (h : ∀ p ∈ P, IntE D ((p : D.host.E) * θ)) : ∀ p ∈ P, IntE D ((p : D.host.E) * D.host.conj θ) := by
  intro p hp
  have := (h _ (hσ p hp)).conj
  rwa [map_mul, sgO_coe, conj_conj] at this
end GlobalTheory.NbVec
