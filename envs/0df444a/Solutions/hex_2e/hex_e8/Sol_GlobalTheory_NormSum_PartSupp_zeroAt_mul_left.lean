-- Prove2me | solution 1 for GlobalTheory.NormSum.PartSupp.zeroAt_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:10:16.418364+00:00
-- url     : https://prove2.me/submissions/b54d734a-451e-4e71-b580-a095683a425d

import Mathlib
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90IntegralIdelesOfMovedPrimes
import Definitions.hex_9e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuppInertUnitaryAdelicPointComponentAtPrimes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.PartSupp
open Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum.VacInt
namespace GlobalTheory.NormSum.PartSupp
theorem _root_.solution (D : Formalism.BasicNotions.D7) {q : ℕ} {e z : AE D} (he : e ∈ OhE D) (hz : ZeroAt D q z) :
    ZeroAt D q (e * z) := by
  intro k
  obtain ⟨m, hm, hc, s, hs, h⟩ := hz k
  exact ⟨m, hm, hc, e * s, mul_mem he hs, by linear_combination e * h⟩
end GlobalTheory.NormSum.PartSupp
