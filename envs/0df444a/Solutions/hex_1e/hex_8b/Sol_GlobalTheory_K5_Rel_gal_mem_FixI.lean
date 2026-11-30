-- Prove2me | solution 1 for GlobalTheory.K5.Rel.gal_mem_FixI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:17:39.095234+00:00
-- url     : https://prove2.me/submissions/2ac2a07f-85ef-44ee-9e4f-ffaaa77c7d25

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_f9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceTower
import Definitions.hex_f7.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteGaloisApproximation
import Definitions.hex_0b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAutAll
import Theorems.hex_b7.hex_52.Thm_GlobalTheory_K5_Rel_conj_mem_Hinf
import Theorems.hex_86.hex_cf.Thm_GlobalTheory_KumDlog_int_gal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.Rel
open GlobalTheory.K5 GlobalTheory.KumDlog
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.K5.Rel
theorem _root_.solution (T : Tower p Ω) (g : Gal p Ω) {x : Ω} (hx : x ∈ FixI (Hinf T)) :
    g x ∈ FixI (Hinf T) := by
  refine ⟨int_gal g hx.1, fun t ht => ?_⟩
  have := hx.2 _ (conj_mem_Hinf T g ht)
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply] at this
  conv_rhs => rw [← this]
  exact (g.apply_symm_apply _).symm
end GlobalTheory.K5.Rel
