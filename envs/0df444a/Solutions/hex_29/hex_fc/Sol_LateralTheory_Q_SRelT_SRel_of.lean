-- Prove2me | solution 1 for LateralTheory.Q.SRelT.SRel_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:19:03.404122+00:00
-- url     : https://prove2.me/submissions/32f45c09-fbf3-4434-94b3-b68e2bf6ae6c

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_4a.hex_42.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SZcTPf
import Definitions.hex_7e.hex_5f.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SChainPf
import Definitions.hex_35.hex_84.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SRelTPf
import Theorems.hex_6d.hex_3e.Thm_LateralTheory_Q_SRelT_gen_two
import Theorems.hex_f3.hex_35.Thm_LateralTheory_Q_SRelT_rel_bd
import Theorems.hex_14.hex_48.Thm_LateralTheory_Q_SChainPf_SChain_of
import Theorems.hex_a6.hex_b7.Thm_LateralTheory_Q_SZcT_SZc_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.Q LateralTheory.Q.SRelT
open UpperTheory.V.ZK
open CategoryTheory Limits groupHomology
namespace LateralTheory.Q.SRelT
theorem _root_.solution : SRel := by
  intro l ν e hl
  obtain ⟨n, t, h1, h2⟩ := rel_bd (ZMod (l ^ ν)) (Cq (l ^ ν) × Cq (l ^ ν)) (2 * e + 1) (2 * e + 3) l hl.out.two_le
    (gen_two (l ^ ν) (l ^ ν) (e + 1))
    (fun t => cm (ZMod (l ^ ν)) (dt (l ^ ν) t) _ (zc (l ^ ν) e)) (fun t => by
      have h0 : bd _ _ _ (zc (l ^ ν) e) = 0 := LateralTheory.Q.SZcT.SZc_of (l ^ ν) e
      unfold Cyc
      rw [(LateralTheory.Q.SChainPf.SChain_of _).2.1, h0, map_zero])
  refine ⟨fun t => (n t : ZMod (l ^ ν)), t, ?_, h2⟩
  rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
  exact ((Nat.prime_iff_prime_int.1 hl.out).irreducible.coprime_iff_not_dvd.2 h1).pow_left
end LateralTheory.Q.SRelT
