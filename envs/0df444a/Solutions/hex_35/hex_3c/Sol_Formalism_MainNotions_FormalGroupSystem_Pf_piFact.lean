-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.piFact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:59:21.112339+00:00
-- url     : https://prove2.me/submissions/0418923c-2d42-474e-bc93-9b70869bfa1a

import Definitions.hex_a8.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_InClassOfExp
import Definitions.hex_35.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NatCastInvMemRp
import Theorems.hex_25.hex_d5.Thm_P2M_Formalism_MainNotions_FormalGroupSystem_Pf_pK__ne_2745f6eea045
import Theorems.hex_82.hex_7b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vp_mem_Rp
import Theorems.hex_24.hex_5a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_natCast_inv_mem_Rp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
section Pi
variable (p : ℕ) [hp : Fact p.Prime] (K' : Type) [Field K'] [Algebra (K0 p) K']
private lemma exists_not_dvd_eq_pow_padicValNat_mul (n : ℕ) (hn : n ≠ 0) : ∃ m, ¬ p ∣ m ∧ n = p ^ padicValNat p n * m := by
  obtain ⟨m, hm⟩ := (pow_padicValNat_dvd : p ^ padicValNat p n ∣ n)
  refine ⟨m, fun ⟨c, hc⟩ => pow_succ_padicValNat_not_dvd (p := p) hn ⟨c, ?_⟩, hm⟩
  conv_lhs => rw [hm]
  rw [hc]
  ring
end Pi
end Formalism.MainNotions.FormalGroupSystem.Pf
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable (p : ℕ) [hp : Fact p.Prime] (K' : Type) [Field K'] [Algebra (K0 p) K']
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (vp : K') (hvp : vp ^ (p ^ 2 - 1) = (p : K')) (k : ℕ) :
    (vp ^ (p + 1)) ^ k * ((k.factorial : K'))⁻¹ ∈ Rp p K' vp := by
  have hle : (p - 1) * padicValNat p k.factorial ≤ k := by
    rw [sub_one_mul_padicValNat_factorial]
    exact Nat.sub_le _ _
  obtain ⟨m, hmp, hm⟩ := exists_not_dvd_eq_pow_padicValNat_mul p k.factorial (Nat.factorial_ne_zero k)
  generalize padicValNat p k.factorial = v at hle hm
  obtain ⟨r, hr⟩ : ∃ r, k = (p - 1) * v + r := ⟨k - (p - 1) * v, by omega⟩
  have hp0 : ((p : K')) ≠ 0 := pK'_ne p K'
  have e : p ^ 2 - 1 = (p + 1) * (p - 1) := by
    have h1 := hp.out.one_le
    have h2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.out.pos
    zify [h1, h2]
    ring
  have hpow : (vp ^ (p + 1)) ^ ((p - 1) * v + r) = (p : K') ^ v * vp ^ ((p + 1) * r) := by
    rw [← pow_mul, mul_add, pow_add, ← mul_assoc, ← e, pow_mul vp (p ^ 2 - 1) v, hvp]
  rw [hm, Nat.cast_mul, Nat.cast_pow, hr, hpow, mul_inv, mul_comm ((p : K') ^ v), mul_assoc,
    ← mul_assoc ((p : K') ^ v), mul_inv_cancel₀ (pow_ne_zero _ hp0), one_mul]
  exact Subring.mul_mem _ (Subring.pow_mem _ (vp_mem_Rp p K' vp) _) (natCast_inv_mem_Rp p K' vp m hmp)
end Formalism.MainNotions.FormalGroupSystem.Pf
