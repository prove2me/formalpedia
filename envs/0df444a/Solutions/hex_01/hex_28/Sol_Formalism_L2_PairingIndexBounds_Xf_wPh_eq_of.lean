-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.wPh_eq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:53:02.79071+00:00
-- url     : https://prove2.me/submissions/c2a652fd-e8e5-45d2-99e0-ec40fb7c033f

import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity
import Theorems.hex_77.hex_78.Thm_Formalism_L2_PairingIndexBounds_Xf_neg_one_zpow_eq_of_parity
import Theorems.hex_0b.hex_5c.Thm_Formalism_L2_PairingIndexBounds_Xf_even_odd_mul
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.PairingIndexBounds.Xf
theorem _root_.solution (T : Tor D) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {x : VC D N N'} {k : ℕ} {m : ℤ}
    (h : (p : ℝ) ^ k * qH D T x = (m : ℝ)) : wPh D T p x = (-1 : ℂ) ^ m := by
  unfold wPh
  rw [if_neg hp2]
  have hex : ∃ s : ℂ, ∃ (k : ℕ) (m : ℤ), (p : ℝ) ^ k * qH D T x = (m : ℝ) ∧ s = (-1 : ℂ) ^ m :=
    ⟨_, k, m, h, rfl⟩
  obtain ⟨k', m', h', hs⟩ := Classical.epsilon_spec hex
  rw [hs]
  have hodd : Odd (p : ℤ) := by
    rcases hp.eq_two_or_odd' with h2 | ho
    · exact absurd h2 hp2
    · exact_mod_cast ho
  have key : ((p : ℤ) ^ k * m' : ℤ) = (p : ℤ) ^ k' * m := by
    have : ((p : ℝ) ^ k * m' : ℝ) = (p : ℝ) ^ k' * m := by
      rw [← h', ← h]; ring
    exact_mod_cast this
  apply neg_one_zpow_eq_of_parity
  rw [← even_odd_mul (hodd.pow (n := k)), key, even_odd_mul (hodd.pow (n := k'))]
end Formalism.L2.PairingIndexBounds.Xf
