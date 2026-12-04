-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.twoPrimeField_split_of_modEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:43:09.353435+00:00
-- url     : https://prove2.me/submissions/ff2ea5df-64c9-4ce8-bed8-a65d8a883d0e

import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
import Definitions.hex_4a.hex_7e.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldSatisfiesConditions
import Theorems.hex_40.hex_77.Thm_Formalism_MainNotions_Inhab_Base_facts_of_mod
import Theorems.hex_18.hex_c4.Thm_Formalism_FrobeniusOrbits_Final_splitK
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_17.hex_8e.Thm_Formalism_HC_HostRaw_two_dvd_condN
import Theorems.hex_a8.hex_e3.Thm_Formalism_MainNotions_Inhab_cls_split_of
import Theorems.hex_d9.hex_67.Thm_Formalism_MainNotions_Inhab_primesOver_ncard
import Theorems.hex_cc.hex_d9.Thm_P2M_Formalism_BasicNotions_Examples__placesOver_ncard_of_split_521c826d1ac5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField IsDedekindDomain
open scoped Pointwise
private theorem placesOver_ncard_of_mod {R : Ranks} (H : Host R) (p : ℕ) [Fact p.Prime] (hm : p ≡ 1 [MOD H.condN]) :
    (placesOver H.E p).ncard = Module.finrank ℚ H.E := by
  have h1 : 1 < H.condN :=
    lt_of_lt_of_le (by norm_num) (Nat.le_of_dvd (Nat.pos_of_ne_zero H.condN_ne_zero) H.two_dvd_condN)
  have h2 : p % H.condN = 1 % H.condN := hm
  rw [Nat.mod_eq_of_lt h1] at h2
  exact placesOver_ncard_of_split H p h2
variable {R : Ranks} {x eps Cp CT : ℝ} (B : Base R x eps Cp CT)
namespace Base
end Base
section Indep
variable (u0 u0' : R.A) (ex ex' : Finset ℕ)
end Indep
end Formalism.MainNotions.Inhab
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField IsDedekindDomain
open scoped Pointwise
variable {R : Ranks} {x eps Cp CT : ℝ} (B : Base R x eps Cp CT)
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (u0 : R.A) (ex : Finset ℕ) {p : ℕ} (hp : p.Prime)
    (hm : p ≡ 1 [MOD B.condN]) :
    (host2 B u0 ex).cls p = .splitK ∧
      (placesOver (host2 B u0 ex).E p).ncard = Module.finrank ℚ (host2 B u0 ex).E ∧
      (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (host2 B u0 ex).E)).ncard =
        Module.finrank ℚ (host2 B u0 ex).E := by
  obtain ⟨-, h1, -, h2, h3, -, h5⟩ := B.facts_of_mod hp hm
  have : Fact p.Prime := ⟨hp⟩
  have hs := placesOver_ncard_of_mod (host2 B u0 ex) p hm
  exact ⟨cls_split_of (host2 B u0 ex) h1 h2 h3 h5, hs, (primesOver_ncard _ p hp).trans hs⟩
end Formalism.MainNotions.Inhab
