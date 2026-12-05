-- Prove2me | solution 1 for GlobalTheory.T.cuspidal_twist_ramified_char_ne_self
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:26:23.459693+00:00
-- url     : https://prove2.me/submissions/6c85c7f7-935e-4735-a850-3bf662fe7dba

import Mathlib
import Definitions.hex_05.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalTwistRamifiedCharNeSelf
import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_5a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalTwistRamifiedCharNeSelfStatement
import Theorems.hex_d2.hex_da.Thm_GlobalTheory_TwistRamified_twist_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a → ∀ (π : CG E a) (η : HChar E) (v : HeightOneSpectrum (𝓞 E)) (B : Multiset ℂˣ), π.HasSat v B → ¬ η.UnrAt v → π.twist η ≠ π := by
  first | exact @GlobalTheory.TwistRamified.twist_ne | exact GlobalTheory.TwistRamified.twist_ne | (intros; apply GlobalTheory.TwistRamified.twist_ne <;> assumption)
