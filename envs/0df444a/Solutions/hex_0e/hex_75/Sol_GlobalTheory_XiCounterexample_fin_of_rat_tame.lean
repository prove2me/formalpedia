-- Prove2me | solution 1 for GlobalTheory.XiCounterexample.fin_of_rat_tame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:49:31.178986+00:00
-- url     : https://prove2.me/submissions/e6c647b9-c44f-47cd-aa9e-60537976d146

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_4b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PowClassNumberIntegral
import Definitions.hex_dc.hex_ce.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsXiOKEvenRamified
import Theorems.hex_9d.hex_87.Thm_GlobalTheory_XiCounterexample_conj_conj
import Theorems.hex_e7.hex_29.Thm_GlobalTheory_XiCounterexample_mem_congOne
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_ff.hex_bb.Thm_GlobalTheory_NormOneChar_exists_exponent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.XiCounterexample
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Theta GlobalTheory.FinalJoin
open GlobalTheory.NormOneChar
open scoped TensorProduct
namespace GlobalTheory.XiCounterexample
theorem _root_.solution (D : D7) (N : ℕ) (hN : 0 < N) (xi : (AfE D)ˣ →* ℂˣ)
    (h1 : ∀ (x : (AfE D)ˣ) (a : D.host.E), (x : AfE D) = 1 ⊗ₜ a → NormOne x → xi x = 1)
    (h2 : ∀ x, NormOne x → CongOne N x → xi x = 1) : ∃ m : ℕ, 0 < m ∧ ∀ x, NormOne x → xi x ^ m = 1 := by
  obtain ⟨m, hm, hexp⟩ := exists_exponent (GlobalTheory.Member.cF D) (conj_conj D) N hN
  refine ⟨m, hm, fun x hn => ?_⟩
  rw [← map_pow]
  obtain ⟨r, ⟨⟨a, ha⟩, hr⟩, k, hk, e⟩ := Subgroup.mem_sup.1 (hexp x hn)
  rw [← e, map_mul, h1 r a ha hr, h2 k ((mem_congOne D _ _).1 hk).2 ((mem_congOne D _ _).1 hk).1, mul_one]
end GlobalTheory.XiCounterexample
