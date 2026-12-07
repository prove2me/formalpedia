-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTPer.LogConv.near_iter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:58:49.834332+00:00
-- url     : https://prove2.me/submissions/2a089ec6-b654-4690-a48b-46b99f93c99e

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_2d.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateScaledIterateTends
import Theorems.hex_f5.hex_5d.Thm_GlobalTheory_CompanionTheory_LTPer_LogConv_near_mul
import Theorems.hex_68.hex_c4.Thm_GlobalTheory_CompanionTheory_LTPer_LogConv_near_of_mem
import Theorems.hex_b5.hex_5e.Thm_GlobalTheory_CompanionTheory_LTPer_LogConv_near_Qpow
import Theorems.hex_6f.hex_aa.Thm_GlobalTheory_CompanionTheory_LTPer_LogConv_iter_congr
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_e4.hex_18.Thm_GroundTheory_PAdicHodge_IsAdicSum_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.LogConv
variable {B : Type} [CommRing B] {S : Subring B} {ϖ : B} {J : Ideal B}
variable {F : ℕ → Ideal B}
namespace GlobalTheory.CompanionTheory.LTPer.LogConv
theorem _root_.solution (E : PerEnv S F ϖ) {q : ℕ} (hq : 2 ≤ q) {Q : B} (hQ : Q ∈ S) {M : ℕ}
    (h : Near S ϖ (F 1) 1 (Q ^ M)) (k : ℕ) : Near S ϖ (F k) 1 (ltIter ϖ q (M * k) Q) := by
  have hL : M * k ≤ q ^ (M * k) := (Nat.lt_pow_self hq).le
  obtain ⟨s, hs, hy⟩ := iter_congr E.mem hQ q (M * k)
  have e : Q ^ (q ^ (M * k)) = Q ^ (M * k) * Q ^ (q ^ (M * k) - M * k) := by
    rw [← pow_add, Nat.add_sub_cancel' hL]
  have h1 : Near S ϖ (F k) 1 (Q ^ (q ^ (M * k))) := by
    rw [e]
    exact near_mul (near_Qpow E hQ h k) (near_of_mem (S.pow_mem hQ _))
  obtain ⟨s1, hs1, h1'⟩ := h1
  refine ⟨s1 + s, S.add_mem hs1 hs, ?_⟩
  convert h1' using 1
  linear_combination hy
end GlobalTheory.CompanionTheory.LTPer.LogConv
