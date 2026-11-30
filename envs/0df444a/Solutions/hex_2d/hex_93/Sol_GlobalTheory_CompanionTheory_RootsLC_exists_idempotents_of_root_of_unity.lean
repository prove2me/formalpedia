-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RootsLC.exists_idempotents_of_root_of_unity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:15:16.368551+00:00
-- url     : https://prove2.me/submissions/78d35985-4692-4166-af2c-c16f370f8210

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_2c.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralLocalizationAwayInRing
import Definitions.hex_ac.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectoidXiNonZeroDivisor
import Definitions.hex_a4.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueIdempotentLiftTiltStatement
import Definitions.hex_9c.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsOfPrimePowerRootOfUnity
import Theorems.hex_0c.hex_56.Thm_GlobalTheory_CompanionTheory_RootsLC_proj_mul_sub
import Theorems.hex_94.hex_2b.Thm_GlobalTheory_CompanionTheory_RootsLC_proj_self
import Theorems.hex_a5.hex_d4.Thm_GlobalTheory_CompanionTheory_RootsLC_proj_orth
import Theorems.hex_48.hex_2b.Thm_GlobalTheory_CompanionTheory_RootsLC_sum_proj
import Theorems.hex_dd.hex_bd.Thm_GlobalTheory_CompanionTheory_RootsLC_sum_zmod_val
import Theorems.hex_b9.hex_b3.Thm_GlobalTheory_CompanionTheory_RootsLC_exists_idem
import Theorems.hex_61.hex_cc.Thm_GlobalTheory_CompanionTheory_RootsLC_sharp_zero
import Theorems.hex_60.hex_f3.Thm_GlobalTheory_CompanionTheory_RootsLC_sharp_sum
import Theorems.hex_31.hex_52.Thm_GlobalTheory_CompanionTheory_UntiltRegular_untilt_regular
import Theorems.hex_f5.hex_0c.Thm_GlobalTheory_T_existsUnique_idempotent_lift_tilt
import Theorems.hex_53.hex_f3.Thm_GroundTheory_PAdicHodge_IsAdicSum_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RootsLC
namespace GlobalTheory.CompanionTheory.RootsLC
theorem _root_.solution {l : ℕ} [Fact l.Prime] (A : PAlg l)
    (hV : R.Val (l : A.U)) (n : ℕ) (ζ : OC l) (hζ : IsPrimitiveRoot ζ (l ^ n)) (z : A.U)
    (hz : z ^ l ^ n = 1) :
    ∃ e : ZMod (l ^ n) → A.A,
      (haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩;
        CompleteOrthogonalIdempotents e) ∧
      ∀ c, A.sharp (e c) * (z - A.oC ζ ^ c.val) = 0 := by
  haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have hl : (l : A.U) ∈ nonZeroDivisors A.U := (GlobalTheory.CompanionTheory.UntiltRegular.untilt_regular A).1
  have hq0 : 0 < l ^ n := Nat.pos_of_ne_zero (NeZero.ne _)
  have hq1 : ζ ^ l ^ n = 1 := hζ.pow_eq_one
  obtain ⟨ω, hω⟩ : ∃ ω : OC l, ζ * ω = 1 := ⟨ζ ^ (l ^ n - 1), by
    rw [← pow_succ', Nat.sub_add_cancel hq0, hq1]⟩
  have hc : ∀ x : A.U, (l : A.U) ^ n * x = 0 → x = 0 :=
    fun x h => mem_nonZeroDivisors_iff_left.1 (pow_mem hl n) x h
  have hcast : ((l ^ n : ℕ) : A.U) = (l : A.U) ^ n := by push_cast; rfl
  set P := proj A.oC ω (l ^ n) z with hP
  have hself : ∀ k, P k * P k = (l : A.U) ^ n * P k := fun k => by
    rw [hP, proj_self A.oC hq1 hω hz k, hcast]
  choose y hy1 hy2 using fun k => exists_idem (l : A.U) hl hV n (P k) (hself k)
  have hyo : ∀ {j k : ℕ}, j < l ^ n → k < l ^ n → j ≠ k → y j * y k = 0 := by
    intro j k hj hk hjk
    apply hc; apply hc
    have := proj_orth A.oC hζ hω hz hj hk hjk
    rw [← hP, ← hy1 j, ← hy1 k] at this
    linear_combination this
  have hys : ∑ k ∈ Finset.range (l ^ n), y k = 1 := by
    have h := sum_proj (z := z) A.oC hζ hq0 hω
    rw [← hP, hcast] at h
    rw [← sub_eq_zero]
    apply hc
    have h' : ∑ k ∈ Finset.range (l ^ n), (l : A.U) ^ n * y k = ∑ k ∈ Finset.range (l ^ n), P k :=
      Finset.sum_congr rfl fun k _ => hy1 k
    rw [mul_sub, Finset.mul_sum, mul_one, h', h, sub_self]
  have hyz : ∀ k, y k * (z - A.oC ζ ^ k) = 0 := by
    intro k
    apply hc
    rw [← mul_assoc, hy1]
    exact proj_mul_sub A.oC hq1 hω hz k
  choose e he using fun k => GlobalTheory.T.existsUnique_idempotent_lift_tilt A (y k) (hy2 k)
  have hzero : ∀ a : A.A, IsIdempotentElem a → A.sharp a = 0 → a = 0 := fun a ha hs =>
    (GlobalTheory.T.existsUnique_idempotent_lift_tilt A 0 (IsIdempotentElem.zero)).unique ⟨ha, hs⟩ ⟨IsIdempotentElem.zero, sharp_zero A⟩
  have hO : OrthogonalIdempotents fun c : ZMod (l ^ n) => e c.val := by
    refine ⟨fun c => (he _).1.1, fun c d hcd => ?_⟩
    refine hzero _ ((he _).1.1.mul (he _).1.1) ?_
    rw [map_mul, (he _).1.2, (he _).1.2]
    exact hyo (ZMod.val_lt c) (ZMod.val_lt d) fun h => hcd (ZMod.val_injective _ h)
  refine ⟨fun c => e c.val, ⟨hO, ?_⟩, fun c => ?_⟩
  · refine (GlobalTheory.T.existsUnique_idempotent_lift_tilt A 1 IsIdempotentElem.one).unique ⟨hO.isIdempotentElem_sum, ?_⟩
      ⟨IsIdempotentElem.one, map_one _⟩
    rw [sharp_sum A hO]
    simp_rw [fun c : ZMod (l ^ n) => (he c.val).1.2]
    rw [sum_zmod_val (l ^ n) y, hys]
  · show A.sharp (e c.val) * _ = 0
    rw [(he _).1.2]
    exact hyz _
end GlobalTheory.CompanionTheory.RootsLC
