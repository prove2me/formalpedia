-- Prove2me | solution 1 for UpperTheory.Host.exists_host_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:01:08.892731+00:00
-- url     : https://prove2.me/submissions/a8999cd1-5d6a-4394-9016-ff1e05494e76

import Mathlib
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_00.hex_6c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHost
import Theorems.hex_0a.hex_5e.Thm_Formalism_FrobeniusOrbits_Final_cmType
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_5c.hex_dd.Thm_Formalism_HC_D7_qs_le
import Theorems.hex_a2.hex_d8.Thm_Formalism_HC_D7_sqq_sq
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ca.hex_66.Thm_Formalism_HC_exists_hostAx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv


section
noncomputable section
namespace UpperTheory.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField
open scoped Pointwise
private theorem oddProd_odd (B : ℕ) : Odd (∏ i ∈ Finset.range B, (2 * i + 1)) := by
  induction B with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ]; exact ih.mul ⟨n, rfl⟩
private theorem exists_d (B N : ℕ) : ∃ d : ℕ, N < d ∧ d.Prime ∧ d % 16 = 7 ∧
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ B → jacobiSym (-(d : ℤ)) p = 1 := by
  set P : ℕ := ∏ i ∈ Finset.range B, (2 * i + 1) with hP
  have hodd : Odd P := oddProd_odd B
  have hP0 : P ≠ 0 := by rintro h; rw [h] at hodd; exact absurd hodd (by decide)
  have hco : IsCoprime (8 * (P : ℤ) - 1) ((16 * P : ℕ) : ℤ) :=
    ⟨-(8 * (P : ℤ) + 1), 4 * P, by push_cast; ring⟩
  obtain ⟨d, hdN, hdp, hd⟩ := Nat.forall_exists_prime_gt_and_zmodEq N (q := 16 * P)
    (a := 8 * (P : ℤ) - 1) (by omega) hco
  obtain ⟨c, hc⟩ := hd.symm.dvd
  push_cast at hc
  obtain ⟨s, hs⟩ := hodd
  refine ⟨d, hdN, hdp, ?_, fun p hp h2 hB => ?_⟩
  · have h1 : (d : ℤ) = 16 * (s + P * c) + 7 := by
      have : (P : ℤ) = 2 * s + 1 := by exact_mod_cast hs
      linear_combination hc + 8 * this
    omega
  · obtain ⟨i, hi⟩ := hp.odd_of_ne_two h2
    have hdv : p ∣ P := by
      rw [hi]; exact Finset.dvd_prod_of_mem _ (Finset.mem_range.2 (by omega))
    obtain ⟨e, he⟩ := hdv
    have he' : (P : ℤ) = p * e := by exact_mod_cast he
    have : (-(d : ℤ)) % p = 1 % p := by
      have h3 : (-(d : ℤ)) = 1 + p * (-(8 * e) - 16 * e * c) := by
        linear_combination (-1 : ℤ) * hc + (-8 - 16 * c) * he'
      rw [h3, Int.add_mul_emod_self_left]
    rw [jacobiSym.mod_left' this, jacobiSym.one_left]
private theorem exists_q (d N : ℕ) (hd : d % 16 = 7) : ∃ q : ℕ, N < q ∧ q.Prime ∧ q % 8 = 3 ∧
    jacobiSym (-(d : ℤ)) q = 1 := by
  obtain ⟨s, hs⟩ : ∃ s : ℕ, d = 16 * s + 7 := ⟨d / 16, by omega⟩
  have hs' : (d : ℤ) = 16 * s + 7 := by exact_mod_cast hs
  have hco : IsCoprime (1 + 6 * (d : ℤ)) ((8 * d : ℕ) : ℤ) := by
    push_cast
    exact IsCoprime.mul_right ⟨3, -(36 * s + 16), by rw [hs']; ring⟩ ⟨1, -6, by ring⟩
  obtain ⟨q, hqN, hqp, hq⟩ := Nat.forall_exists_prime_gt_and_zmodEq N (q := 8 * d)
    (a := 1 + 6 * (d : ℤ)) (by omega) hco
  obtain ⟨c, hc⟩ := hq.symm.dvd
  push_cast at hc
  have h8 : q % 8 = 3 := by
    have h1 : (q : ℤ) = 8 * (12 * s + 5 + d * c) + 3 := by linear_combination hc + 6 * hs'
    omega
  refine ⟨q, hqN, hqp, h8, ?_⟩
  have hq4 : q % 4 = 3 := by omega
  have hd4 : d % 4 = 3 := by omega
  have hqd : jacobiSym (q : ℤ) d = 1 := by
    have : (q : ℤ) % d = 1 % d := by
      have h3 : (q : ℤ) = 1 + d * (6 + 8 * c) := by linear_combination hc
      rw [h3, Int.add_mul_emod_self_left]
    rw [jacobiSym.mod_left' this, jacobiSym.one_left]
  rw [jacobiSym.neg _ (Nat.odd_iff.2 (by omega)), ZMod.χ₄_nat_three_mod_four hq4,
    jacobiSym.quadratic_reciprocity_three_mod_four hd4 hq4, hqd]
  norm_num
end UpperTheory.Host
end
end

set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField
open scoped Pointwise
namespace UpperTheory.Host
theorem _root_.solution (R : Ranks) (hinj : Function.Injective R.h) (ho : R.o ^ 64 ≤ 2 ^ R.e) (he : 2 ≤ R.e)
    (B N : ℕ) (TT : Finset R.A) :
    ∃ H : Host R, H.splitBound = B ∧ N < H.q ∧ N < H.d ∧ H.ccK = ⊤ ∧ H.TT = TT ∧ H.QS = 2 ^ (R.e + 2) := by
  obtain ⟨d, hdN, hdp, hd16, hsp⟩ := exists_d B (N + 4 * R.t * R.r + 3)
  obtain ⟨q, hqN, hqp, hq8, hj⟩ := exists_q d (N + 4 * R.t * R.r + 3) hd16
  have hyp : HostHyp q d := ⟨hqp, hdp, hq8, hd16, hj⟩
  obtain ⟨H, rfl, rfl, hQS, h2G, h15, hMu, hPS, hEx, s, hs, hgs⟩ := Formalism.HC.exists_hostAx R.toFrame hinj he hyp
  have hcm : H.cmType.Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [H.der.cmType.2.1]
    have := R.ord_pos
    omega
  obtain ⟨𝔟, h1, h2, h3⟩ := H.der.principal
  refine ⟨{
    toHostAx := H
    flPS := hPS
    sqq := s
    sqq_sq := hs
    gal_sqq := hgs
    QS_exact := hEx
    QS_le := by rw [hQS]; exact Formalism.HC.D7.qs_le R.toFrame hinj he
    o_pow := ho
    q_ne_three := by omega
    qd_big := ⟨by omega, by omega⟩
    splitBound := B
    split_small := hsp
    small_le := fun l hl h2 hd => by
      rw [hQS] at hd
      exact absurd ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 (hl.dvd_of_dvd_pow hd)) h2
    φ₀ := hcm.some
    φ₀_mem := hcm.some_mem
    𝔟 := 𝔟
    𝔟_spec := ⟨h1, h2⟩
    𝔟_stable := h3
    levelPrimes := {31, 61, 67, 71}
    g := ![67, 71]
    g_prime := by intro i; fin_cases i <;> norm_num
    g_ne := by simp
    g_level := by intro i; fin_cases i <;> simp
    pde := 31
    pde' := 61
    pde_prime := by norm_num
    pde'_prime := by norm_num
    pde_ne := by norm_num
    pde_level := by simp
    pde_mod := by norm_num
    pde_ne_g := by intro i; fin_cases i <;> simp
    ccK := ⊤
    ccK_ne_bot := top_ne_bot
    ccK_primitive := fun m hm => top_not_le_span m hm
    ccK_split := fun P hP hle => absurd (top_le_iff.1 hle) hP.ne_top
    ccK_coprime := fun p _ => by rw [Ideal.absNorm_top]; exact Nat.coprime_one_left p
    ccK_coprimeS := by rw [Ideal.absNorm_top]; exact Nat.coprime_one_left _
    level_coprimeS := fun p hp => by
      rw [hQS]
      apply Nat.Coprime.pow_right
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> norm_num
    TT := TT
    T2 := {0}
    u0 := 0
    Lw := 2
    two_le_Lw := le_refl _
    second_set_range := by
      intro s hs
      simp at hs
      subst hs
      simpa [Formalism.HC.Frame.n0] using addOrderOf_pos R.a0
    second_set_no_relation := by
      intro s₁ h₁ s₂ h₂ _ _ h12
      simp at h₁ h₂
      exact absurd (h₁.trans h₂.symm) h12
    CT2 := 0 }, rfl, ?_, ?_, rfl, rfl, hQS⟩
  · show N < H.q
    omega
  · show N < H.d
    omega
end UpperTheory.Host
