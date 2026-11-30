-- Prove2me | solution 1 for GlobalTheory.KumDlog.kummer_eq_dlog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:50:44.42581+00:00
-- url     : https://prove2.me/submissions/66a23df2-44eb-4893-b785-f650ec24cc71

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_f5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntPrimeDivRootOfUnitySubOnePowStatement
import Definitions.hex_bf.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlmostGaloisCoordinatesStatement
import Definitions.hex_1b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceTowerAlmostDualBasesAdjoinKummerRootStatement
import Definitions.hex_8c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationModIntegralExtensionPCubeStatement
import Definitions.hex_5e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationModIntegralAlmostDualPSqIsIntStatement
import Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerLevelEmbeddingInjectiveRangeAdjoinRootsStatement
import Definitions.hex_6f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerGaloisFixedEqDivLevelElementsStatement
import Definitions.hex_36.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerLevelAdjoinRootsIntegrallyClosedQuotientStatement
import Definitions.hex_fc.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDlogDerivationsTowerLevelModIntegralStatement
import Definitions.hex_9d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDlogDerivationsGluedTowerLevelsStatement
import Definitions.hex_a5.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KaehlerRelationDerivationModIntegralStatement
import Definitions.hex_80.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerGnExponentsKummerCochainsStatement
import Definitions.hex_77.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCochainEqDlogCombinationFiniteLevel
import Theorems.hex_65.hex_72.Thm_GlobalTheory_KumDlog_emb_mem_Lev
import Theorems.hex_79.hex_c5.Thm_GlobalTheory_KumDlog_core
import Theorems.hex_1a.hex_a5.Thm_GlobalTheory_KumDlog_exists_kum
import Theorems.hex_38.hex_ad.Thm_GlobalTheory_KumDlog_Lev_int
import Theorems.hex_2f.hex_f5.Thm_GlobalTheory_KumDlog_Lev_le_FixI
import Theorems.hex_8c.hex_e8.Thm_GlobalTheory_KumDlog_int_add
import Theorems.hex_27.hex_9a.Thm_GlobalTheory_KumDlog_int_int
import Theorems.hex_9d.hex_d3.Thm_GlobalTheory_KumDlog_int_mul
import Theorems.hex_ec.hex_e3.Thm_GlobalTheory_KumDlog_int_nat
import Theorems.hex_c2.hex_7b.Thm_GlobalTheory_KumDlog_int_pow
import Theorems.hex_4d.hex_ad.Thm_GlobalTheory_KumDlog_mem_Gn
import Theorems.hex_2c.hex_5f.Thm_GlobalTheory_KumDlog_ppow_pos
import Theorems.hex_1a.hex_33.Thm_GlobalTheory_KumDlog_zeta_ne
import Theorems.hex_7c.hex_6e.Thm_GlobalTheory_T_isInt_prime_div_rootOfUnity_sub_one_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
noncomputable section
open GlobalTheory GlobalTheory.KumDlog
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.KumDlog
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ c : ℕ, ∀ (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω →
  ∀ (T : Tower p Ω) (n : ℕ), 1 ≤ n → ∀ ι : On p n →ₐ[O0 p] Ω, IsEmb T n ι →
  ∀ (k : ℤ) (w : (On p n)ˣ) (α β : On p n), IsDlog p n (w : On p n) α β →
  ∀ r : Ω, r ^ (p ^ n) = (T.ζ n - 1) ^ k * ι w →
  ∀ a lz lq : Gal p Ω → ZMod (p ^ n), IsKum T n (Gn T n) r a →
    IsKum T n (Gn T n) (T.ζ (2 * n)) lz → IsKum T n (Gn T n) (T.qq (2 * n)) lq →
    Cob1 n (Gn T n) (fun g => (p : Ω) ^ c * ((a g).val : Ω) - (p : Ω) ^ c * ι α * ((lq g).val : Ω) -
      (p : Ω) ^ c * (ι β + (k : Ω) * T.ζ n / (T.ζ n - 1)) * ((lz g).val : Ω)) := by
  intro p _ hp2
  refine ⟨7, ?_⟩
  intro Ω _ _ hΩ T n hn ι hι k w α β hd r hr a lz lq ha hz hq
  haveI := hΩ.clo
  have hL := emb_mem_Lev hΩ hn hι
  have hI : ∀ x, IsInt p (ι x) := fun x => Lev_int T n _ (hL x)
  have hfix : ∀ g ∈ Gn T n, ∀ x, g (ι x) = ι x := fun g hg x =>
    (Lev_le_FixI T n le_rfl (hL x)).2 g hg
  have hπ : T.ζ n - 1 ≠ 0 := sub_ne_zero.2 ((T.prim n).ne_one
    (Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt))
  have hww : ι w * ι (↑w⁻¹ : On p n) = 1 := by rw [← map_mul]; simp
  have hw0 : ι w ≠ 0 := left_ne_zero_of_mul_eq_one hww
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (T.ζ n - 1) (ppow_pos (p := p) n)
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hπ (by rw [← hs, zero_pow (ppow_pos (p := p) n).ne'])
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow (ppow_pos (p := p) n).ne'] at hr
    exact mul_ne_zero (zpow_ne_zero k hπ) hw0 hr.symm
  have hr' : (r / s ^ k) ^ (p ^ n) = ι w := by
    rw [div_pow, hr, ← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast, hs,
      mul_div_cancel_left₀ _ (zpow_ne_zero k hπ)]
  have hs' : s ^ (p ^ n) = ι (xn p n - 1) := by rw [hs, map_sub, hι.1, map_one]
  have hr0' : r / s ^ k ≠ 0 := div_ne_zero hr0 (zpow_ne_zero k hs0)
  obtain ⟨b, hb⟩ := exists_kum T n hs0 (fun g hg => by rw [hs', hfix g hg])
  obtain ⟨a', ha'⟩ := exists_kum T n hr0' (fun g hg => by rw [hr', hfix g hg])
  obtain ⟨x1, i1, e1⟩ := core hp2 hΩ T n hn ι hι w (w * α) (w * β) (by
    rw [hd, mul_left_comm, mul_left_comm (yn p n), mul_assoc, mul_assoc]) hr' ha' hz hq
  obtain ⟨x2, i2, e2⟩ := core hp2 hΩ T n hn ι hι (xn p n - 1) 0 (xn p n) (by
    simp [mul_comm]) hs' hb hz hq
  have hpπ : IsInt p ((p : Ω) / (T.ζ n - 1)) := by
    simpa using GlobalTheory.T.isInt_prime_div_rootOfUnity_sub_one_pow p Ω T n 1 hn (Nat.totient_pos.2 (ppow_pos n))
  have j1 := int_mul (int_nat (Ω := Ω) (p := p) p) (hI (↑w⁻¹ : On p n))
  have j2 := int_mul (int_int (Ω := Ω) (p := p) k) hpπ
  refine ⟨_, int_add (int_mul j1 i1) (int_mul j2 i2), fun g hg => ?_⟩
  obtain ⟨z1, l1, f1⟩ := e1 g hg
  obtain ⟨z2, l2, f2⟩ := e2 g hg
  have z0 := zeta_ne T n
  have hdvd : ((p ^ n : ℕ) : ℤ) ∣ ((a g).val : ℤ) - (a' g).val - k * (b g).val := by
    rw [← (T.prim n).zpow_eq_one_iff_dvd]
    have h1 := ha' g hg
    rw [map_div₀, map_zpow₀, ha g hg, hb g hg, mul_zpow, mul_div_mul_comm,
      mul_left_inj' hr0'] at h1
    rw [zpow_sub₀ z0, zpow_sub₀ z0, mul_comm k, zpow_mul]
    simp only [zpow_natCast]
    rw [div_right_comm, h1, div_self (pow_ne_zero _ z0)]
  obtain ⟨t, ht⟩ := hdvd
  have ht' : ((a g).val : Ω) - (a' g).val - k * (b g).val = (p : Ω) ^ n * t := by
    have := congrArg (Int.cast : ℤ → Ω) ht
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Int.cast_pow] using this
  refine ⟨_, int_add (int_add (int_mul j1 l1) (int_mul j2 l2))
    (int_mul (int_pow (int_nat p) 7) (int_int t)), ?_⟩
  simp only [map_add, map_sub, map_mul, map_div₀, map_natCast, map_intCast, map_one, map_zero,
    hfix g hg, hι.1, (mem_Gn.1 hg).1] at f1 f2 ⊢
  have hinv : (T.ζ n - 1) * (T.ζ n - 1)⁻¹ = 1 := mul_inv_cancel₀ hπ
  simp only [div_eq_mul_inv]
  generalize (T.ζ n - 1)⁻¹ = V at *
  linear_combination ((p : Ω) * ι (↑w⁻¹ : On p n)) * f1 + ((k : Ω) * (p * V)) * f2 + (p : Ω) ^ 7 * ht' -
    (p : Ω) ^ 7 * (((a' g).val : Ω) - ι α * ((lq g).val : Ω) - ι β * ((lz g).val : Ω)) * hww -
    (p : Ω) ^ 7 * k * ((b g).val : Ω) * hinv
end GlobalTheory.KumDlog
