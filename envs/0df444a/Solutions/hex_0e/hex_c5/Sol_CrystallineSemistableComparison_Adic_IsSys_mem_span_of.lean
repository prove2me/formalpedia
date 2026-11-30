-- Prove2me | solution 1 for CrystallineSemistableComparison.Adic.IsSys.mem_span_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:40:03.458038+00:00
-- url     : https://prove2.me/submissions/08380c61-698f-4a58-b036-4ab5341c5323

import Mathlib
import Definitions.hex_24.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowNsmulEqZero
import Theorems.hex_4f.hex_10.Thm_CrystallineSemistableComparison_Adic_konig
import Theorems.hex_6c.hex_8a.Thm_CrystallineSemistableComparison_Adic_IsSys_pow_nsmul_eq_zero
import Theorems.hex_0c.hex_4e.Thm_CrystallineSemistableComparison_Adic_IsSys_nsmul_mod
import Theorems.hex_92.hex_41.Thm_CrystallineSemistableComparison_Adic_IsSys_compat
import Theorems.hex_66.hex_ac.Thm_CrystallineSemistableComparison_Adic_IsSys_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory
open CrystallineSemistableComparison CrystallineSemistableComparison.Adic
variable {l : ℕ} [Fact l.Prime] {A : ℕ → Type*} [∀ k, AddCommGroup (A k)] [∀ k, Module ℤ_[l] (A k)]
  {ρ : ∀ m n : ℕ, A m →+ A n} {S : Submodule ℤ_[l] (∀ k, A k)}
open CrystallineSemistableComparison.Adic.IsSys
variable (hA : IsSys l A ρ) (hS : ∀ x, x ∈ S ↔ ∀ k, ρ (k + 1) k (x (k + 1)) = x k)
include hA hS
namespace CrystallineSemistableComparison.Adic.IsSys
theorem _root_.solution {I : Type*} [Fintype I] (g : I → ∀ k, A k) (hg : ∀ i, g i ∈ S)
    (h1 : ∀ x ∈ S, ∃ n ∈ Submodule.span ℤ_[l] (Set.range g), x 1 = n 1) {x : ∀ k, A k} (hx : x ∈ S) :
    x ∈ Submodule.span ℤ_[l] (Set.range g) := by
  set N := Submodule.span ℤ_[l] (Set.range g) with hN
  have hNS : N ≤ S := Submodule.span_le.2 (Set.range_subset_iff.2 hg)
  have step : ∀ x ∈ S, ∃ n ∈ N, ∃ y ∈ S, x = n + (l : ℤ_[l]) • y := by
    intro x hx
    obtain ⟨n, hn, hn1⟩ := h1 x hx
    obtain ⟨y, hy, hxy⟩ := hA.ker hS (S.sub_mem hx (hNS hn)) 1 (by rw [Pi.sub_apply, hn1, sub_self])
    refine ⟨n, hn, y, hy, ?_⟩
    rw [pow_one] at hxy
    rw [← hxy]
    abel
  have iter : ∀ m, ∀ x ∈ S, ∃ n ∈ N, ∃ y ∈ S, x = n + ((l : ℤ_[l]) ^ m) • y := by
    intro m
    induction m with
    | zero => exact fun x hx => ⟨0, N.zero_mem, x, hx, by simp⟩
    | succ m ih =>
      intro x hx
      obtain ⟨n, hn, y, hy, rfl⟩ := ih x hx
      obtain ⟨n', hn', y', hy', rfl⟩ := step y hy
      refine ⟨n + ((l : ℤ_[l]) ^ m) • n', N.add_mem hn (N.smul_mem _ hn'), y', hy', ?_⟩
      rw [smul_add, smul_smul, ← pow_succ, add_assoc]
  have : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  obtain ⟨c, hc, hc'⟩ := konig (B := fun m => I → ZMod (l ^ m))
    (fun m n c i => ((c i).val : ZMod (l ^ n)))
    (fun m c => funext fun i => ZMod.natCast_zmod_val _)
    (fun m n p c hpn hnm => funext fun i => by
      rw [ZMod.val_natCast]
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod_of_dvd _ (pow_dvd_pow l hpn)))
    (fun m c => ∑ i, (c i).val • g i m = x m)
    (fun m n c hnm hc => by
      rw [← hA.compat hS hx hnm, ← hc, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_nsmul, hA.compat hS (hg i) hnm, ZMod.val_natCast, ← hA.nsmul_mod])
    (fun m => by
      obtain ⟨n, hn, y, hy, hxy⟩ := iter m x hx
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[l]).1 hn
      refine ⟨fun i => PadicInt.toZModPow m (a i), ?_⟩
      rw [hxy, Pi.add_apply, Pi.smul_apply, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hA.pow_nsmul_eq_zero, add_zero,
        ← ha, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, hA.smul])
  have hdiv : ∀ i m, (l : ℤ) ^ m ∣ ((c (m + 1) i).val : ℤ) - ((c m i).val : ℤ) := by
    intro i m
    have e := congrFun (hc' (m + 1) m (Nat.le_succ m)) i
    have e2 : (c m i).val = (c (m + 1) i).val % l ^ m := by rw [← e, ZMod.val_natCast]
    have h := Nat.mod_add_div (c (m + 1) i).val (l ^ m)
    refine ⟨((c (m + 1) i).val / l ^ m : ℕ), ?_⟩
    rw [e2]
    have h' := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast at h' ⊢
    linarith
  let a : I → ℤ_[l] := fun i =>
    PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun m => ((c m i).val : ℤ)) l (hdiv i))
  have ha : ∀ i m, PadicInt.toZModPow m (a i) = c m i := by
    intro i m
    rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact hdiv i
  refine (Submodule.mem_span_range_iff_exists_fun ℤ_[l]).2 ⟨a, funext fun m => ?_⟩
  rw [Finset.sum_apply, ← hc m]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, hA.smul, ha]
end CrystallineSemistableComparison.Adic.IsSys
