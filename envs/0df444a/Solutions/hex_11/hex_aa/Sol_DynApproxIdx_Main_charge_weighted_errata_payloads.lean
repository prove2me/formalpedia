-- Prove2me | solution 1 for DynApproxIdx.Main.charge_weighted_errata_payloads
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:38:33.968422+00:00
-- url     : https://prove2.me/submissions/aa665ffe-e4cf-4801-b527-ecb1b4b1fc51

import Definitions.hex_7a.hex_0d.Def_DynApproxIdx_Main_ErrataRankCharge
import Theorems.hex_43.hex_2f.Thm_DynApproxIdx_Main_weighted_errata_payload_sizes
open DynApproxIdx.Main ErrataBuckets ErrataRankTrace BatchedErrata StaticCatalogs WeightedPayloadTrace GroupRouting WeightedGroups ErrataRankCharge

private theorem reserve_mono (F : ℕ → ℕ) : Monotone (reserve F) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (by simp)

private theorem descending (F : ℕ → ℕ) (R t : ℕ) (ht : t ≤ R+1) :
    (∑ i ∈ Finset.range t, F (R-i)) + reserve F (R+1-t) = reserve F (R+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ,←ih (by omega)]
    have he : R+1-t=(R-t)+1 := by omega
    rw [he]
    simp [reserve,Finset.sum_range_succ] <;> omega

private theorem credit (n i W : ℕ) (h : n*2^i≤W) (n0 : 0<n) :
    rank n + i ≤ rank W := by
  apply Nat.le_log_of_pow_le (by decide : 1<2)
  rw [pow_add]
  exact (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 n0.ne')).trans h

private theorem correction (n i W : ℕ) (h : n*2^i≤W) : rank (3*n) ≤ rank W-i+2 := by
  by_cases z : n=0
  · simp [z,rank]
  have sg := credit n i W h (by omega)
  have hc : rank (3*n) ≤ rank n+2 := by
    calc
      rank (3*n) ≤ rank ((n*2)*2) := Nat.log_mono_right (by omega)
      _ = _ := by simp [rank,Nat.log_mul_base (by decide : 1<2),z]
  omega

private theorem sum_cap {α : Type} (ls : List α) (f : α → ℕ) (m : ℕ)
    (h : ∀ a∈ls,f a ≤ m) : (ls.map f).sum ≤ ls.length*m := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    omega

private theorem enumerate {α : Type} (ls : List α) (f : α → ℕ) :
    (ls.map f).sum = ∑ i : Fin ls.length, f ls[i] := by
  rw [←List.ofFn_getElem_eq_map ls f,List.sum_ofFn]
  rfl

theorem solution (xs : List Entry) (tag : Entry → ℕ) (q D : ℕ) (F : ℕ → ℕ) (mon : Monotone F)
    (child : D=0 ∨ ∃ a∈(splitAt (bins tag xs) q).equal.toList, D≤(contentsOf (bins tag xs) a.1).length) :
    let bs := bins tag xs
    let h := splitAt bs q
    let costs := (payloads bs h.lower ++ payloads bs h.upper).map (charge F)
    let G := fun j => F (j+2)
    costs.sum + 2*reserve G (rank D) ≤ 2*reserve G (rank xs.length+1) := by
  let bs := bins tag xs
  let pk := packets bs q
  let R := rank xs.length
  let G := fun j => F (j+2)
  obtain ⟨perm,sz,weights,mid,depth⟩ := weighted_errata_payload_sizes xs tag q
  have lengthBound : pk.length ≤ R+1 := by
    by_cases z : xs=[]
    · subst xs; simp [pk,bs,packets,hierarchy,bins,gather,ErrataBuckets.weights,mass,build,WeightedGroups.split,emitted]
    · have h := Nat.le_log_of_pow_le (by decide : 1<2) (depth z)
      change pk.length-1 ≤ R at h
      omega
  have childRank : rank D ≤ R+1-pk.length := by
    rcases child with z|⟨a,ha,ha'⟩
    · simp [z,rank]
    by_cases z : D=0
    · simp [z,rank]
    have Dpos : 0<D := by omega
    have hh := credit D (pk.length-1) xs.length ((Nat.mul_le_mul_right _ ha').trans (mid a ha)) Dpos
    change rank D+(pk.length-1)≤R at hh
    omega
  have columns (i : Fin pk.length) : ((pk[i].map (charge F)).sum) ≤ 2*G (R-i) := by
    obtain ⟨len,sz⟩ := weights i i.isLt
    apply (sum_cap _ _ _ (fun db hb => mon (correction _ _ _ (sz db hb)))).trans
    exact Nat.mul_le_mul_right _ len
  have total : ((pk.flatten.map (charge F)).sum) ≤ 2*(∑ i ∈ Finset.range pk.length, G (R-i)) := by
    rw [List.map_flatten,List.sum_flatten,List.map_map]
    rw [enumerate,←Fin.sum_univ_eq_sum_range,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => columns i)
  have eq := (perm.map (charge F)).sum_eq
  change _ + 2*reserve G (rank D) ≤ 2*reserve G (R+1)
  rw [←eq]
  change (pk.flatten.map (charge F)).sum + 2*reserve G (rank D) ≤ _
  have tail := reserve_mono G childRank
  have same := descending G R pk.length lengthBound
  omega
