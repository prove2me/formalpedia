-- Prove2me | Definitions.hex_2f.hex_ac.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_T
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_T
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T07:46:37.181295+00:00
-- url     : https://prove2.me/theorems/2fac3c92-70ab-45b9-8926-4d148d7a49de
-- title:
--   ENUM library T: the two sides as instances of the generic side, and their glue
-- statement:
--   Supporting library for the enumeration step of Lemma 2.7 (p. 13) of the source, on the logarithmic-cost RAM. Definitions of the left and right half lists, their keys and bucket data as instances of the generic side, and the proofs that the scan counts equal $\mathrm{scanLeft}$ and $\mathrm{scanRight}$, that the collected pairs enumerate the surviving records, and that the output frame reads back as $\mathrm{matchWords}$.
-- source:
--   Subset Sum via Partial Match, proof of Lemma 2.7 (enumeration of the surviving records by meet in the middle, p. 13) and the abort rule of p. 14

import Definitions.hex_8a.hex_ca.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_R
set_option maxHeartbeats 1000000

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

def scntS (N1 N2 tw : ℕ) (Bf Af Bbf : ℕ → ℕ) : ℕ :=
  ∑ k ∈ Finset.range N2, ((blist Bf N1 (Af k)).length + (blist Bf N1 (Bbf k)).length * tw)

def vecsOf (n : ℕ) (E : ℕ → ℕ → ℕ → ℤ) (ps : List (ℕ × ℕ)) : List (Fin n → ℤ) :=
  ps.map fun pr => fun i : Fin n => E pr.1 pr.2 i.val

section LeftSide
variable (n ℓ p q α β : ℕ) (z : Fin n → ℤ)

def lmL : ℕ := (n / 3 + ℓ) / 2
def e2L : ℕ := n / 3 + ℓ - (n / 3 + ℓ) / 2
def X1L (k : ℕ) : ℕ :=
  ((hkey (zf z) 0 0 0 (lmL n ℓ) 0 (k % 2 ^ lmL n ℓ) * (α : ℤ)) % (p : ℤ)).toNat
def X2L (k : ℕ) : ℕ :=
  ((hkey (zf z) 0 0 (lmL n ℓ) (e2L n ℓ) 0 (k % 2 ^ e2L n ℓ) * (α : ℤ) + β) % (p : ℤ)).toNat
def BfL (k : ℕ) : ℕ := X1L n ℓ p α z k / q
def AfL (k : ℕ) : ℕ := (((p / q : ℕ) : ℤ) - (X2L n ℓ p α β z k / q : ℕ)) % ((p / q : ℕ) : ℤ) |>.toNat
def BbfL (k : ℕ) : ℕ :=
  ((((p / q : ℕ) : ℤ) * 2 - 1 - (X2L n ℓ p α β z k / q : ℕ)) % ((p / q : ℕ) : ℤ)).toNat
def twOf (p q : ℕ) : ℕ := if p / q = 1 then 0 else 1
def EL (k1 k2 j : ℕ) : ℤ :=
  hv 0 0 0 (lmL n ℓ) 0 (k1 % 2 ^ lmL n ℓ) j + hv 0 0 (lmL n ℓ) (e2L n ℓ) 0 (k2 % 2 ^ e2L n ℓ) j
def psL : List (ℕ × ℕ) :=
  pairs (2 ^ lmL n ℓ) (2 ^ e2L n ℓ) (BfL n ℓ p q α z) (AfL n ℓ p q α β z) (BbfL n ℓ p q α β z)
    (decide (twOf p q = 1))
    (fun k1 k2 => decide ((X1L n ℓ p α z k1 + X2L n ℓ p α β z k2) % p < q))

end LeftSide

section RightSide
variable (n ℓ w p q α β : ℕ) (τ : ℤ) (z : Fin n → ℤ)

def crR : ℕ := n / 3 + ℓ
def e3R : ℕ := (n - (n / 3 + ℓ)) / 2
def rmR : ℕ := n / 3 + ℓ + (n - (n / 3 + ℓ)) / 2
def e4R : ℕ := n - rmR n ℓ
def tc1R (k : ℕ) : ℕ := (tcodes (n / 6) w).getD (k / 2 ^ e3R n ℓ) 0
def tc2R (k : ℕ) : ℕ := (tcodes (n / 6) w).getD (k / 2 ^ e4R n ℓ) 0
def N1R : ℕ := (tcodes (n / 6) w).length * 2 ^ e3R n ℓ
def N2R : ℕ := (tcodes (n / 6) w).length * 2 ^ e4R n ℓ
def X1R (k : ℕ) : ℕ :=
  ((hkey (zf z) 0 (n / 6) (crR n ℓ) (e3R n ℓ) (tc1R n ℓ w k) (k % 2 ^ e3R n ℓ) * (-(α : ℤ)))
    % (p : ℤ)).toNat
def X2R (k : ℕ) : ℕ :=
  ((hkey (zf z) (n / 6) (n / 6) (rmR n ℓ) (e4R n ℓ) (tc2R n ℓ w k) (k % 2 ^ e4R n ℓ) * (-(α : ℤ))
    + ((α : ℤ) * τ + β)) % (p : ℤ)).toNat
def BfR (k : ℕ) : ℕ := X1R n ℓ w p α z k / q + tnz (n / 6) (tc1R n ℓ w k) * (p / q)
def AfR (k : ℕ) : ℕ :=
  (((w : ℤ) - (tnz (n / 6) (tc2R n ℓ w k) : ℤ) * 1) * ((p / q : ℕ) : ℤ) +
    (((p / q : ℕ) : ℤ) - (X2R n ℓ w p α β τ z k / q : ℕ)) % ((p / q : ℕ) : ℤ)).toNat
def BbfR (k : ℕ) : ℕ :=
  (((w : ℤ) - (tnz (n / 6) (tc2R n ℓ w k) : ℤ) * 1) * ((p / q : ℕ) : ℤ) +
    (((p / q : ℕ) : ℤ) * 2 - 1 - (X2R n ℓ w p α β τ z k / q : ℕ)) % ((p / q : ℕ) : ℤ)).toNat
def ER (k1 k2 j : ℕ) : ℤ :=
  hv 0 (n / 6) (crR n ℓ) (e3R n ℓ) (tc1R n ℓ w k1) (k1 % 2 ^ e3R n ℓ) j +
    hv (n / 6) (n / 6) (rmR n ℓ) (e4R n ℓ) (tc2R n ℓ w k2) (k2 % 2 ^ e4R n ℓ) j
def psR : List (ℕ × ℕ) :=
  pairs (N1R n ℓ w) (N2R n ℓ w) (BfR n ℓ w p q α z) (AfR n ℓ w p q α β τ z)
    (BbfR n ℓ w p q α β τ z) (decide (twOf p q = 1))
    (fun k1 k2 => decide ((X1R n ℓ w p α z k1 + X2R n ℓ w p α β τ z k2) % p < q))

end RightSide

end VM
end SubsetSumPartialMatch.SubsetSum

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

theorem g1_tcodes_zero (w : ℕ) : tcodes 0 w = [0] := by
  unfold tcodes tnz
  simp

theorem g1_getD_zero (i : ℕ) : ([0] : List ℕ).getD i 0 = 0 := by
  rcases i with _ | i <;> simp

theorem g1_hlist_tl0 (n t0 b0 bl w : ℕ) :
    hlist n t0 0 b0 bl w = (List.range (2 ^ bl)).map (fun k => hvec n t0 0 b0 bl 0 (k % 2 ^ bl)) := by
  unfold hlist hlen helem
  rw [g1_tcodes_zero]
  simp only [List.length_singleton, one_mul, g1_getD_zero]

theorem g1_toNat_A (P u : ℕ) (hu : u < P) :
    ((((P : ℕ) : ℤ) - (u : ℕ)) % ((P : ℕ) : ℤ)).toNat = (P - u) % P := by
  have e : ((P : ℤ) - u) = ((P - u : ℕ) : ℤ) := by omega
  rw [e, ← Int.natCast_emod, Int.toNat_natCast]

theorem g1_toNat_B (P u : ℕ) (hu : u < P) :
    ((((P : ℕ) : ℤ) * 2 - 1 - (u : ℕ)) % ((P : ℕ) : ℤ)).toNat = (2 * P - 1 - u) % P := by
  have e : ((P : ℤ) * 2 - 1 - u) = ((2 * P - 1 - u : ℕ) : ℤ) := by omega
  rw [e, ← Int.natCast_emod, Int.toNat_natCast]

theorem g1_toNat_emod (x : ℤ) (p : ℕ) (hp : 0 < p) :
    ((x % (p : ℤ)).toNat : ℤ) = x % (p : ℤ) ∧ (x % (p : ℤ)).toNat < p := by
  have h0 : 0 ≤ x % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
  have h1 : x % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
  refine ⟨Int.toNat_of_nonneg h0, ?_⟩
  omega

theorem g1_list_card (N : ℕ) (g : ℕ → Prop) [DecidablePred g] :
    ((List.range N).filter (fun i => decide (g i))).length = ((Finset.range N).filter g).card := by
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
  congr 1
  ext i
  simp

theorem left_glue_proved (n ℓ p q α β : ℕ) (z : Fin n → ℤ) (hn : 0 < n) (h6 : 6 ∣ n)
    (hℓ : n / 3 + ℓ ≤ n) (hq : 0 < q) (hqp : q ∣ p) (hα : α < p) (hβ : β < p) :
    scntS (2 ^ lmL n ℓ) (2 ^ e2L n ℓ) (twOf p q) (BfL n ℓ p q α z) (AfL n ℓ p q α β z)
        (BbfL n ℓ p q α β z) = scanLeft z ℓ p q α β ∧
      Enumerates (vecsOf n (EL n ℓ) (psL n ℓ p q α β z))
        {a | a ∈ leftList n ℓ ∧ Survives p q α β (leftKey z a)} ∧
      (psL n ℓ p q α β z).length ≤ scanLeft z ℓ p q α β := by
  classical
  have hp : 0 < p := by omega
  have hlm : lmL n ℓ = leftMid n ℓ := rfl
  have he2 : e2L n ℓ = n / 3 + ℓ - leftMid n ℓ := rfl
  have hmid : leftMid n ℓ ≤ n / 3 + ℓ := by unfold leftMid; omega
  set lm := leftMid n ℓ with hlm_def
  set e2 := n / 3 + ℓ - lm with he2_def
  set N1 := 2 ^ lmL n ℓ with hN1
  set N2 := 2 ^ e2L n ℓ with hN2

  let f1 : ℕ → Fin n → ℤ := fun k => hvec n 0 0 0 lm 0 (k % 2 ^ lm)
  let f2 : ℕ → Fin n → ℤ := fun k => hvec n 0 0 lm e2 0 (k % 2 ^ e2)
  have hf1 : ((List.range N1).map f1).Nodup ∧
      ∀ v, v ∈ (List.range N1).map f1 ↔ v ∈ leftHalf1 n ℓ := by
    have h := hlist_enum (good_left1 n ℓ hℓ)
    rw [g1_hlist_tl0, ← leftHalf1_eq] at h
    exact h
  have hf2 : ((List.range N2).map f2).Nodup ∧
      ∀ v, v ∈ (List.range N2).map f2 ↔ v ∈ leftHalf2 n ℓ := by
    have h := hlist_enum (good_left2 n ℓ hℓ)
    rw [g1_hlist_tl0, ← leftHalf2_eq n ℓ hmid] at h
    exact h

  have hk1 : ∀ k, hkey (zf z) 0 0 0 (lmL n ℓ) 0 (k % 2 ^ lmL n ℓ) = dot (f1 k) z := by
    intro k
    show _ = dot (hvec n 0 0 0 lm 0 (k % 2 ^ lm)) z
    rw [dot_hvec 0 0 0 lm 0 _ z (by omega) (by omega) (by omega)]
    rfl
  have hk2 : ∀ k, hkey (zf z) 0 0 (lmL n ℓ) (e2L n ℓ) 0 (k % 2 ^ e2L n ℓ) = dot (f2 k) z := by
    intro k
    show _ = dot (hvec n 0 0 lm e2 0 (k % 2 ^ e2)) z
    rw [dot_hvec 0 0 lm e2 0 _ z (by omega) (by omega) (by omega)]
    rfl
  have hx1 : ∀ k, (X1L n ℓ p α z k : ℤ) = ((α : ℤ) * dot (f1 k) z) % (p : ℤ) ∧
      X1L n ℓ p α z k < p := by
    intro k
    have := g1_toNat_emod (hkey (zf z) 0 0 0 (lmL n ℓ) 0 (k % 2 ^ lmL n ℓ) * (α : ℤ)) p hp
    unfold X1L
    rw [hk1, mul_comm] at this ⊢
    exact this
  have hx2 : ∀ k, (X2L n ℓ p α β z k : ℤ) = ((α : ℤ) * dot (f2 k) z + β) % (p : ℤ) ∧
      X2L n ℓ p α β z k < p := by
    intro k
    have := g1_toNat_emod (hkey (zf z) 0 0 (lmL n ℓ) (e2L n ℓ) 0 (k % 2 ^ e2L n ℓ) * (α : ℤ) + β) p hp
    unfold X2L
    rw [hk2, mul_comm (dot (f2 k) z)] at this ⊢
    exact this

  obtain ⟨P, rfl⟩ := hqp
  have hPq : q * P / q = P := Nat.mul_div_cancel_left _ hq
  have hP : 0 < P := by
    rcases Nat.eq_zero_or_pos P with h | h
    · subst h; simp at hp
    · exact h
  have hu2 : ∀ k, X2L n ℓ (q * P) α β z k / q < P := fun k =>
    Nat.div_lt_of_lt_mul (hx2 k).2
  have hAf : ∀ k, AfL n ℓ (q * P) q α β z k = (P - X2L n ℓ (q * P) α β z k / q) % P := by
    intro k; unfold AfL; rw [hPq]; exact g1_toNat_A P _ (hu2 k)
  have hBbf : ∀ k, BbfL n ℓ (q * P) q α β z k = (2 * P - 1 - X2L n ℓ (q * P) α β z k / q) % P := by
    intro k; unfold BbfL; rw [hPq]; exact g1_toNat_B P _ (hu2 k)
  have htwo : decide (twOf (q * P) q = 1) = decide (2 ≤ q * P / q) := by
    unfold twOf; rw [hPq]
    by_cases h : P = 1
    · simp [h]
    · have : 2 ≤ P := by omega
      simp [h, this]
  have hAB : decide (twOf (q * P) q = 1) = true →
      ∀ k2, AfL n ℓ (q * P) q α β z k2 ≠ BbfL n ℓ (q * P) q α β z k2 := by
    intro h k2
    rw [htwo, hPq] at h
    rw [hAf, hBbf]
    exact buckets_ne P _ (by simpa using h) (hu2 k2)

  have hinB : ∀ k1 k2, inBk (BfL n ℓ (q * P) q α z) (AfL n ℓ (q * P) q α β z)
      (BbfL n ℓ (q * P) q α β z) (decide (twOf (q * P) q = 1)) k1 k2 ↔
      Scanned (q * P) q (((α : ℤ) * dot (f1 k1) z) % ((q * P : ℕ) : ℤ))
        (((α : ℤ) * dot (f2 k2) z + β) % ((q * P : ℕ) : ℤ)) := by
    intro k1 k2
    rw [← (hx1 k1).1, ← (hx2 k2).1,
      ← left_inB_iff (q * P) q _ _ hq (Dvd.intro P rfl) (hx1 k1).2 (hx2 k2).2]
    unfold inBk BfL
    rw [hAf, hBbf, htwo, hPq]

  have hcnt : scntS N1 N2 (twOf (q * P) q) (BfL n ℓ (q * P) q α z) (AfL n ℓ (q * P) q α β z)
      (BbfL n ℓ (q * P) q α β z) = scanCnt N1 N2 (BfL n ℓ (q * P) q α z)
        (AfL n ℓ (q * P) q α β z) (BbfL n ℓ (q * P) q α β z) (decide (twOf (q * P) q = 1)) := by
    unfold scntS scanCnt blist
    refine Finset.sum_congr rfl fun k2 _ => ?_
    rw [g1_list_card, g1_list_card]
    by_cases h : q * P / q = 1
    · have ht : twOf (q * P) q = 0 := by simp [twOf, h]
      simp [ht]
    · have ht : twOf (q * P) q = 1 := by simp [twOf, h]
      simp [ht]
  have hscan : scanCnt N1 N2 (BfL n ℓ (q * P) q α z) (AfL n ℓ (q * P) q α β z)
      (BbfL n ℓ (q * P) q α β z) (decide (twOf (q * P) q = 1)) = scanLeft z ℓ (q * P) q α β := by
    rw [scanCnt_eq _ _ _ _ _ _ hAB]
    unfold scanLeft
    exact card_filter_prod_bij N1 N2 f1 f2 _ _ hf1 hf2 _
      (fun a b => Scanned (q * P) q (((α : ℤ) * dot a z) % ((q * P : ℕ) : ℤ))
        (((α : ℤ) * dot b z + β) % ((q * P : ℕ) : ℤ))) (fun k1 _ k2 _ => hinB k1 k2)
  refine ⟨hcnt.trans hscan, ?_, ?_⟩
  ·
    have hvecs : vecsOf n (EL n ℓ) (psL n ℓ (q * P) q α β z) =
        (psL n ℓ (q * P) q α β z).map fun kk => f1 kk.1 + f2 kk.2 := by
      unfold vecsOf
      refine List.map_congr_left fun kk _ => ?_
      funext i
      rfl
    rw [hvecs]
    unfold psL
    refine enum_pairs N1 N2 _ _ _ _ _ f1 f2 (leftHalf1 n ℓ) (leftHalf2 n ℓ) _
      (fun i : Fin n => i.val < leftMid n ℓ) hAB hf1 hf2
      (fun a ha i hi => supp_of_pi (fun i : Fin n => ¬ (i.val < leftMid n ℓ)) _
        (fun i h => by simp [h]) a ha i hi)
      (fun a ha i hi => supp_of_pi (fun i : Fin n => i.val < leftMid n ℓ) _
        (fun i h => by simp; omega) a ha i hi)
      (fun a1 a2 => Survives (q * P) q α β (leftKey z (a1 + a2))) ?_ ?_ ?_
    · intro v
      simp only [Set.mem_ofPred_eq]
      rw [leftList_split]
      constructor
      · rintro ⟨⟨a1, ha1, a2, ha2, rfl⟩, hs⟩
        exact ⟨a1, ha1, a2, ha2, rfl, hs⟩
      · rintro ⟨a1, ha1, a2, ha2, rfl, hs⟩
        exact ⟨⟨a1, ha1, a2, ha2, rfl⟩, hs⟩
    · intro k1 _ k2 _
      simp only [decide_eq_true_eq]
      unfold Survives leftKey
      rw [dot_add', hash_split, ← (hx1 k1).1, ← (hx2 k2).1]
      constructor
      · intro h
        have h' : ((((X1L n ℓ (q * P) α z k1 + X2L n ℓ (q * P) α β z k2) % (q * P) : ℕ) : ℤ)) < q := by
          exact_mod_cast h
        push_cast at h'
        exact h'
      · intro h
        have h' : ((((X1L n ℓ (q * P) α z k1 + X2L n ℓ (q * P) α β z k2) % (q * P) : ℕ) : ℤ)) < q := by
          push_cast; exact h
        exact_mod_cast h'
    · intro k1 _ k2 _ hQ
      rw [hinB]
      unfold Survives leftKey at hQ
      rw [dot_add', hash_split, ← (hx1 k1).1, ← (hx2 k2).1] at hQ
      have hs : (X1L n ℓ (q * P) α z k1 + X2L n ℓ (q * P) α β z k2) % (q * P) < q := by
        have : ((((X1L n ℓ (q * P) α z k1 + X2L n ℓ (q * P) α β z k2) % (q * P) : ℕ) : ℤ)) < q := by
          push_cast; exact hQ
        exact_mod_cast this
      rw [← (hx1 k1).1, ← (hx2 k2).1, scanned_nat _ _ _ _ hq]
      exact survive_scanned _ _ _ _ hq (Dvd.intro P rfl) (hx1 k1).2 (hx2 k2).2 hs
  ·
    rw [← hscan, scanCnt_eq _ _ _ _ _ _ hAB]
    unfold psL
    rw [← List.toFinset_card_of_nodup (pairs_nodup _ _ _ _ _ _ _ hAB)]
    refine Finset.card_le_card fun x hx => ?_
    obtain ⟨k1, k2⟩ := x
    rw [List.mem_toFinset, mem_pairs] at hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hx.2.1, hx.1⟩, hx.2.2.1⟩

end VM
end SubsetSumPartialMatch.SubsetSum

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

theorem g2_pairs_congr (N1 N2 : ℕ) (B1 bA bB : ℕ → ℕ) (two : Bool) (surv surv' : ℕ → ℕ → Bool)
    (h : ∀ k1 k2, k1 < N1 → k2 < N2 → inBk B1 bA bB two k1 k2 → surv k1 k2 = surv' k1 k2) :
    pairs N1 N2 B1 bA bB two surv = pairs N1 N2 B1 bA bB two surv' := by
  unfold pairs
  refine List.flatMap_congr fun k2 hk2 => ?_
  congr 1
  refine List.filter_congr fun k1 hk1 => ?_
  rw [mem_cand] at hk1
  exact h k1 k2 hk1.1 (List.mem_range.mp hk2) hk1.2

theorem g2_blist_length (Bf : ℕ → ℕ) (k b : ℕ) :
    (blist Bf k b).length = ((Finset.range k).filter fun i => Bf i = b).card := by
  unfold blist
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
  congr 1
  ext i; simp

theorem g2_scntS_eq (N1 N2 : ℕ) (Bf Af Bbf : ℕ → ℕ) (p q : ℕ) :
    scntS N1 N2 (twOf p q) Bf Af Bbf = scanCnt N1 N2 Bf Af Bbf (decide (twOf p q = 1)) := by
  unfold scntS scanCnt
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [g2_blist_length, g2_blist_length]
  unfold twOf
  by_cases h : p / q = 1 <;> simp [h]

theorem g2_tnz_zero (tl : ℕ) : tnz tl 0 = 0 := by
  unfold tnz nzd dig; simp

theorem g2_tnz_getD (tl w m : ℕ) : tnz tl ((tcodes tl w).getD m 0) ≤ w := by
  by_cases h : m < (tcodes tl w).length
  · rw [List.getD_eq_getElem _ _ h]
    exact (mem_tcodes.mp (List.getElem_mem h)).2
  · rw [List.getD_eq_default _ _ (by omega), g2_tnz_zero]; exact Nat.zero_le _

theorem g2_emod_toNat (x : ℤ) (p : ℕ) (hp : 0 < p) :
    (((x % (p : ℤ)).toNat : ℕ) : ℤ) = x % (p : ℤ) ∧ (x % (p : ℤ)).toNat < p := by
  have h0 : 0 ≤ x % (p : ℤ) := Int.emod_nonneg _ (by omega)
  have h1 : x % (p : ℤ) < p := Int.emod_lt_of_pos _ (by omega)
  refine ⟨Int.toNat_of_nonneg h0, ?_⟩
  omega

theorem g2_bucketA (w g2 P u2 : ℕ) (hg : g2 ≤ w) (hu : u2 < P) :
    (((w : ℤ) - (g2 : ℤ) * 1) * (P : ℤ) + ((P : ℤ) - (u2 : ℕ)) % (P : ℤ)).toNat =
      (w - g2) * P + (P - u2) % P := by
  have e : ((w : ℤ) - (g2 : ℤ) * 1) * (P : ℤ) + ((P : ℤ) - (u2 : ℕ)) % (P : ℤ) =
      (((w - g2) * P + (P - u2) % P : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hg, Nat.cast_sub hu.le]; ring
  rw [e, Int.toNat_natCast]

theorem g2_bucketB (w g2 P u2 : ℕ) (hg : g2 ≤ w) (hu : u2 < P) :
    (((w : ℤ) - (g2 : ℤ) * 1) * (P : ℤ) + ((P : ℤ) * 2 - 1 - (u2 : ℕ)) % (P : ℤ)).toNat =
      (w - g2) * P + (2 * P - 1 - u2) % P := by
  have e : ((w : ℤ) - (g2 : ℤ) * 1) * (P : ℤ) + ((P : ℤ) * 2 - 1 - (u2 : ℕ)) % (P : ℤ) =
      (((w - g2) * P + (2 * P - 1 - u2) % P : ℕ) : ℤ) := by
    have h1 : 1 + u2 ≤ 2 * P := by omega
    have : ((2 * P - 1 - u2 : ℕ) : ℤ) = (P : ℤ) * 2 - 1 - (u2 : ℤ) := by
      rw [Nat.sub_sub, Nat.cast_sub h1]; push_cast; ring
    push_cast [Nat.cast_sub hg]
    rw [this]; ring
  rw [e, Int.toNat_natCast]

theorem g2_two (p q : ℕ) (hP : 1 ≤ p / q) : decide (twOf p q = 1) = decide (2 ≤ p / q) := by
  unfold twOf
  split_ifs with h <;> simp <;> omega

section G2main
variable (n ℓ w p q α β : ℕ) (τ : ℤ) (z : Fin n → ℤ)

def g2f1 (k : ℕ) : Fin n → ℤ := helem n 0 (n / 6) (crR n ℓ) (e3R n ℓ) w k

def g2f2 (k : ℕ) : Fin n → ℤ := helem n (n / 6) (n / 6) (rmR n ℓ) (e4R n ℓ) w k

theorem g2_tnz1 (h6 : 6 ∣ n) (k : ℕ) :
    tnz (n / 6) (tc1R n ℓ w k) = prefixNnz (g2f1 n ℓ w k) := by
  unfold g2f1 helem
  rw [prefixNnz_hvec n 0 (n / 6) (crR n ℓ) (e3R n ℓ) _ _ (by omega) (by unfold crR; omega)]
  rfl

theorem g2_tnz2 (h6 : 6 ∣ n) (k : ℕ) :
    tnz (n / 6) (tc2R n ℓ w k) = prefixNnz (g2f2 n ℓ w k) := by
  unfold g2f2 helem
  rw [prefixNnz_hvec n (n / 6) (n / 6) (rmR n ℓ) (e4R n ℓ) _ _ (by omega) (by unfold rmR; omega)]
  rfl

theorem g2_x1 (hℓ : n / 3 + ℓ ≤ n) (hp : 0 < p) (k : ℕ) :
    ((X1R n ℓ w p α z k : ℕ) : ℤ) = (-((α : ℤ) * dot (g2f1 n ℓ w k) z)) % (p : ℤ) := by
  unfold X1R
  rw [(g2_emod_toNat _ p hp).1]
  unfold g2f1 helem
  rw [dot_hvec _ _ _ _ _ _ z (by unfold crR; omega) (by omega) (by unfold crR e3R; omega)]
  unfold hkey tc1R
  congr 1; ring

theorem g2_x2 (hℓ : n / 3 + ℓ ≤ n) (h6 : 6 ∣ n) (hp : 0 < p) (k : ℕ) :
    ((X2R n ℓ w p α β τ z k : ℕ) : ℤ) =
      ((α : ℤ) * (τ - dot (g2f2 n ℓ w k) z) + β) % (p : ℤ) := by
  unfold X2R
  rw [(g2_emod_toNat _ p hp).1]
  unfold g2f2 helem
  rw [dot_hvec _ _ _ _ _ _ z (by unfold rmR; omega) (by omega) (by unfold e4R rmR; omega)]
  unfold hkey tc2R
  congr 1; ring

theorem g2_x1_lt (hp : 0 < p) (k : ℕ) : X1R n ℓ w p α z k < p := by
  unfold X1R; exact (g2_emod_toNat _ p hp).2

theorem g2_x2_lt (hp : 0 < p) (k : ℕ) : X2R n ℓ w p α β τ z k < p := by
  unfold X2R; exact (g2_emod_toNat _ p hp).2

theorem g2_Bf (k : ℕ) :
    BfR n ℓ w p q α z k = tnz (n / 6) (tc1R n ℓ w k) * (p / q) + X1R n ℓ w p α z k / q := by
  unfold BfR; ring

theorem g2_Af (hq : 0 < q) (hqp : q ∣ p) (hp : 0 < p) (k : ℕ) :
    AfR n ℓ w p q α β τ z k = (w - tnz (n / 6) (tc2R n ℓ w k)) * (p / q) +
      (p / q - X2R n ℓ w p α β τ z k / q) % (p / q) := by
  unfold AfR
  exact g2_bucketA w _ (p / q) _ (by unfold tc2R; exact g2_tnz_getD _ _ _)
    (Nat.div_lt_div_of_lt_of_dvd hqp (g2_x2_lt n ℓ w p α β τ z hp k))

theorem g2_Bbf (hq : 0 < q) (hqp : q ∣ p) (hp : 0 < p) (k : ℕ) :
    BbfR n ℓ w p q α β τ z k = (w - tnz (n / 6) (tc2R n ℓ w k)) * (p / q) +
      (2 * (p / q) - 1 - X2R n ℓ w p α β τ z k / q) % (p / q) := by
  unfold BbfR
  exact g2_bucketB w _ (p / q) _ (by unfold tc2R; exact g2_tnz_getD _ _ _)
    (Nat.div_lt_div_of_lt_of_dvd hqp (g2_x2_lt n ℓ w p α β τ z hp k))

theorem g2_inB (hq : 0 < q) (hqp : q ∣ p) (hp : 0 < p) (k1 k2 : ℕ) :
    inBk (BfR n ℓ w p q α z) (AfR n ℓ w p q α β τ z) (BbfR n ℓ w p q α β τ z)
        (decide (twOf p q = 1)) k1 k2 ↔
      tnz (n / 6) (tc1R n ℓ w k1) + tnz (n / 6) (tc2R n ℓ w k2) = w ∧
        Scanned p q (X1R n ℓ w p α z k1 : ℤ) (X2R n ℓ w p α β τ z k2 : ℤ) := by
  have hP1 : 1 ≤ p / q := Nat.div_pos (Nat.le_of_dvd hp hqp) hq
  have hx1 := g2_x1_lt n ℓ w p α z hp k1
  have hx2 := g2_x2_lt n ℓ w p α β τ z hp k2
  unfold inBk
  rw [g2_Bf, g2_Af n ℓ w p q α β τ z hq hqp hp, g2_Bbf n ℓ w p q α β τ z hq hqp hp, g2_two p q hP1,
    right_inB_iff (p / q) _ _ w _ _ (Nat.div_lt_div_of_lt_of_dvd hqp hx1)
      (Nat.div_lt_div_of_lt_of_dvd hqp hx2) (by unfold tc2R; exact g2_tnz_getD _ _ _),
    left_inB_iff p q _ _ hq hqp hx1 hx2]

theorem g2_hAB (hq : 0 < q) (hqp : q ∣ p) (hp : 0 < p) :
    decide (twOf p q = 1) = true → ∀ k2, AfR n ℓ w p q α β τ z k2 ≠ BbfR n ℓ w p q α β τ z k2 := by
  have hP1 : 1 ≤ p / q := Nat.div_pos (Nat.le_of_dvd hp hqp) hq
  intro h k2 he
  rw [g2_two p q hP1, decide_eq_true_iff] at h
  rw [g2_Af n ℓ w p q α β τ z hq hqp hp, g2_Bbf n ℓ w p q α β τ z hq hqp hp] at he
  exact buckets_ne (p / q) _ h (Nat.div_lt_div_of_lt_of_dvd hqp (g2_x2_lt n ℓ w p α β τ z hp k2))
    (by omega)

theorem g2_hf1 (hℓ : n / 3 + ℓ ≤ n) :
    ((List.range (N1R n ℓ w)).map (g2f1 n ℓ w)).Nodup ∧
      ∀ v, v ∈ (List.range (N1R n ℓ w)).map (g2f1 n ℓ w) ↔ v ∈ rightHalf1 n ℓ w := by
  have he3 : rightMid n ℓ - (n / 3 + ℓ) = e3R n ℓ := by unfold rightMid e3R; omega
  have h1 := hlist_enum (good_right1 n ℓ w hℓ)
  have h2 := rightHalf1_eq n ℓ w (by unfold rightMid; omega)
  rw [he3] at h1 h2
  rw [h2]
  exact h1

theorem g2_hf2 (hℓ : n / 3 + ℓ ≤ n) (h6 : 6 ∣ n) :
    ((List.range (N2R n ℓ w)).map (g2f2 n ℓ w)).Nodup ∧
      ∀ v, v ∈ (List.range (N2R n ℓ w)).map (g2f2 n ℓ w) ↔ v ∈ rightHalf2 n ℓ w := by
  have h36 : n / 3 - n / 6 = n / 6 := by omega
  have h1 := hlist_enum (good_right2 n ℓ w hℓ)
  have h2 := rightHalf2_eq n ℓ w (by unfold rightMid; omega)
  rw [h36] at h1 h2
  rw [h2]
  exact h1

end G2main

theorem g2_zero_mem2 (n ℓ w : ℕ) : (0 : Fin n → ℤ) ∈ rightHalf2 n ℓ w := by
  unfold rightHalf2
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun i => ?_, ?_⟩
  · split_ifs <;> simp
  · unfold prefixNnz; simp

theorem g2_zero_mem1 (n ℓ w : ℕ) : (0 : Fin n → ℤ) ∈ rightHalf1 n ℓ w := by
  unfold rightHalf1
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun i => ?_, ?_⟩
  · split_ifs <;> simp
  · unfold prefixNnz; simp

theorem g2_surv (n ℓ w p α β : ℕ) (τ : ℤ) (z : Fin n → ℤ) (q : ℕ) (hℓ : n / 3 + ℓ ≤ n)
    (h6 : 6 ∣ n) (hp : 0 < p) (k1 k2 : ℕ) :
    ((X1R n ℓ w p α z k1 + X2R n ℓ w p α β τ z k2) % p < q) ↔
      Survives p q α β (rightKey z τ (g2f1 n ℓ w k1 + g2f2 n ℓ w k2)) := by
  have key : (((X1R n ℓ w p α z k1 + X2R n ℓ w p α β τ z k2) % p : ℕ) : ℤ) =
      ((α : ℤ) * rightKey z τ (g2f1 n ℓ w k1 + g2f2 n ℓ w k2) + β) % (p : ℤ) := by
    push_cast
    rw [g2_x1 n ℓ w p α z hℓ hp, g2_x2 n ℓ w p α β τ z hℓ h6 hp, rightKey, dot_add',
      show -((α : ℤ) * dot (g2f1 n ℓ w k1) z) = (α : ℤ) * (-dot (g2f1 n ℓ w k1) z) by ring,
      ← hash_split]
    congr 1; ring
  unfold Survives
  rw [← key]
  exact_mod_cast Iff.rfl

open Classical in
theorem g2_count (n ℓ w p q α β : ℕ) (τ : ℤ) (z : Fin n → ℤ) (h6 : 6 ∣ n)
    (hℓ : n / 3 + ℓ ≤ n) (hq : 0 < q) (hqp : q ∣ p) (hp : 0 < p) :
    ((Finset.range (N1R n ℓ w) ×ˢ Finset.range (N2R n ℓ w)).filter fun pr =>
        inBk (BfR n ℓ w p q α z) (AfR n ℓ w p q α β τ z) (BbfR n ℓ w p q α β τ z)
          (decide (twOf p q = 1)) pr.1 pr.2).card = scanRight z τ ℓ w p q α β := by
  rw [card_filter_prod_bij (N1R n ℓ w) (N2R n ℓ w) (g2f1 n ℓ w) (g2f2 n ℓ w)
    (rightHalf1 n ℓ w) (rightHalf2 n ℓ w) (g2_hf1 n ℓ w hℓ) (g2_hf2 n ℓ w hℓ h6) _
    (fun b1 b2 => prefixNnz b1 + prefixNnz b2 = w ∧
      Scanned p q ((-((α : ℤ) * dot b1 z)) % (p : ℤ)) (((α : ℤ) * (τ - dot b2 z) + β) % (p : ℤ)))]
  · unfold scanRight
    convert rfl
  · intro k1 _ k2 _
    rw [g2_inB n ℓ w p q α β τ z hq hqp hp, g2_tnz1 n ℓ w h6, g2_tnz2 n ℓ w h6,
      g2_x1 n ℓ w p α z hℓ hp, g2_x2 n ℓ w p α β τ z hℓ h6 hp]

theorem right_glue_G2 (n ℓ w p q α β : ℕ) (τ : ℤ) (z : Fin n → ℤ) (hn : 0 < n) (h6 : 6 ∣ n)
    (hℓ : n / 3 + ℓ ≤ n) (hw : w ≤ n / 6) (hq : 0 < q) (hqp : q ∣ p) (hα : α < p) (hβ : β < p) :
    scntS (N1R n ℓ w) (N2R n ℓ w) (twOf p q) (BfR n ℓ w p q α z) (AfR n ℓ w p q α β τ z)
        (BbfR n ℓ w p q α β τ z) = scanRight z τ ℓ w p q α β ∧
      Enumerates (vecsOf n (ER n ℓ w) (psR n ℓ w p q α β τ z))
        {b | b ∈ rightList n ℓ w ∧ Survives p q α β (rightKey z τ b)} ∧
      (psR n ℓ w p q α β τ z).length ≤ scanRight z τ ℓ w p q α β := by
  classical
  have hp : 0 < p := by omega
  have hAB := g2_hAB n ℓ w p q α β τ z hq hqp hp
  have hcount := g2_count n ℓ w p q α β τ z h6 hℓ hq hqp hp
  refine ⟨?_, ?_, ?_⟩
  · rw [g2_scntS_eq, scanCnt_eq _ _ _ _ _ _ hAB]
    exact hcount
  ·
    have hv : vecsOf n (ER n ℓ w) (psR n ℓ w p q α β τ z) =
        (psR n ℓ w p q α β τ z).map fun kk => g2f1 n ℓ w kk.1 + g2f2 n ℓ w kk.2 := by
      unfold vecsOf
      refine List.map_congr_left fun kk _ => ?_
      funext i
      rfl
    let Q : (Fin n → ℤ) → (Fin n → ℤ) → Prop := fun b1 b2 =>
      prefixNnz b1 + prefixNnz b2 = w ∧ Survives p q α β (rightKey z τ (b1 + b2))
    have hps : psR n ℓ w p q α β τ z = pairs (N1R n ℓ w) (N2R n ℓ w) (BfR n ℓ w p q α z)
        (AfR n ℓ w p q α β τ z) (BbfR n ℓ w p q α β τ z) (decide (twOf p q = 1))
        (fun k1 k2 => decide (Q (g2f1 n ℓ w k1) (g2f2 n ℓ w k2))) := by
      unfold psR
      refine g2_pairs_congr _ _ _ _ _ _ _ _ fun k1 k2 _ _ hin => ?_
      rw [g2_inB n ℓ w p q α β τ z hq hqp hp] at hin
      have hw' := hin.1
      rw [g2_tnz1 n ℓ w h6, g2_tnz2 n ℓ w h6] at hw'
      have := g2_surv n ℓ w p α β τ z q hℓ h6 hp k1 k2
      simp only [Q, hw', true_and]
      exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact this)
    rw [hv, hps]
    have hdisj := fun (a : Fin n → ℤ) (ha : a ∈ rightHalf1 n ℓ w) =>
      (rightHalf_disj n ℓ w a 0 ha (g2_zero_mem2 n ℓ w)).1
    have hdisj2 := fun (a : Fin n → ℤ) (ha : a ∈ rightHalf2 n ℓ w) =>
      (rightHalf_disj n ℓ w 0 a (g2_zero_mem1 n ℓ w) ha).2
    refine enum_pairs (N1R n ℓ w) (N2R n ℓ w) (BfR n ℓ w p q α z) (AfR n ℓ w p q α β τ z)
      (BbfR n ℓ w p q α β τ z) (decide (twOf p q = 1))
      (fun k1 k2 => decide (Q (g2f1 n ℓ w k1) (g2f2 n ℓ w k2)))
      (g2f1 n ℓ w) (g2f2 n ℓ w) (rightHalf1 n ℓ w) (rightHalf2 n ℓ w)
      {b | b ∈ rightList n ℓ w ∧ Survives p q α β (rightKey z τ b)}
      (fun i : Fin n => i.val < n / 6 ∨ (n / 3 + ℓ ≤ i.val ∧ i.val < rightMid n ℓ))
      hAB (g2_hf1 n ℓ w hℓ) (g2_hf2 n ℓ w hℓ h6) hdisj hdisj2 Q ?_ ?_ ?_
    · intro v
      simp only [Set.mem_ofPred_eq, Q]
      rw [rightList_split]
      constructor
      · rintro ⟨⟨b1, hb1, b2, hb2, rfl, hw2⟩, hs⟩
        exact ⟨b1, hb1, b2, hb2, rfl, hw2, hs⟩
      · rintro ⟨b1, hb1, b2, hb2, rfl, hw2, hs⟩
        exact ⟨⟨b1, hb1, b2, hb2, rfl, hw2⟩, hs⟩
    · intro k1 _ k2 _
      simp
    · intro k1 _ k2 _ hQ
      rw [g2_inB n ℓ w p q α β τ z hq hqp hp, g2_tnz1 n ℓ w h6, g2_tnz2 n ℓ w h6]
      refine ⟨hQ.1, ?_⟩
      have hs := (g2_surv n ℓ w p α β τ z q hℓ h6 hp k1 k2).mpr hQ.2
      rw [scanned_nat _ _ _ _ hq]
      exact survive_scanned p q _ _ hq hqp (g2_x1_lt n ℓ w p α z hp k1)
        (g2_x2_lt n ℓ w p α β τ z hp k2) hs
  · rw [← hcount]
    have hnd : (psR n ℓ w p q α β τ z).Nodup := by
      unfold psR; exact pairs_nodup _ _ _ _ _ _ _ hAB
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_le_card fun pr hpr => ?_
    rw [List.mem_toFinset] at hpr
    obtain ⟨k1, k2⟩ := pr
    unfold psR at hpr
    rw [mem_pairs] at hpr
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hpr.2.1, hpr.1⟩, hpr.2.2.1⟩

end VM
end SubsetSumPartialMatch.SubsetSum

namespace SubsetSumPartialMatch.SubsetSum
namespace VM
namespace G3

theorem flat_length (n : ℕ) (E : ℕ → ℕ → ℕ → ℤ) (ps : List (ℕ × ℕ)) :
    ((vecsOf n E ps).flatMap fun a => List.ofFn a).length = ps.length * n := by
  induction ps with
  | nil => simp [vecsOf]
  | cons a ps ih =>
    simp only [vecsOf, List.map_cons, List.flatMap_cons, List.length_append, List.length_ofFn,
      List.length_cons] at ih ⊢
    rw [ih]; ring

theorem recF_cons (n : ℕ) (hn : 0 < n) (E : ℕ → ℕ → ℕ → ℤ) (a : ℕ × ℕ) (ps : List (ℕ × ℕ))
    (i : ℕ) : recF n E (a :: ps) i = if i < n then E a.1 a.2 i else recF n E ps (i - n) := by
  unfold recF
  by_cases h : i < n
  · have : i / n = 0 := Nat.div_eq_of_lt h
    simp [this, Nat.mod_eq_of_lt h, h]
  · have hq : i / n = (i - n) / n + 1 := by
      rw [← Nat.sub_add_cancel (not_lt.mp h)]
      rw [Nat.add_div_right _ hn, Nat.add_sub_cancel]
    have hr : i % n = (i - n) % n := by
      rw [← Nat.sub_add_cancel (not_lt.mp h), Nat.add_mod_right, Nat.add_sub_cancel]
    rw [hq, hr]; simp [h]

theorem flat_get (n : ℕ) (hn : 0 < n) (E : ℕ → ℕ → ℕ → ℤ) (ps : List (ℕ × ℕ)) (i : ℕ)
    (hi : i < ((vecsOf n E ps).flatMap fun a => List.ofFn a).length) :
    ((vecsOf n E ps).flatMap fun a => List.ofFn a)[i] = recF n E ps i := by
  induction ps generalizing i with
  | nil => simp [vecsOf] at hi
  | cons a ps ih =>
    simp only [vecsOf, List.map_cons, List.flatMap_cons] at hi ⊢
    rw [recF_cons n hn]
    by_cases h : i < n
    · rw [List.getElem_append_left (by simpa using h)]
      simp [h]
    · rw [List.getElem_append_right (by simpa using h)]
      simp only [List.length_ofFn, h, if_false]
      exact ih (i - n) _

end G3

theorem G3.out_words (n : ℕ) (z : Fin n → ℤ) (τ : ℤ) (w ℓ : ℕ) (EA EB : ℕ → ℕ → ℕ → ℤ)
    (psA psB : List (ℕ × ℕ)) (F : ℕ → ℤ) (hn : 0 < n)
    (h1 : F 1 = n) (h2 : F 2 = τ) (hz : ∀ j (hj : j < n), F (3 + j) = z ⟨j, hj⟩)
    (hw : F (n + 3) = w) (hl : F (n + 4) = ℓ) (hA : F (n + 5) = psA.length)
    (hB : F (n + 6) = psB.length)
    (hRA : ∀ i < psA.length * n, F (n + 7 + i) = recF n EA psA i)
    (hRB : ∀ i < psB.length * n, F (n + 7 + psA.length * n + i) = recF n EB psB i) :
    (List.range (n + 6 + (psA.length + psB.length) * n)).map (fun i => F (i + 1)) =
      matchWords z τ w ℓ (vecsOf n EA psA) (vecsOf n EB psB) := by
  have hLA := G3.flat_length n EA psA
  have hLB := G3.flat_length n EB psB
  have hVA : (vecsOf n EA psA).length = psA.length := by simp [vecsOf]
  have hVB : (vecsOf n EB psB).length = psB.length := by simp [vecsOf]
  apply List.ext_getElem
  · simp [matchWords, instanceWords, recordWords, hLA, hLB]; ring
  intro i h₁ h₂
  simp only [List.getElem_map, List.getElem_range]
  simp only [matchWords, instanceWords, recordWords, hVA, hVB, List.cons_append,
    List.append_assoc, List.nil_append]
  rcases i with _ | _ | j
  · simpa using h1
  · simpa using h2
  simp only [List.getElem_cons_succ]
  by_cases hj : j < n
  · rw [List.getElem_append_left (by simpa using hj)]
    simp only [List.getElem_ofFn]
    rw [← hz j hj]; congr 1; omega
  rw [List.getElem_append_right (by simpa using hj)]
  simp only [List.length_ofFn]
  obtain ⟨k, rfl⟩ : ∃ k, j = n + k := ⟨j - n, by omega⟩
  have hk : n + k - n = k := by omega
  simp only [hk]
  rcases k with _ | _ | _ | _ | m
  · simpa [show n + 0 + 1 + 1 + 1 = n + 3 by omega] using hw
  · simpa [show n + (0 + 1) + 1 + 1 + 1 = n + 4 by omega] using hl
  · simpa [show n + (0 + 1 + 1) + 1 + 1 + 1 = n + 5 by omega] using hA
  · simpa [show n + (0 + 1 + 1 + 1) + 1 + 1 + 1 = n + 6 by omega] using hB
  simp only [List.getElem_cons_succ]
  have hlen : m < psA.length * n + psB.length * n := by
    simp only [List.length_map, List.length_range] at h₁
    nlinarith
  by_cases hm : m < psA.length * n
  · rw [List.getElem_append_left (by rw [hLA]; exact hm), G3.flat_get n hn]
    rw [← hRA m hm]; congr 1; omega
  · rw [List.getElem_append_right (by rw [hLA]; omega), G3.flat_get n hn]
    simp only [hLA]
    have := hRB (m - psA.length * n) (by omega)
    rw [← this]; congr 1; omega

end VM
end SubsetSumPartialMatch.SubsetSum


