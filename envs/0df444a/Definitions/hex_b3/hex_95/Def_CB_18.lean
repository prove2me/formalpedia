-- Prove2me | Definitions.hex_b3.hex_95.Def_CB_18
-- name    : CB_18
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:40:59.482875+00:00
-- url     : https://prove2.me/theorems/b3954c28-ec4f-53df-8204-46ce3ae03a33
-- title:
--   Coordinating Boundaries library, part 18
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.WRAP.Pad` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_14`, `Definitions.Def_CB_17`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Mathlib
import Definitions.hex_69.hex_dc.Def_CB_14
import Definitions.hex_ea.hex_46.Def_CB_17

section
open Classical
namespace CoordBoundaries.Throughput.WrapImpl
open CongruencyTU KColoringFaster.RAM TM2RAM
def rdN : Ex := .rd (.add (.v 17) (.c 1))
def maxBody : St :=
  .seq (.asg 54 (.rd (.add (.v 17) (.add (.mul (.c 3) (.v 51)) (.c 4)))))
    (St.ifLe (.v 53) (.v 54) (.asg 53 (.v 54)))
def vCompSt : Bool → St
  | false => .asg 50 rdN
  | true => .seq (.asg 53 (.c 0)) (.seq (St.forL 51 rdN maxBody) (.asg 50 (.mul rdN (.v 53))))
def powSt (c : ℕ) : St := .seq (.asg 52 (.c 1)) (St.forL 51 (.c (c : ℤ)) (.asg 52 (.mul (.v 52) (.v 50))))
def tailSt (k : ℕ) : St :=
  .seq (.wr (.v 18) (.c (k : ℤ)))
    (.seq (.asg 16 (.add (.add (.v 16) (.c 1)) (.v 52))) (.asg 18 (.add (.v 17) (.v 16))))
def bodySt (mode : Bool) (k c : ℕ) : St := .seq (vCompSt mode) (.seq (powSt c) (tailSt k))
def padSt (mode : Bool) (k c : ℕ) : St := .ite rdN (.c 1) .skip (bodySt mode k c)
theorem pow_mul_128 (a b : ℕ) (hb : 7 ≤ b) : 2 ^ a * 128 ≤ 2 ^ (a + b) := by
  rw [pow_add]
  have : (128 : ℕ) ≤ 2 ^ b := le_trans (by norm_num : (128 : ℕ) ≤ 2 ^ 7) (Nat.pow_le_pow_right (by norm_num) hb)
  exact Nat.mul_le_mul_left _ this
theorem getD_pad (x : List ℤ) (z : ℤ) (P j : ℕ) :
    (x ++ [z] ++ List.replicate P 0).getD j 0 =
      if j < x.length then x.getD j 0 else if j = x.length then z else 0 := by
  rw [List.append_assoc]
  split_ifs with h1 h2
  · rw [List.getD_append _ _ _ _ h1]
  · subst h2; rw [List.getD_append_right _ _ _ _ le_rfl]; simp
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    rcases Nat.exists_eq_add_of_lt (show x.length < j by omega) with ⟨t, rfl⟩
    rw [show x.length + t + 1 - x.length = t + 1 by omega]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp only [List.length_singleton, Nat.add_sub_cancel, List.getElem?_replicate]
    split <;> rfl
def vCost : Bool → ℕ → ℕ
  | false, _ => (vCompSt false).cost
  | true, n => (1 + 1) + (forCost n rdN.size maxBody.cost + ((Ex.mul rdN (.v 53)).size + 1))
def powCost (c : ℕ) : ℕ := (1 + 1) + forCost c (Ex.c (c : ℤ)).size ((Ex.mul (.v 52) (.v 50)).size + 1)
def padCostBig (mode : Bool) (c k n : ℕ) : ℕ :=
  rdN.size + (Ex.c 1).size + (0 + (vCost mode n + (powCost c + (tailSt k).cost)) + 2)
def padCostSmall : ℕ := rdN.size + (Ex.c 1).size + (0 + 0 + 2)
theorem padCostBig_le (mode : Bool) (c k n : ℕ) : padCostBig mode c k n ≤ 1000 * (n + c + 1) := by
  cases mode <;>
  simp only [padCostBig, vCost, powCost, forCost, St.cost, Ex.size, rdN, maxBody, St.ifLe, tailSt,
    vCompSt] <;> nlinarith
theorem padCostSmall_eq : padCostSmall = 7 := by
  simp [padCostSmall, rdN, Ex.size]
theorem preE_upd {x : List ℤ} {inB : ℕ} {σ : ℕ → ℤ} (h : PreE x inB σ) (i : ℕ) (hi : 19 ≤ i)
    (hi2 : i < inB) (z : ℤ) : PreE x inB (Function.update σ i z) := by
  obtain ⟨h16, h17, h18, hin, hz⟩ := h
  refine ⟨?_, ?_, ?_, fun j hj => ?_, fun a ha => ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h16
  · rw [Function.update_of_ne (by omega)]; exact h17
  · rw [Function.update_of_ne (by omega)]; exact h18
  · rw [Function.update_of_ne (by omega)]; exact hin j hj
  · rw [Function.update_of_ne (by omega)]; exact hz a ha
section
variable (I : Instance)
def W0 (k c : ℕ) : ℕ := (2 * c + 4) * (bitSize (enc I) + 1) + Nat.size k + 16
theorem entry_lt (z : ℤ) (hz : z ∈ enc I) : z.natAbs < 2 ^ bitSize (enc I) :=
  lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num)
    (size_le_bitSize_of_mem _ z hz))
theorem n_lt : I.n < 2 ^ bitSize (enc I) := by
  have := entry_lt I _ (n_mem_enc I); simpa using this
theorem d_lt (j : Fin I.n) : I.d j < 2 ^ bitSize (enc I) := by
  have := entry_lt I _ (d_mem_enc I j); simpa using this
theorem T_lt : I.T < 2 ^ bitSize (enc I) := by
  rcases Nat.eq_zero_or_pos I.n with h | h
  · have : I.T = 0 := by
      unfold Instance.T
      apply le_antisymm _ (Nat.zero_le _)
      apply Finset.sup_le; intro j _; exact absurd j.2 (by omega)
    rw [this]; exact Nat.one_le_two_pow
  · obtain ⟨j, hj⟩ := T_eq_d I h; rw [hj]; exact d_lt I j
theorem len_lt : (enc I).length < 2 ^ bitSize (enc I) :=
  lt_of_le_of_lt (length_le_bitSize _) Nat.lt_two_pow_self
theorem vOf_lt (mode : Bool) : Wrap.vOf mode I < 2 ^ (2 * bitSize (enc I)) := by
  have h1 := n_lt I
  have h2 := T_lt I
  unfold Wrap.vOf
  split
  · rw [two_mul, pow_add]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h1.le) (Nat.mul_lt_mul_of_pos_left h2 (by positivity))
  · exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
theorem pow_le_pow_c (v j c : ℕ) (hj : j ≤ c) (hv : 1 ≤ v ∨ j = c) : v ^ j ≤ v ^ c := by
  rcases hv with hv | rfl
  · exact Nat.pow_le_pow_right hv hj
  · exact le_rfl
theorem vpow_lt (mode : Bool) (c : ℕ) : Wrap.vOf mode I ^ c < 2 ^ (2 * c * bitSize (enc I) + 1) := by
  have h := vOf_lt I mode
  calc Wrap.vOf mode I ^ c ≤ (2 ^ (2 * bitSize (enc I))) ^ c := Nat.pow_le_pow_left h.le c
    _ = 2 ^ (2 * c * bitSize (enc I)) := by rw [← pow_mul]; ring_nf
    _ < _ := Nat.pow_lt_pow_right (by norm_num) (by omega)
theorem lt_W {k c W X : ℕ} (hW : W0 I k c ≤ W) (h : X < 2 ^ (2 * c * bitSize (enc I) + 2 * bitSize (enc I) + 12)) :
    X < 2 ^ W := by
  refine lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) ?_)
  simp only [W0] at hW; nlinarith
theorem k_lt_W {k c W : ℕ} (hW : W0 I k c ≤ W) : k < 2 ^ W := by
  refine lt_of_lt_of_le (Nat.lt_size_self k) (Nat.pow_le_pow_right (by norm_num) ?_)
  simp only [W0] at hW; omega
theorem c_lt_W {k c W : ℕ} (hW : W0 I k c ≤ W) : c + 2 < 2 ^ W := by
  refine lt_of_lt_of_le (Nat.lt_two_pow_self (n := c + 2)) (Nat.pow_le_pow_right (by norm_num) ?_)
  simp only [W0] at hW; nlinarith
theorem small_lt (X : ℕ) (hX : X ≤ 17 * (enc I).length + 3 * I.n + 70) :
    X < 2 ^ (bitSize (enc I) + 8) := by
  have h1 := len_lt I
  have h2 := n_lt I
  rw [pow_add]; omega
theorem small_W {k c W X : ℕ} (hW : W0 I k c ≤ W) (hX : X ≤ 17 * (enc I).length + 3 * I.n + 70) :
    X < 2 ^ W :=
  lt_W I hW (lt_of_lt_of_le (small_lt I X hX) (Nat.pow_le_pow_right (by norm_num) (by nlinarith)))
theorem rdN_facts {W k c : ℕ} (hW : W0 I k c ≤ W) (σ : ℕ → ℤ)
    (h : PreE (enc I) (inBase (enc I).length) σ) :
    rdN.ok W σ ∧ rdN.eval σ = I.n := by
  obtain ⟨h16, h17, h18, hin, hz⟩ := h
  have hlen := enc_length I
  have hiB : inBase (enc I).length = 16 * (enc I).length + 64 := rfl
  have e1 : (σ 17 + 1).toNat = inBase (enc I).length + 1 := by rw [h17]; omega
  have hv : σ (inBase (enc I).length + 1) = I.n := by rw [hin 1 (by omega), enc_getD_one]
  refine ⟨⟨⟨by simp [Ex.ok], ?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [Ex.ok, Int.natAbs_one]; exact small_W I hW (X := 1) (by omega)
  · simp only [Ex.eval, h17]; rw [show ((inBase (enc I).length : ℤ) + 1) = ((inBase (enc I).length + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.natAbs_natCast]; exact small_W I hW (by omega)
  · simp only [Ex.eval, h17]; omega
  · simp only [rdN, Ex.eval, e1, hv]
end
section
variable (I : Instance) {W : ℕ} (k c : ℕ) (hW : W0 I k c ≤ W)
include hW
theorem vcomp_false_sht :
    SHT W (vCompSt false) (PreE (enc I) (inBase (enc I).length)) (fun σ => PreE (enc I) (inBase (enc I).length) σ ∧ σ 50 = Wrap.vOf false I)
      (vCompSt false).cost := by
  refine SHT.of_wp (by decide) (fun σ h => ?_) le_rfl
  obtain ⟨hok, hev⟩ := rdN_facts I hW σ h
  have hiB : inBase (enc I).length = 16 * (enc I).length + 64 := rfl
  refine ⟨by norm_num, hok, preE_upd h 50 (by norm_num) (by omega) _, ?_⟩
  simp [hev, Wrap.vOf]
theorem maxBody_sht (j : ℕ) (hj : j < I.n) :
    SHT W maxBody (fun σ => (PreE (enc I) (inBase (enc I).length) σ ∧ σ 53 = tpre I j) ∧ σ 51 = j)
      (fun σ => (PreE (enc I) (inBase (enc I).length) σ ∧ σ 53 = tpre I (j + 1)) ∧ σ 51 = j) maxBody.cost := by
  refine SHT.of_wp (by decide) (fun σ ⟨⟨h, h53⟩, h51⟩ => ?_) le_rfl
  have hP := h
  obtain ⟨h16, h17, h18, hin, hz⟩ := hP
  have hlen := enc_length I
  have hiB : inBase (enc I).length = 16 * (enc I).length + 64 := rfl
  have haddr : (σ 17 + (3 * σ 51 + 4)).toNat = inBase (enc I).length + (3 * j + 4) := by
    rw [h17, h51]; omega
  have hd : σ (inBase (enc I).length + (3 * j + 4)) = I.d ⟨j, hj⟩ := by
    rw [hin _ (by omega)]; exact enc_getD_d I ⟨j, hj⟩
  have hdlt := d_lt I ⟨j, hj⟩
  have htlt : tpre I j < 2 ^ bitSize (enc I) := by
    unfold tpre; apply lt_of_le_of_lt _ (T_lt I)
    exact Finset.sup_mono (Finset.filter_subset _ _)
  have hbig : 2 ^ bitSize (enc I) ≤ 2 ^ W := by
    apply Nat.pow_le_pow_right (by norm_num); simp only [W0] at hW; nlinarith
  simp only [maxBody, St.ifLe, wp, Ex.ok, Ex.eval]
  refine ⟨by norm_num, ⟨⟨by norm_num, ⟨⟨⟨by simp; exact small_W I hW (X := 3) (by omega), by norm_num, ?_⟩,
    by simp; exact small_W I hW (X := 4) (by omega), ?_⟩, ?_⟩⟩, ?_⟩, ?_⟩
  · rw [h51]; simp only [Int.natAbs_mul]; norm_num
    exact small_W I hW (X := 3 * j) (by omega)
  · rw [h51]; rw [show (3 : ℤ) * j + 4 = ((3 * j + 4 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    exact small_W I hW (by omega)
  · rw [h17, h51]; rw [show ((inBase (enc I).length : ℤ) + (3 * j + 4)) =
      ((inBase (enc I).length + (3 * j + 4) : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    exact small_W I hW (by omega)
  · rw [h17, h51]; omega
  · rw [haddr, hd]
    have hU := preE_upd h 54 (by norm_num) (by omega) (I.d ⟨j, hj⟩ : ℤ)
    simp only [Function.update_self]
    refine ⟨by norm_num, by norm_num, fun hle => ⟨by norm_num, by norm_num, ⟨⟨?_, ?_⟩, ?_⟩⟩, fun hlt => ⟨⟨hU, ?_⟩, ?_⟩⟩
    · exact preE_upd hU 53 (by norm_num) (by omega) _
    · rw [tpre_succ I j hj]
      rw [Function.update_of_ne (by norm_num), h53] at hle
      have : tpre I j ≤ I.d ⟨j, hj⟩ := by exact_mod_cast hle
      rw [max_eq_right this]
    · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num), h51]
    · rw [Function.update_of_ne (by norm_num), h53, tpre_succ I j hj]
      rw [Function.update_of_ne (by norm_num), h53] at hlt
      push_cast; omega
    · rw [Function.update_of_ne (by norm_num), h51]
omit hW in
theorem nT_lt : I.n * I.T < 2 ^ (2 * bitSize (enc I)) := by
  have := vOf_lt I true; simpa [Wrap.vOf] using this
theorem vcomp_true_sht :
    SHT W (vCompSt true) (PreE (enc I) (inBase (enc I).length))
      (fun σ => PreE (enc I) (inBase (enc I).length) σ ∧ σ 50 = Wrap.vOf true I)
      ((1 + 1) + (forCost I.n rdN.size maxBody.cost + ((Ex.mul rdN (.v 53)).size + 1))) := by
  have hiB : inBase (enc I).length = 16 * (enc I).length + 64 := rfl
  have hlen := enc_length I
  have h1 : SHT W (.asg 53 (.c 0)) (PreE (enc I) (inBase (enc I).length))
      (fun σ => PreE (enc I) (inBase (enc I).length) σ ∧ σ 53 = 0) (1 + 1) := by
    apply SHT.asg (by decide)
    intro σ h
    refine ⟨by norm_num, by simp [Ex.ok], preE_upd h 53 (by norm_num) (by omega) _, by simp [Ex.eval]⟩
  have h2 := SHT.forL (W := W) (i := 51) (hi := rdN) (body := maxBody)
    (P := fun σ => PreE (enc I) (inBase (enc I).length) σ ∧ σ 53 = 0) I.n
    (fun j σ => PreE (enc I) (inBase (enc I).length) σ ∧ σ 53 = tpre I j) (by norm_num) (by decide)
    (small_W I hW (by omega))
    (fun σ ⟨h, h53⟩ => ⟨preE_upd h 51 (by norm_num) (by omega) _, by
      rw [Function.update_of_ne (by norm_num), h53, tpre_zero]; rfl⟩)
    (fun j σ _ ⟨h, _⟩ => rdN_facts I hW σ h)
    (fun j σ z ⟨h, h53⟩ => ⟨preE_upd h 51 (by norm_num) (by omega) _, by
      rw [Function.update_of_ne (by norm_num), h53]⟩)
    (fun j hj => maxBody_sht I k c hW j hj)
  have h3 : SHT W (.asg 50 (.mul rdN (.v 53)))
      (fun σ => (PreE (enc I) (inBase (enc I).length) σ ∧ σ 53 = tpre I I.n) ∧ σ 51 = I.n)
      (fun σ => PreE (enc I) (inBase (enc I).length) σ ∧ σ 50 = Wrap.vOf true I)
      ((Ex.mul rdN (.v 53)).size + 1) := by
    apply SHT.asg (by decide)
    rintro σ ⟨⟨h, h53⟩, -⟩
    obtain ⟨hok, hev⟩ := rdN_facts I hW σ h
    rw [tpre_n] at h53
    have hb : I.n * I.T < 2 ^ W := lt_W I hW (lt_of_lt_of_le (nT_lt I)
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
    refine ⟨by norm_num, ⟨hok, by simp [Ex.ok], ?_⟩, preE_upd h 50 (by norm_num) (by omega) _, ?_⟩
    · simp only [Ex.eval, hev, h53]
      rw [show (I.n : ℤ) * I.T = ((I.n * I.T : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]; exact hb
    · simp [Ex.eval, hev, h53, Wrap.vOf]
  exact (h1.seq (h2.seq h3)).mono (fun _ h => h) (fun _ h => h) le_rfl
theorem pow_sht (mode : Bool) (hv1 : 1 ≤ Wrap.vOf mode I) :
    SHT W (powSt c)
      (fun σ => PreE (enc I) (inBase (enc I).length) σ ∧ σ 50 = Wrap.vOf mode I)
      (fun σ => PreE (enc I) (inBase (enc I).length) σ ∧ σ 52 = ((Wrap.vOf mode I ^ c : ℕ) : ℤ))
      ((1 + 1) + forCost c (Ex.c (c : ℤ)).size ((Ex.mul (.v 52) (.v 50)).size + 1)) := by
  have hiB : inBase (enc I).length = 16 * (enc I).length + 64 := rfl
  set v := Wrap.vOf mode I with hv
  have h1 : SHT W (.asg 52 (.c 1))
      (fun σ => PreE (enc I) (inBase (enc I).length) σ ∧ σ 50 = v)
      (fun σ => (PreE (enc I) (inBase (enc I).length) σ ∧ σ 50 = v) ∧ σ 52 = 1) (1 + 1) := by
    apply SHT.asg (by decide)
    rintro σ ⟨h, h50⟩
    refine ⟨by norm_num, ?_, ⟨preE_upd h 52 (by norm_num) (by omega) _, ?_⟩, by simp [Ex.eval]⟩
    · simp only [Ex.ok, Int.natAbs_one]; exact small_W I hW (X := 1) (by omega)
    · rw [Function.update_of_ne (by norm_num), h50]
  have hc := c_lt_W I hW
  have h2 := SHT.forL (W := W) (i := 51) (hi := .c (c : ℤ)) (body := .asg 52 (.mul (.v 52) (.v 50)))
    (P := fun σ => (PreE (enc I) (inBase (enc I).length) σ ∧ σ 50 = v) ∧ σ 52 = 1) c
    (fun j σ => PreE (enc I) (inBase (enc I).length) σ ∧ σ 50 = v ∧ σ 52 = ((v ^ j : ℕ) : ℤ))
    (by norm_num) (by simp [Ex.depth]) hc
    (fun σ ⟨⟨h, h50⟩, h52⟩ => ⟨preE_upd h 51 (by norm_num) (by omega) _, by
      rw [Function.update_of_ne (by norm_num), h50], by
      rw [Function.update_of_ne (by norm_num), h52]; simp⟩)
    (fun j σ _ _ => ⟨by simp only [Ex.ok, Int.natAbs_natCast]; omega, by simp [Ex.eval]⟩)
    (fun j σ z ⟨h, h50, h52⟩ => ⟨preE_upd h 51 (by norm_num) (by omega) _, by
      rw [Function.update_of_ne (by norm_num), h50], by rw [Function.update_of_ne (by norm_num), h52]⟩)
    (fun j hj => by
      apply SHT.asg (by decide)
      rintro σ ⟨⟨h, h50, h52⟩, h51⟩
      have hpw : v ^ (j + 1) ≤ v ^ c := pow_le_pow_c v (j + 1) c (by omega) (Or.inl hv1)
      have hlt : v ^ (j + 1) < 2 ^ W := lt_W I hW (lt_of_le_of_lt hpw (lt_of_lt_of_le (vpow_lt I mode c)
        (Nat.pow_le_pow_right (by norm_num) (by omega))))
      refine ⟨by norm_num, ⟨by simp [Ex.ok], by simp [Ex.ok], ?_⟩, ⟨⟨preE_upd h 52 (by norm_num) (by omega) _,
        by rw [Function.update_of_ne (by norm_num), h50], ?_⟩, ?_⟩⟩
      · simp only [Ex.eval, h52, h50]
        rw [show ((v ^ j : ℕ) : ℤ) * (v : ℤ) = ((v ^ (j + 1) : ℕ) : ℤ) by push_cast; ring,
          Int.natAbs_natCast]; exact hlt
      · simp only [Function.update_self, Ex.eval, h52, h50]; push_cast; ring
      · rw [Function.update_of_ne (by norm_num), h51])
  exact (h1.seq h2).mono (fun _ h => h) (fun σ ⟨⟨h, _, h52⟩, _⟩ => ⟨h, h52⟩) le_rfl
theorem tail_sht (P : ℕ) (hP : P < 2 ^ (2 * c * bitSize (enc I) + 1)) :
    SHT W (tailSt k)
      (fun σ => PreE (enc I) (inBase (enc I).length) σ ∧ σ 52 = (P : ℤ))
      (PreE (enc I ++ [(k : ℤ)] ++ List.replicate P 0) (inBase (enc I).length)) (tailSt k).cost := by
  have hiB : inBase (enc I).length = 16 * (enc I).length + 64 := rfl
  have hlenlt := len_lt I
  set L := (enc I).length with hL
  set iB := inBase L with hiBd
  have hM : L < 2 ^ (2 * c * bitSize (enc I) + bitSize (enc I) + 1) ∧
      P < 2 ^ (2 * c * bitSize (enc I) + bitSize (enc I) + 1) := by
    constructor
    · exact lt_of_lt_of_le hlenlt (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le hP (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hM2 : 2 ^ (2 * c * bitSize (enc I) + bitSize (enc I) + 1) * 128 ≤
      2 ^ (2 * c * bitSize (enc I) + 2 * bitSize (enc I) + 12) := by
    have := pow_mul_128 (2 * c * bitSize (enc I) + bitSize (enc I) + 1) (bitSize (enc I) + 11) (by omega)
    rwa [show 2 * c * bitSize (enc I) + bitSize (enc I) + 1 + (bitSize (enc I) + 11) =
      2 * c * bitSize (enc I) + 2 * bitSize (enc I) + 12 by ring] at this
  have hbig : L + 1 + P < 2 ^ W := lt_W I hW (by omega)
  have hbig2 : iB + (L + 1 + P) < 2 ^ W := lt_W I hW (by omega)
  have hk := k_lt_W I hW
  refine SHT.of_wp (by simp [tailSt, St.dok, Ex.depth]) (fun σ ⟨h, h52⟩ => ?_) le_rfl
  obtain ⟨h16, h17, h18, hin, hz⟩ := h
  simp only [tailSt, wp, Ex.ok, Ex.eval]
  have hA : (σ 18).toNat = iB + L := by rw [h18]; omega
  rw [hA]
  refine ⟨by norm_num, by simp only [Int.natAbs_natCast]; exact hk, by rw [h18]; omega, by norm_num, ?_⟩
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h16, h52]
  refine ⟨⟨⟨by norm_num, by simp only [Int.natAbs_one]; omega, ?_⟩, by norm_num, ?_⟩, by norm_num, ?_⟩
  · rw [show (L : ℤ) + 1 = ((L + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]; omega
  · rw [show (L : ℤ) + 1 + P = ((L + 1 + P : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]; omega
  rw [Function.update_self, Function.update_of_ne (by norm_num), Function.update_of_ne (by omega), h17]
  refine ⟨⟨by norm_num, by norm_num, ?_⟩, ?_⟩
  · rw [show (iB : ℤ) + ((L : ℤ) + 1 + P) = ((iB + (L + 1 + P) : ℕ) : ℤ) by push_cast; ring,
      Int.natAbs_natCast]; omega
  have hylen : (enc I ++ [(k : ℤ)] ++ List.replicate P 0).length = L + 1 + P := by simp [hL]; omega
  refine ⟨?_, ?_, ?_, fun j hj => ?_, fun a ha => ?_⟩
  · rw [Function.update_of_ne (by norm_num), Function.update_self, hylen]; push_cast; ring
  · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num),
      Function.update_of_ne (by omega), h17]
  · rw [Function.update_self, hylen]; push_cast; ring
  · rw [hylen] at hj
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), getD_pad]
    split_ifs with h1 h2
    · rw [Function.update_of_ne (by omega)]; exact hin j h1
    · subst h2; rw [Function.update_self]
    · rw [Function.update_of_ne (by omega)]; exact hz _ (by omega)
  · rw [hylen] at ha
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hz _ (by omega)
theorem body_sht (mode : Bool) (hv1 : 1 ≤ Wrap.vOf mode I) :
    SHT W (bodySt mode k c) (PreE (enc I) (inBase (enc I).length))
      (PreE (enc I ++ [(k : ℤ)] ++ List.replicate (Wrap.vOf mode I ^ c) 0) (inBase (enc I).length))
      (vCost mode I.n + (powCost c + (tailSt k).cost)) := by
  have hv : SHT W (vCompSt mode) (PreE (enc I) (inBase (enc I).length))
      (fun σ => PreE (enc I) (inBase (enc I).length) σ ∧ σ 50 = Wrap.vOf mode I) (vCost mode I.n) := by
    cases mode
    · exact vcomp_false_sht I k c hW
    · exact vcomp_true_sht I k c hW
  exact hv.seq ((pow_sht I k c hW mode hv1).seq (tail_sht I k c hW _ (vpow_lt I mode c)))
theorem pad_big (mode : Bool) (hn : 2 ≤ I.n) (hv1 : 1 ≤ Wrap.vOf mode I) :
    SHT W (padSt mode k c) (PreE (enc I) (inBase (enc I).length))
      (PreE (Wrap.padIn mode k c I) (inBase (enc I).length)) (padCostBig mode c k I.n) := by
  have hpad : Wrap.padIn mode k c I = enc I ++ [(k : ℤ)] ++ List.replicate (Wrap.vOf mode I ^ c) 0 := by
    unfold Wrap.padIn; rw [if_neg (by omega)]
  rw [hpad]
  refine (SHT.ite (T1 := 0) (by decide) (by decide) (fun σ h => ⟨(rdN_facts I hW σ h).1, ?_⟩)
    (SHT_false (fun σ ⟨h, hle⟩ => by rw [(rdN_facts I hW σ h).2] at hle; simp [Ex.eval] at hle; omega))
    ((body_sht I k c hW mode hv1).mono (fun σ h => h.1) (fun _ h => h) le_rfl)).mono
    (fun _ h => h) (fun _ h => h) (le_of_eq (by simp [padCostBig]))
  simp only [Ex.ok, Int.natAbs_one]; exact small_W I hW (X := 1) (by omega)
theorem pad_small (mode : Bool) (hn : I.n ≤ 1) :
    SHT W (padSt mode k c) (PreE (enc I) (inBase (enc I).length))
      (PreE (Wrap.padIn mode k c I) (inBase (enc I).length)) padCostSmall := by
  have hpad : Wrap.padIn mode k c I = enc I := by
    unfold Wrap.padIn; rw [if_pos hn]
  rw [hpad]
  refine (SHT.ite (T2 := 0) (by decide) (by decide) (fun σ h => ⟨(rdN_facts I hW σ h).1, ?_⟩)
    ((SHT.skip _).mono (fun σ h => h.1) (fun _ h => h) le_rfl)
    (SHT_false (fun σ ⟨h, hle⟩ => by
      rw [(rdN_facts I hW σ h).2] at hle; simp [Ex.eval] at hle; omega))).mono
    (fun _ h => h) (fun _ h => h) (le_of_eq (by simp [padCostSmall]))
  simp only [Ex.ok, Int.natAbs_one]; exact small_W I hW (X := 1) (by omega)
end
end CoordBoundaries.Throughput.WrapImpl
end


