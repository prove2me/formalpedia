-- Prove2me | Definitions.hex_61.hex_8f.Def_SubsetSumPartialMatch_SubsetSum_C32Lib_D
-- name    : SubsetSumPartialMatch_SubsetSum_C32Lib_D
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T22:48:03.490938+00:00
-- url     : https://prove2.me/theorems/618f1eb0-033f-5ef6-8d38-02b9f15fe357
-- title:
--   C32 library D: main loop of the left lister, count decision of the right lister, setup blocks
-- statement:
--   Supporting library for Corollary 3.2 (uniform edge listing). It contains the main loop of the left lister $A_L$, which runs over all masks with $d$ ones, and the decision block of the right lister $A_R$, which counts the digits to determine the removal set. It also contains the setup blocks: powers of the base constants, the digit padding, and the constant edge tables of the base circuit.
-- source:
--   Subset Sum via Partial Match, Corollary 3.2 and its proof, pp. 17-18 (balanced construction of Theorem 3.1)

import Mathlib
import Definitions.hex_a5.hex_85.Def_SubsetSumPartialMatch_SubsetSum_C32Lib_C


/-!
# C32 part N: the left program's main loop over all `d`-subsets (Gosper enumeration)
-/

namespace SubsetSumPartialMatch.SubsetSum.C32
open SubsetSumPartialMatch.SubsetSum

theorem range_filter_split (p : ℕ → Bool) {a b : ℕ} (h : a ≤ b) :
    (List.range b).filter p = (List.range a).filter p ++ (List.range' a (b - a)).filter p := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add, List.filter_append, Nat.add_sub_cancel_left, List.range'_eq_map_range]

theorem procL_step (d x y M : ℕ) (hx : x < M) (hpx : pc x = d) (hxy : x < y)
    (hgap : ∀ z, x < z → z < y → pc z ≠ d) :
    (List.range (min y M)).filter (fun z => pc z = d) =
      (List.range (min x M)).filter (fun z => pc z = d) ++ [x] := by
  rw [range_filter_split _ (show x ≤ min y M by omega), Nat.min_eq_left hx.le]
  congr 1
  obtain ⟨c, hc⟩ : ∃ c, min y M - x = c + 1 := ⟨min y M - x - 1, by omega⟩
  rw [hc, List.range'_succ, List.filter_cons, if_pos (by simpa using hpx)]
  congr 1
  rw [List.filter_eq_nil_iff]
  intro z hz
  rw [List.mem_range'_1] at hz
  simpa using hgap z (by omega) (by omega)

theorem procL_full (d M x : ℕ) (hx : M ≤ x) :
    (List.range (min x M)).filter (fun z => pc z = d) = (List.range M).filter (fun z => pc z = d) := by
  rw [Nat.min_eq_right hx]

theorem procL_len_le {α : Type} (f : ℕ → List α) (d x M : ℕ) :
    (((List.range (min x M)).filter (fun z => pc z = d)).flatMap f).length ≤
      (((List.range M).filter (fun z => pc z = d)).flatMap f).length := by
  rw [range_filter_split _ (show min x M ≤ M by omega), List.flatMap_append, List.length_append]
  omega

/-- The removal-mask predicate for mask `v`. -/
def Rv (v : ℕ) (i : ℕ) : Bool := decide (v / 2 ^ i % 2 = 1)

def outL (k β B N d Md : ℕ) (rowOf : ℕ → List (ℕ × ℤ)) (dig : ℕ → ℕ) (x : ℕ) : List ℤ :=
  outW ((Md * x : ℕ) : ℤ) (prodL (fun b => rowOf (codeOf k β (posOf k (Rv x) N) dig b)) B d)

/-- Registers and arrays that stay fixed during the main loop. -/
def PersL (N d Md k β B : ℕ) (dig : ℕ → ℕ) (rowOf : ℕ → List (ℕ × ℤ)) (m : Mem) : Prop :=
  m 1 = N ∧ m 4 = d ∧ m 5 = Md ∧ m 7 = ((2 ^ N : ℕ) : ℤ) ∧ m 9 = 1 ∧ m 11 = k ∧ m 13 = β ∧
    m 15 = B ∧ (∀ p < N, m (ad 11 p) = dig p) ∧
    (∀ c < β ^ k, m (ad 5 c) = (rowOf c).length ∧ RowRep m (c * B) (rowOf c))

theorem PersL.fr {N d Md k β B : ℕ} {dig : ℕ → ℕ} {rowOf : ℕ → List (ℕ × ℤ)} {m m' : Mem}
    (hP : PersL N d Md k β B dig rowOf m) {rs js : List ℕ} (hF : Fr rs js m m')
    (hrs : ∀ r ∈ rs, r < 64) (hjs : ∀ j ∈ js, j < 16)
    (h1 : 1 ∉ rs) (h4 : 4 ∉ rs) (h5 : 5 ∉ rs) (h7 : 7 ∉ rs) (h9 : 9 ∉ rs) (h11 : 11 ∉ rs)
    (h13 : 13 ∉ rs) (h15 : 15 ∉ rs) (j3 : 3 ∉ js) (j4 : 4 ∉ js) (j5 : 5 ∉ js) (j11 : 11 ∉ js) :
    PersL N d Md k β B dig rowOf m' := by
  obtain ⟨p1, p4, p5, p7, p9, p11, p13, p15, pD, pT⟩ := hP
  refine ⟨by rw [fr_reg' hF (by norm_num) h1, p1], by rw [fr_reg' hF (by norm_num) h4, p4],
    by rw [fr_reg' hF (by norm_num) h5, p5], by rw [fr_reg' hF (by norm_num) h7, p7],
    by rw [fr_reg' hF (by norm_num) h9, p9], by rw [fr_reg' hF (by norm_num) h11, p11],
    by rw [fr_reg' hF (by norm_num) h13, p13], by rw [fr_reg' hF (by norm_num) h15, p15],
    fun p hp => by rw [fr_arr' hF (by norm_num) j11 hjs hrs, pD p hp], fun c hc => ?_⟩
  obtain ⟨t1, t2⟩ := pT c hc
  refine ⟨by rw [fr_arr' hF (by norm_num) j5 hjs hrs, t1], fun v hv => ?_⟩
  obtain ⟨u1, u2⟩ := t2 v hv
  exact ⟨by rw [fr_arr' hF (by norm_num) j3 hjs hrs, u1], by rw [fr_arr' hF (by norm_num) j4 hjs hrs, u2]⟩


theorem OutRep.fr {m m' : Mem} {O : List ℤ} (h : OutRep m O) {rs js : List ℕ} (hF : Fr rs js m m')
    (hrs : ∀ r ∈ rs, r < 64) (hjs : ∀ j ∈ js, j < 16) (h8 : 8 ∉ rs) (j10 : 10 ∉ js) :
    OutRep m' O :=
  ⟨by rw [fr_reg' hF (by norm_num) h8, h.1], fun u hu => by
    rw [fr_arr' hF (by norm_num) j10 hjs hrs, h.2 u hu]⟩

def bodyL (k : ℕ) : Block :=
  I (.const 24 0) ;; I (.add 24 24 6) ;; perS k DL ;; gosper ;; I (.sub 20 7 6)

def loopL (k : ℕ) : Block := Block.while 20 (bodyL k)

def bodyLCost (k N d D L : ℕ) : ℕ := 1 + (1 + (perCost k (1 + (1 + 1)) N d D L + (gCost N + 1)))

def InvL (k β B N d Md : ℕ) (rowOf : ℕ → List (ℕ × ℤ)) (dig : ℕ → ℕ) (m : Mem) : Prop :=
  ∃ x : ℕ, m 6 = x ∧ pc x = d ∧ m 20 = ((2 ^ N : ℕ) : ℤ) - x ∧ PersL N d Md k β B dig rowOf m ∧
    OutRep m (((List.range (min x (2 ^ N))).filter (fun z => pc z = d)).flatMap
      (outL k β B N d Md rowOf dig))

def muL (N d : ℕ) (m : Mem) : ℕ := ((popList N d).filter (fun z => decide ((m 6).toNat ≤ z))).length

theorem gosper_bound (x v mm H : ℕ) (hmm : 1 ≤ mm) (hx : x = 2 ^ v * (2 ^ mm * H + (2 ^ mm - 1))) :
    x + 2 ^ v + (2 ^ (mm - 1) - 1) ≤ 3 * x := by
  have hpm : 2 ^ mm = 2 * 2 ^ (mm - 1) := by rw [← pow_succ']; congr 1; omega
  have h1 := Nat.one_le_two_pow (n := mm - 1)
  have hv1 := Nat.one_le_two_pow (n := v)
  have ho : 2 ^ (mm - 1) ≤ 2 ^ mm * H + (2 ^ mm - 1) := by omega
  have : 2 ^ v ≤ x := by
    rw [hx]; exact Nat.le_mul_of_pos_right _ (by omega)
  have : 2 ^ (mm - 1) ≤ x := by
    rw [hx]; exact le_trans ho (Nat.le_mul_of_pos_left _ (by omega))
  omega

theorem rq_loopL {W Γ : ℕ} (hW8 : 8 ≤ W) (hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W)
    (k β B N d D Lmax Md : ℕ) (rowOf : ℕ → List (ℕ × ℤ)) (dig : ℕ → ℕ)
    (hd : 1 ≤ d) (hβ : 1 ≤ β) (hB : 1 ≤ B) (hkd : k * d ≤ N) (hN : 16 * N + 300 ≤ Γ)
    (hβk : β ^ k ≤ Γ) (hk : k ≤ Γ) (hdig : ∀ p, dig p < β) (hDl : ∀ c, (rowOf c).length ≤ D)
    (hL : ∀ R : ℕ → Bool, ∀ b ≤ d,
      (prodL (fun b => rowOf (codeOf k β (posOf k R N) dig b)) B b).length ≤ Lmax)
    (hb1 : 16 * (Lmax + Lmax + D + β ^ k * B) + 300 ≤ Γ) (hdW : d ≤ Γ)
    (hb2 : ∀ R : ℕ → Bool, ∀ b < d, B ^ (b + 1) ≤ Γ ∧
      ∀ p ∈ prodL (fun b => rowOf (codeOf k β (posOf k R N) dig b)) B b,
      ∀ q ∈ rowOf (codeOf k β (posOf k R N) dig b),
        ((q.1 : ℤ) * ((B ^ b : ℕ) : ℤ)).natAbs ≤ Γ ∧ (p.1 + (q.1 : ℤ) * ((B ^ b : ℕ) : ℤ)).natAbs ≤ Γ ∧
        (p.2 * q.2).natAbs ≤ Γ)
    (hMx : Md * 2 ^ N ≤ Γ) (hG : 4 * 2 ^ N + 8 ≤ Γ)
    (hbO : 16 * (((popList N d).flatMap (outL k β B N d Md rowOf dig)).length + 2 * Lmax) + 300 ≤ Γ)
    (hq : ∀ R : ℕ → Bool, ∀ x < 2 ^ N, ∀ p ∈ prodL (fun b => rowOf (codeOf k β (posOf k R N) dig b)) B d,
      (p.1 + ((Md * x : ℕ) : ℤ)).natAbs ≤ Γ)
    (m : Mem) (h0 : InvL k β B N d Md rowOf dig m) :
    RQ W (loopL k) m (fun m' => PersL N d Md k β B dig rowOf m' ∧
      OutRep m' ((popList N d).flatMap (outL k β B N d Md rowOf dig)))
      ((N.choose d) * (bodyLCost k N d D Lmax + 2) + 1) := by
  refine (RQ.while (by norm_num) (N.choose d) (InvL k β B N d Md rowOf dig) (muL N d) ?_ h0 ?_).mono
    ?_ le_rfl
  rotate_left
  · unfold muL; rw [← popList_length]; exact List.length_filter_le _ _
  · rintro m' ⟨⟨x, h6, hpx, h20, hP, hO⟩, hle⟩
    have hx : 2 ^ N ≤ x := by
      have := h20 ▸ hle; push_cast at this; exact_mod_cast (by linarith : ((2:ℤ) ^ N) ≤ x)
    refine ⟨hP, ?_⟩
    rw [procL_full _ _ _ hx] at hO; exact hO
  intro m ⟨x, h6, hpx, h20, hP, hO⟩ hpos
  have hxN : x < 2 ^ N := by
    rw [h20] at hpos; push_cast at hpos; exact_mod_cast (by linarith : (x : ℤ) < 2 ^ N)
  have hx0 : x ≠ 0 := by rintro rfl; rw [pc_zero] at hpx; omega
  have hxΓ : x ≤ Γ := by omega
  refine RQ.seq (rq_const (v := 0) (d := 24) (by norm_num) (by simpa using wl_small (c := 0) hW8 (by norm_num)))
    fun m1 ⟨e1, o1⟩ => ?_
  refine RQ.seq (rq_add (by norm_num) (by norm_num) (by norm_num) ?_) fun m2 ⟨e2, o2⟩ => ?_
  · rw [e1, o1 6 (by norm_num), h6]; apply hwl; simpa using hxΓ
  have F2 : Fr [24] [] m m2 := (only1_fr (by simp) o1).trans (only1_fr (by simp) o2)
  have g24 : m2 24 = x := by rw [e2, e1, o1 6 (by norm_num), h6]; simp
  have g6 : m2 6 = x := by rw [fr_reg' F2 (by norm_num) (by simp), h6]
  have hP2 := hP.fr F2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hO2 := hO.fr F2 (by simp) (by simp) (by simp) (by simp)
  obtain ⟨p1, p4, p5, p7, p9, p11, p13, p15, pD, pT⟩ := hP2
  set O := ((List.range (min x (2 ^ N))).filter (fun z => pc z = d)).flatMap
      (outL k β B N d Md rowOf dig) with hOdef
  have hOl : O.length ≤ ((popList N d).flatMap (outL k β B N d Md rowOf dig)).length :=
    procL_len_le _ d x (2 ^ N)
  let J : ℕ → Mem → Prop := fun i m => m 24 = ((x / 2 ^ i : ℕ) : ℤ) ∧ m 6 = x
  have hJs : ∀ i m m', J i m → Fr stRegs [1, 2] m m' → J i m' := fun i m m' ⟨a, b⟩ hF =>
    ⟨by rw [fr_reg' hF (by norm_num) (by simp [stRegs]), a],
     by rw [fr_reg' hF (by norm_num) (by simp [stRegs]), b]⟩
  refine RQ.seq (rq_perS hW8 hwl k β B N d D Lmax rowOf dig (Rv x) DL (1 + (1 + 1)) [24, 26, 27]
    (by decide) J (fun i => J (i + 1)) hJs (fun i => hJs (i + 1)) ?_ x Md (fun m h => h.2)
    hβ hB hkd hN hβk hk hdig hDl (hL (Rv x)) hb1 hdW (hb2 (Rv x)) O
    (le_trans (Nat.mul_le_mul_left _ hxN.le) hMx) (by omega) (hq (Rv x) x hxN) m2
    p1 p4 p5 p9 p11 p13 p15 pD pT hO2 ⟨by simpa using g24, g6⟩) fun m3 ⟨hO3, F3, n9⟩ => ?_
  · intro i _ m' _ _ _ ⟨a, b⟩
    refine (rq_DL hW8 x i m' a).mono (fun m'' ⟨c1, c2, c3⟩ => ⟨c1, ⟨c2, ?_⟩, c3⟩) le_rfl
    rw [fr_reg' c3 (by norm_num) (by simp), b]
  have g6' : m3 6 = x := by rw [fr_reg' F3 (by norm_num) (by simp [stRegs, prodRegs, appRegs]), g6]
  refine RQ.seq (rq_gosper hW8 hwl x N hx0 hxN (by omega) m3 g6' n9) fun m4 ⟨⟨v, mm, H, hH, hmm, hxe, h46⟩, F4⟩ => ?_
  have gn := gosper_next v mm H hmm hH
  dsimp only at gn
  rw [← hxe] at gn
  obtain ⟨g1, g2, g3⟩ := gn
  set y := x + 2 ^ v + (2 ^ (mm - 1) - 1) with hy
  have hy3 : y ≤ 3 * x := gosper_bound x v mm H hmm hxe
  have hP3 := (PersL.fr ⟨p1, p4, p5, p7, p9, p11, p13, p15, pD, pT⟩ F3 (by simp [stRegs, prodRegs, appRegs])
    (by simp) (by simp [stRegs, prodRegs, appRegs]) (by simp [stRegs, prodRegs, appRegs])
    (by simp [stRegs, prodRegs, appRegs]) (by simp [stRegs, prodRegs, appRegs])
    (by simp [stRegs, prodRegs, appRegs]) (by simp [stRegs, prodRegs, appRegs])
    (by simp [stRegs, prodRegs, appRegs]) (by simp [stRegs, prodRegs, appRegs])
    (by simp) (by simp) (by simp) (by simp))
  have hP4 := hP3.fr F4 (by simp [gRegs]) (by simp) (by simp [gRegs]) (by simp [gRegs]) (by simp [gRegs])
    (by simp [gRegs]) (by simp [gRegs]) (by simp [gRegs]) (by simp [gRegs]) (by simp [gRegs])
    (by simp) (by simp) (by simp) (by simp)
  have hO4 := hO3.fr F4 (by simp [gRegs]) (by simp) (by simp [gRegs]) (by simp)
  have q7 : m4 7 = ((2 ^ N : ℕ) : ℤ) := hP4.2.2.2.1
  refine RQ.mono (rq_sub (by norm_num) (by norm_num) (by norm_num) ?_) (fun m5 ⟨e5, o5⟩ => ?_) le_rfl
  · rw [q7, h46]; apply hwl
    have : ((2 ^ N : ℕ) : ℤ) - (y : ℤ) = ((2 ^ N : ℤ) - (y : ℤ)) := by push_cast; ring
    omega
  have F5 : Fr [20] [] m4 m5 := only1_fr (by simp) o5
  refine ⟨⟨y, by rw [o5 6 (by norm_num), h46], by rw [g2, hpx], by rw [e5, q7, h46],
    hP4.fr F5 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), ?_⟩, ?_⟩
  · have := hO4.fr F5 (by simp) (by simp) (by simp) (by simp)
    rw [procL_step d x y (2 ^ N) hxN hpx g1 (fun z h1 h2 => hpx ▸ g3 z h1 h2), List.flatMap_append,
      List.flatMap_singleton]
    exact this
  · unfold muL
    rw [o5 6 (by norm_num), h46, h6]
    simp only [Int.toNat_natCast]
    have e : (popList N d).filter (fun z => decide (y ≤ z)) =
        ((popList N d).filter (fun z => decide (x ≤ z))).filter (fun z => decide (y ≤ z)) := by
      rw [List.filter_filter]; congr 1; funext z
      by_cases h : y ≤ z
      · have : x ≤ z := by omega
        simp [h, this]
      · simp [h]
    rw [e, List.length_filter_lt_length_iff_exists]
    exact ⟨x, List.mem_filter.mpr ⟨mem_popList.mpr ⟨hxN, hpx⟩, by simp⟩, by simp; omega⟩

end SubsetSumPartialMatch.SubsetSum.C32


/-!
# C32 part P: the right decision block (balance test on the top `k` stack entries)
-/

namespace SubsetSumPartialMatch.SubsetSum.C32
open SubsetSumPartialMatch.SubsetSum
open SubsetSumPartialMatch.SubsetSum.BalanceStack (runWith pushStep topBal)

def wOf (dig : ℕ → ℕ) (p : ℕ) : Bool := decide (dig p / 2 = 1)

theorem rev_getD (l : List ℕ) (t : ℕ) (ht : t < l.length) :
    l.reverse.getD (l.length - 1 - t) 0 = l.getD t 0 := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_reverse (by omega)]
  congr 2; omega

theorem countP_take_succ (w : ℕ → Bool) (l : List ℕ) (t : ℕ) (ht : t < l.length) :
    (l.take (t + 1)).countP w = (l.take t).countP w + if w (l.getD t 0) then 1 else 0 := by
  rw [List.take_add_one, List.countP_append, List.getElem?_eq_getElem ht]
  simp only [Option.toList_some, List.countP_singleton, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem ht, Option.getD_some]

def cntBody : Block :=
  I (.sub 28 28 9) ;; Block.straight (rd 30 1 28) ;; Block.straight (rd 32 11 30) ;;
    I (.div 32 32 26) ;; I (.add 29 29 32)

def cntRegs : List ℕ := [28, 29, 30, 31, 32, 62, 63]

theorem rq_cntBody {W Γ : ℕ} (hW8 : 8 ≤ W) (hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W)
    (N : ℕ) (hΓ : 64 + 16 * N + 16 ≤ Γ) (dig : ℕ → ℕ) (hdig3 : ∀ p, dig p < 3)
    (S : List ℕ) (hS : ∀ p ∈ S, p < N) (hSN : S.length ≤ N) (t : ℕ) (ht : t < S.length)
    (m0 : Mem) (hSt : ∀ j < S.length, m0 (ad 1 j) = (S.reverse.getD j 0 : ℤ))
    (hDg : ∀ p < N, m0 (ad 11 p) = dig p) (h26 : m0 26 = 2)
    (m : Mem) (h28 : m 28 = ((S.length - t : ℕ) : ℤ))
    (h29 : m 29 = (((S.take t).countP (wOf dig) : ℕ) : ℤ))
    (hF : Fr cntRegs [] m0 m) (h9 : m 9 = 1) :
    RQ W cntBody m (fun m' => m' 28 = ((S.length - (t + 1) : ℕ) : ℤ) ∧
      m' 29 = (((S.take (t + 1)).countP (wOf dig) : ℕ) : ℤ) ∧
      Fr cntRegs [] m0 m' ∧ m' 31 = m 31 ∧ m' 9 = 1) (1 + (5 + (5 + (1 + 1)))) := by
  have hb : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W := hwl
  refine RQ.seq (rq_sub (by norm_num) (by norm_num) (by norm_num) ?_) fun m1 ⟨e1, o1⟩ => ?_
  · apply hb; rw [h28, h9]; omega
  have g1 : m1 28 = ((S.length - 1 - t : ℕ) : ℤ) := by rw [e1, h28, h9]; omega
  set p := S.getD t 0 with hp
  have hpN : p < N := hS _ (by rw [hp, List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht)
  refine RQ.seq (rq_rd (by norm_num) (by norm_num) (by norm_num) hW8 g1 ?_) fun m2 ⟨e2, o2⟩ => ?_
  · apply hb; unfold ad; omega
  have g2 : m2 30 = (p : ℤ) := by
    rw [e2, o1 _ (reg_ne_ad (by norm_num)).symm, hF.arr (by norm_num) (by simp) _ (by simp [cntRegs]),
      hSt _ (by omega), rev_getD _ _ ht]
  refine RQ.seq (rq_rd (by norm_num) (by norm_num) (by norm_num) hW8 g2 ?_) fun m3 ⟨e3, o3⟩ => ?_
  · apply hb; unfold ad; omega
  have g3 : m3 32 = (dig p : ℤ) := by
    rw [e3, o2 _ (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)),
      o1 _ (reg_ne_ad (by norm_num)).symm, hF.arr (by norm_num) (by simp) _ (by simp [cntRegs]), hDg p hpN]
  have g26 : m3 26 = 2 := by
    rw [o3 26 (by norm_num) (by norm_num) (by norm_num), o2 26 (by norm_num) (by norm_num) (by norm_num),
      o1 26 (by norm_num), fr_reg' hF (by norm_num) (by simp [cntRegs]), h26]
  refine RQ.seq (rq_div (by norm_num) (by norm_num) (by norm_num)) fun m4 ⟨e4, o4⟩ => ?_
  have g4 : m4 32 = ((dig p / 2 : ℕ) : ℤ) := by rw [e4, g3, g26]; push_cast; rfl
  have g29 : m4 29 = (((S.take t).countP (wOf dig) : ℕ) : ℤ) := by
    rw [o4 29 (by norm_num), o3 29 (by norm_num) (by norm_num) (by norm_num),
      o2 29 (by norm_num) (by norm_num) (by norm_num), o1 29 (by norm_num), h29]
  have hd3 := hdig3 p
  refine RQ.mono (rq_add (by norm_num) (by norm_num) (by norm_num) ?_) (fun m5 ⟨e5, o5⟩ => ?_) le_rfl
  · apply hb; rw [g29, g4]
    have := List.countP_le_length (p := wOf dig) (l := S.take t)
    simp only [List.length_take] at this
    push_cast; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [o5 28 (by norm_num), o4 28 (by norm_num), o3 28 (by norm_num) (by norm_num) (by norm_num),
      o2 28 (by norm_num) (by norm_num) (by norm_num), g1]; congr 1; omega
  · rw [e5, g29, g4, countP_take_succ _ _ _ ht, ← hp]
    by_cases hw : dig p / 2 = 1
    · simp [wOf, hw]
    · have : dig p / 2 = 0 := by omega
      simp [wOf, this]
  refine ⟨?_, ?_, ?_⟩
  · refine hF.trans (Fr.trans (only1_fr (by simp [cntRegs]) o1) (Fr.trans
      (only3_fr_reg (by simp [cntRegs]) (by simp [cntRegs]) (by simp [cntRegs]) o2) (Fr.trans
      (only3_fr_reg (by simp [cntRegs]) (by simp [cntRegs]) (by simp [cntRegs]) o3) (Fr.trans
      (only1_fr (by simp [cntRegs]) o4) (only1_fr (by simp [cntRegs]) o5)))))
  · rw [o5 31 (by norm_num), o4 31 (by norm_num), o3 31 (by norm_num) (by norm_num) (by norm_num),
      o2 31 (by norm_num) (by norm_num) (by norm_num), o1 31 (by norm_num)]
  · rw [o5 9 (by norm_num), o4 9 (by norm_num), o3 9 (by norm_num) (by norm_num) (by norm_num),
      o2 9 (by norm_num) (by norm_num) (by norm_num), o1 9 (by norm_num), h9]

def cntBlk : Block :=
  I (.const 29 0) ;; I (.const 28 0) ;; I (.add 28 28 17) ;; I (.const 31 0) ;; I (.add 31 31 11) ;;
    I (.const 26 2) ;; forLoop 31 9 cntBody ;; I (.sub 30 29 12) ;; I (.mul 30 30 30) ;; I (.sub 27 9 30)

def cntCost (k : ℕ) : ℕ :=
  1 + (1 + (1 + (1 + (1 + (1 + ((k * ((1 + (5 + (5 + (1 + 1)))) + 3) + 1) + (1 + (1 + 1))))))))

def DRregs : List ℕ := [6, 24, 26, 27, 28, 29, 30, 31, 32, 62, 63]
def CBregs : List ℕ := [26, 27, 28, 29, 30, 31, 32, 62, 63]

theorem sq_pos_iff (v : ℤ) : 0 < 1 - v * v ↔ v = 0 := by
  constructor
  · intro h; by_contra hv
    rcases lt_or_gt_of_ne hv with h' | h' <;> nlinarith
  · rintro rfl; norm_num

theorem rq_cntBlk {W Γ : ℕ} (hW8 : 8 ≤ W) (hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W)
    (N k c : ℕ) (hkc : k = 2 * c) (hΓ : 64 + 16 * N + 16 ≤ Γ) (hk2 : k * k + 4 ≤ Γ)
    (dig : ℕ → ℕ) (hdig3 : ∀ p, dig p < 3)
    (S : List ℕ) (hS : ∀ p ∈ S, p < N) (hSN : S.length ≤ N) (hkS : k ≤ S.length)
    (m : Mem) (h17 : m 17 = S.length) (hSt : ∀ j < S.length, m (ad 1 j) = (S.reverse.getD j 0 : ℤ))
    (hDg : ∀ p < N, m (ad 11 p) = dig p) (h9 : m 9 = 1) (h11 : m 11 = k) (h12 : m 12 = c) :
    RQ W cntBlk m (fun m' => (0 < m' 27 ↔
      (S.take k).countP (wOf dig) = c) ∧ Fr CBregs [] m m') (cntCost k) := by
  have hb : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W := hwl
  have hkN : k ≤ N := le_trans hkS hSN
  refine RQ.seq (rq_const (v := 0) (by norm_num) (by simpa using wl_small (c := 0) hW8 (by norm_num)))
    fun m1 ⟨e1, o1⟩ => ?_
  refine RQ.seq (rq_const (v := 0) (by norm_num) (by simpa using wl_small (c := 0) hW8 (by norm_num)))
    fun m2 ⟨e2, o2⟩ => ?_
  refine RQ.seq (rq_add (by norm_num) (by norm_num) (by norm_num) ?_) fun m3 ⟨e3, o3⟩ => ?_
  · apply hb; rw [e2, o2 17 (by norm_num), o1 17 (by norm_num), h17]; simp; omega
  refine RQ.seq (rq_const (v := 0) (by norm_num) (by simpa using wl_small (c := 0) hW8 (by norm_num)))
    fun m4 ⟨e4, o4⟩ => ?_
  refine RQ.seq (rq_add (by norm_num) (by norm_num) (by norm_num) ?_) fun m5 ⟨e5, o5⟩ => ?_
  · apply hb; rw [e4, o4 11 (by norm_num), o3 11 (by norm_num), o2 11 (by norm_num), o1 11 (by norm_num), h11]
    simp; omega
  refine RQ.seq (rq_const (v := 2) (by norm_num) (by simpa using wl_small (c := 2) hW8 (by norm_num)))
    fun m6 ⟨e6, o6⟩ => ?_
  have F6 : Fr CBregs [] m m6 := (only1_fr (by simp [CBregs]) o1).trans ((only1_fr (by simp [CBregs]) o2).trans
    ((only1_fr (by simp [CBregs]) o3).trans ((only1_fr (by simp [CBregs]) o4).trans
    ((only1_fr (by simp [CBregs]) o5).trans (only1_fr (by simp [CBregs]) o6)))))
  have q28 : m6 28 = ((S.length - 0 : ℕ) : ℤ) := by
    rw [o6 28 (by norm_num), o5 28 (by norm_num), o4 28 (by norm_num), e3, e2, o2 17 (by norm_num),
      o1 17 (by norm_num), h17]; simp
  have q29 : m6 29 = (((S.take 0).countP (wOf dig) : ℕ) : ℤ) := by
    rw [o6 29 (by norm_num), o5 29 (by norm_num), o4 29 (by norm_num), o3 29 (by norm_num),
      o2 29 (by norm_num), e1]; simp
  have q31 : m6 31 = k := by
    rw [o6 31 (by norm_num), e5, e4, o4 11 (by norm_num), o3 11 (by norm_num), o2 11 (by norm_num),
      o1 11 (by norm_num), h11]; simp
  have q9 : m6 9 = 1 := by rw [fr_reg' F6 (by norm_num) (by simp [CBregs]), h9]
  have hSt6 : ∀ j < S.length, m6 (ad 1 j) = (S.reverse.getD j 0 : ℤ) := fun j hj => by
    rw [F6.arr (by norm_num) (by simp) _ (by simp [CBregs]), hSt j hj]
  have hDg6 : ∀ p < N, m6 (ad 11 p) = dig p := fun p hp => by
    rw [F6.arr (by norm_num) (by simp) _ (by simp [CBregs]), hDg p hp]
  let Iv : ℕ → Mem → Prop := fun t m' => m' 28 = ((S.length - t : ℕ) : ℤ) ∧
    m' 29 = (((S.take t).countP (wOf dig) : ℕ) : ℤ) ∧ Fr cntRegs [] m6 m'
  refine RQ.seq (RQ.for (I := Iv) (by norm_num) (by norm_num) (by norm_num) k
    (hb _ (by simp; omega)) ?_ ?_ ⟨q28, q29, Fr.refl _ _ _⟩ q31 q9) fun m7 ⟨⟨f28, f29, F7⟩, _, f9⟩ => ?_
  · intro t m' v ⟨a, b, c'⟩
    exact ⟨by rw [Function.update_of_ne (by norm_num)]; exact a,
      by rw [Function.update_of_ne (by norm_num)]; exact b, c'.trans (Fr.upd_reg (by simp [cntRegs]) v)⟩
  · intro t ht m' ⟨a, b, c'⟩ _ h9'
    exact (rq_cntBody hW8 hwl N hΓ dig hdig3 S hS hSN t (by omega) m6 hSt6 hDg6 e6 m' a b c' h9').mono
      (fun m'' ⟨x1, x2, x3, x4, x5⟩ => ⟨⟨x1, x2, x3⟩, x4, x5⟩) le_rfl
  set cnt := (S.take k).countP (wOf dig) with hcnt
  have hcntk : cnt ≤ k := by
    have := List.countP_le_length (p := wOf dig) (l := S.take k)
    simp only [List.length_take] at this; omega
  have g12 : m7 12 = c := by
    rw [fr_reg' F7 (by norm_num) (by simp [cntRegs]), fr_reg' F6 (by norm_num) (by simp [CBregs]), h12]
  refine RQ.seq (rq_sub (by norm_num) (by norm_num) (by norm_num) ?_) fun m8 ⟨e8, o8⟩ => ?_
  · apply hb; rw [f29, g12]; omega
  have g30 : m8 30 = (cnt : ℤ) - c := by rw [e8, f29, g12]
  have hv : ((cnt : ℤ) - c).natAbs ≤ k := by omega
  have hvv : (((cnt : ℤ) - c) * ((cnt : ℤ) - c)).natAbs ≤ k * k := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hv hv
  refine RQ.seq (rq_mul (by norm_num) (by norm_num) (by norm_num) ?_) fun m9 ⟨e9, o9⟩ => ?_
  · apply hb; rw [g30]; omega
  refine RQ.mono (rq_sub (by norm_num) (by norm_num) (by norm_num) ?_) (fun m10 ⟨e10, o10⟩ => ?_) le_rfl
  · apply hb; rw [e9, g30, o9 9 (by norm_num), o8 9 (by norm_num), f9]; omega
  refine ⟨?_, ?_⟩
  · rw [e10, e9, g30, o9 9 (by norm_num), o8 9 (by norm_num), f9, sq_pos_iff]; omega
  · exact F6.trans ((F7.mono (by simp [cntRegs, CBregs]) (List.Subset.refl _)).trans ((only1_fr (by simp [CBregs]) o8).trans
      ((only1_fr (by simp [CBregs]) o9).trans (only1_fr (by simp [CBregs]) o10))))


def DR : Block :=
  I (.sub 28 17 11) ;; I (.add 28 28 9) ;; Block.ite 28 cntBlk (I (.const 27 0)) ;;
    Block.ite 27 (I (.add 6 6 24)) Block.skip ;; I (.add 24 24 24)

def drCost (k : ℕ) : ℕ := 1 + (1 + ((cntCost k + 1) + ((1 + 1) + 1)))


theorem rq_DR {W Γ : ℕ} (hW8 : 8 ≤ W) (hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W)
    (N k c : ℕ) (hkc : k = 2 * c) (hΓ : 64 + 16 * N + 16 ≤ Γ) (hk2 : k * k + 4 ≤ Γ) (hP : 2 ^ N ≤ Γ)
    (dig : ℕ → ℕ) (hdig3 : ∀ p, dig p < 3)
    (S : List ℕ) (hS : ∀ p ∈ S, p < N) (hSN : S.length ≤ N) (i A : ℕ) (hi : i < N) (hA : A < 2 ^ i)
    (m : Mem) (h17 : m 17 = S.length) (hSt : ∀ j < S.length, m (ad 1 j) = (S.reverse.getD j 0 : ℤ))
    (hDg : ∀ p < N, m (ad 11 p) = dig p) (h9 : m 9 = 1) (h11 : m 11 = k) (h12 : m 12 = c)
    (h24 : m 24 = ((2 ^ i : ℕ) : ℤ)) (h6 : m 6 = A) :
    RQ W DR m (fun m' => (0 < m' 27 ↔ topBal k (wOf dig) S = true) ∧
      m' 24 = ((2 ^ (i + 1) : ℕ) : ℤ) ∧
      m' 6 = ((A + if topBal k (wOf dig) S = true then 2 ^ i else 0 : ℕ) : ℤ) ∧
      Fr DRregs [] m m') (drCost k) := by
  have hb : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W := hwl
  have hkk : k ≤ k * k := Nat.le_mul_self k
  have hpi : 2 ^ (i + 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hi
  have hpi' : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
  refine RQ.seq (rq_sub (by norm_num) (by norm_num) (by norm_num) ?_) fun m1 ⟨e1, o1⟩ => ?_
  · apply hb; rw [h17, h11]; omega
  refine RQ.seq (rq_add (by norm_num) (by norm_num) (by norm_num) ?_) fun m2 ⟨e2, o2⟩ => ?_
  · apply hb; rw [e1, h17, h11, o1 9 (by norm_num), h9]; omega
  have F2 : Fr [28] [] m m2 := (only1_fr (by simp) o1).trans (only1_fr (by simp) o2)
  have r : ∀ a, a < 64 → a ≠ 28 → m2 a = m a := fun a ha hn => fr_reg' F2 ha (by simpa using hn)
  have g28 : m2 28 = (S.length : ℤ) - k + 1 := by rw [e2, e1, h17, h11, o1 9 (by norm_num), h9]
  set tb := topBal k (wOf dig) S with htb
  refine RQ.seq (Q₁ := fun m' => (0 < m' 27 ↔ tb = true) ∧ Fr CBregs [] m2 m')
    (RQ.ite (T := cntCost k) (by norm_num) (fun hpos => ?_) (fun hneg => ?_)) fun m3 ⟨t3, F3⟩ => ?_
  · have hkS : k ≤ S.length := by omega
    refine (rq_cntBlk hW8 hwl N k c hkc hΓ hk2 dig hdig3 S hS hSN hkS m2 (by rw [r 17 (by norm_num)
      (by norm_num), h17]) (fun j hj => by rw [F2.arr (by norm_num) (by simp) _ (by simp), hSt j hj])
      (fun p hp => by rw [F2.arr (by norm_num) (by simp) _ (by simp), hDg p hp])
      (by rw [r 9 (by norm_num) (by norm_num), h9]) (by rw [r 11 (by norm_num) (by norm_num), h11])
      (by rw [r 12 (by norm_num) (by norm_num), h12])).mono (fun m' ⟨a, b⟩ => ⟨?_, b⟩) le_rfl
    rw [a, htb, topBal]; simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro h; exact ⟨hkS, by rw [h]; omega⟩
    · intro ⟨_, h⟩; rw [h]; omega
  · refine (rq_const (v := 0) (by norm_num) (by simpa using wl_small (c := 0) hW8 (by norm_num))).mono
      (fun m' ⟨a, b⟩ => ⟨?_, only1_fr (by simp [CBregs]) b⟩) (by unfold cntCost; omega)
    rw [a, htb, topBal]; simp only [lt_self_iff_false, false_iff, Bool.and_eq_true, decide_eq_true_eq,
      not_and]
    intro h; omega
  have g6 : m3 6 = A := by rw [fr_reg' F3 (by norm_num) (by simp [CBregs]), r 6 (by norm_num) (by norm_num), h6]
  have g24 : m3 24 = ((2 ^ i : ℕ) : ℤ) := by
    rw [fr_reg' F3 (by norm_num) (by simp [CBregs]), r 24 (by norm_num) (by norm_num), h24]
  refine RQ.seq (Q₁ := fun m' => m' 6 = ((A + if tb = true then 2 ^ i else 0 : ℕ) : ℤ) ∧
      m' 24 = ((2 ^ i : ℕ) : ℤ) ∧ (0 < m' 27 ↔ tb = true) ∧ Fr [6] [] m3 m')
    (RQ.ite (T := 1) (by norm_num) (fun hpos => ?_) (fun hneg => ?_)) fun m4 ⟨t6, t24, t27, F4⟩ => ?_
  · have htb' : tb = true := t3.mp hpos
    refine (rq_add (by norm_num) (by norm_num) (by norm_num) ?_).mono
      (fun m' ⟨a, b⟩ => ⟨?_, by rw [b 24 (by norm_num), g24], by rw [b 27 (by norm_num)]; exact t3,
        only1_fr (by simp) b⟩) le_rfl
    · apply hb; rw [g6, g24, ← Nat.cast_add, Int.natAbs_natCast]; omega
    · rw [a, g6, g24, if_pos htb']; push_cast; ring
  · have htb' : ¬ tb = true := fun h => absurd (t3.mpr h) (by omega)
    refine RQ.skip ⟨by rw [g6, if_neg htb']; simp, g24, t3, Fr.refl _ _ _⟩ 1
  refine RQ.mono (rq_add (by norm_num) (by norm_num) (by norm_num) ?_) (fun m5 ⟨e5, o5⟩ => ?_) le_rfl
  · apply hb; rw [t24, ← Nat.cast_add, Int.natAbs_natCast]; omega
  refine ⟨by rw [o5 27 (by norm_num)]; exact t27, by rw [e5, t24, hpi']; push_cast; ring,
    by rw [o5 6 (by norm_num), t6], ?_⟩
  exact (F2.mono (by simp [DRregs]) (List.Subset.refl _)).trans ((F3.mono (by simp [CBregs, DRregs])
    (List.Subset.refl _)).trans ((F4.mono (by simp [DRregs]) (List.Subset.refl _)).trans
    (only1_fr (by simp [DRregs]) o5)))


def accR (R : ℕ → Bool) (i : ℕ) : ℕ := ∑ j ∈ Finset.range i, if R j then 2 ^ j else 0

theorem accR_lt (R : ℕ → Bool) : ∀ i, accR R i < 2 ^ i
  | 0 => by simp [accR]
  | i + 1 => by
    have := accR_lt R i
    unfold accR at *
    rw [Finset.sum_range_succ, pow_succ]
    split_ifs <;> omega

open SubsetSumPartialMatch.SubsetSum.BalanceStack (removals runQ_eq_runWith) in
theorem rq_perSR {W Γ : ℕ} (hW8 : 8 ≤ W) (hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W)
    (k c β B N d D Lmax : ℕ) (hkc : k = 2 * c) (rowOf : ℕ → List (ℕ × ℤ)) (dig : ℕ → ℕ)
    (hdig3 : ∀ p, dig p < 3) (hΓ : 64 + 16 * N + 16 ≤ Γ) (hk2 : k * k + 4 ≤ Γ) (hP : 2 ^ N ≤ Γ)
    (hβ : 1 ≤ β) (hB : 1 ≤ B) (hkd : k * d ≤ N) (hN : 16 * N + 300 ≤ Γ) (hβk : β ^ k ≤ Γ)
    (hk : k ≤ Γ) (hdig : ∀ p, dig p < β) (hDl : ∀ c, (rowOf c).length ≤ D)
    (hL : ∀ b ≤ d, (prodL (fun b => rowOf (codeOf k β (posOf k (removals k (wOf dig)) N) dig b)) B b).length
      ≤ Lmax)
    (hb1 : 16 * (Lmax + Lmax + D + β ^ k * B) + 300 ≤ Γ) (hdW : d ≤ Γ)
    (hb2 : ∀ b < d, B ^ (b + 1) ≤ Γ ∧
      ∀ p ∈ prodL (fun b => rowOf (codeOf k β (posOf k (removals k (wOf dig)) N) dig b)) B b,
      ∀ q ∈ rowOf (codeOf k β (posOf k (removals k (wOf dig)) N) dig b),
        ((q.1 : ℤ) * ((B ^ b : ℕ) : ℤ)).natAbs ≤ Γ ∧ (p.1 + (q.1 : ℤ) * ((B ^ b : ℕ) : ℤ)).natAbs ≤ Γ ∧
        (p.2 * q.2).natAbs ≤ Γ)
    (Md : ℕ) (O : List ℤ) (hMx : Md * 2 ^ N ≤ Γ) (hbO : 16 * (O.length + 2 * Lmax) + 300 ≤ Γ)
    (hq : ∀ x < 2 ^ N,
      ∀ p ∈ prodL (fun b => rowOf (codeOf k β (posOf k (removals k (wOf dig)) N) dig b)) B d,
      (p.1 + ((Md * x : ℕ) : ℤ)).natAbs ≤ Γ)
    (m : Mem) (h1 : m 1 = N) (h4 : m 4 = d) (h5 : m 5 = Md) (h9 : m 9 = 1) (h11 : m 11 = k)
    (h12 : m 12 = c) (h13 : m 13 = β) (h15 : m 15 = B) (hDg : ∀ p < N, m (ad 11 p) = dig p)
    (hT : ∀ c < β ^ k, m (ad 5 c) = (rowOf c).length ∧ RowRep m (c * B) (rowOf c))
    (hO : OutRep m O) (h24 : m 24 = 1) (h6 : m 6 = 0) :
    RQ W (perS k DR) m (fun m' => OutRep m' (O ++ outW ((Md * accR (removals k (wOf dig)) N : ℕ) : ℤ)
      (prodL (fun b => rowOf (codeOf k β (posOf k (removals k (wOf dig)) N) dig b)) B d)) ∧
      Fr (stRegs ++ DRregs ++ [18, 23] ++ prodRegs ++ appRegs) [1, 2, 6, 7, 8, 9, 10] m m' ∧ m' 9 = 1)
      (perCost k (drCost k) N d D Lmax) := by
  set R := removals k (wOf dig) with hR
  let J : ℕ → Mem → Prop := fun i m => m 24 = ((2 ^ i : ℕ) : ℤ) ∧ m 6 = accR R i ∧ m 11 = k ∧
    m 12 = c ∧ ∀ p < N, m (ad 11 p) = dig p
  have hJs : ∀ i m m', J i m → Fr stRegs [1, 2] m m' → J i m' := fun i m m' ⟨a, b, c', d', e⟩ hF =>
    ⟨by rw [fr_reg' hF (by norm_num) (by simp [stRegs]), a],
     by rw [fr_reg' hF (by norm_num) (by simp [stRegs]), b],
     by rw [fr_reg' hF (by norm_num) (by simp [stRegs]), c'],
     by rw [fr_reg' hF (by norm_num) (by simp [stRegs]), d'],
     fun p hp => by rw [fr_arr' hF (by norm_num) (by simp) (by simp) (by simp [stRegs]), e p hp]⟩
  have hmx : accR R N < 2 ^ N := accR_lt R N
  refine rq_perS hW8 hwl k β B N d D Lmax rowOf dig R DR (drCost k) DRregs (by decide) J
    (fun i => J (i + 1)) hJs (fun i => hJs (i + 1)) ?_ (accR R N) Md (fun m h => h.2.1)
    hβ hB hkd hN hβk hk hdig hDl hL hb1 hdW hb2 O
    (le_trans (Nat.mul_le_mul_left _ hmx.le) hMx) hbO (hq _ hmx) m
    h1 h4 h5 h9 h11 h13 h15 hDg hT hO ⟨by simpa using h24, by simp [h6, accR], h11, h12, hDg⟩
  intro i hi m' h16 h9' hSt ⟨a, b, c', d', e⟩
  have hlen := (runWith_len k R i).1
  have hlt := (runWith_len k R i).2
  have hS : ∀ p ∈ i :: (runWith k R i).stack, p < N := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hi
    · have := hlt p (List.mem_append_left _ hp); omega
  have hRi : R i = topBal k (wOf dig) (i :: (runWith k R i).stack) := by
    rw [hR, removals, runQ_eq_runWith]
  refine (rq_DR hW8 hwl N k c hkc hΓ hk2 hP dig hdig3 (i :: (runWith k R i).stack) hS
    (by simp; omega) i (accR R i) hi (accR_lt R i) m' hSt.1 hSt.2.1 e h9' c' d' a b).mono
    (fun m'' ⟨x1, x2, x3, x4⟩ => ⟨by rw [hRi]; exact x1, ⟨x2, ?_, ?_, ?_, ?_⟩, x4⟩) le_rfl
  · rw [x3]; simp only [accR, Finset.sum_range_succ, ← hRi]
  · rw [fr_reg' x4 (by norm_num) (by simp [DRregs]), c']
  · rw [fr_reg' x4 (by norm_num) (by simp [DRregs]), d']
  · intro p hp; rw [x4.arr (by norm_num) (by simp) _ (by simp [DRregs]), e p hp]

end SubsetSumPartialMatch.SubsetSum.C32


/-!
# C32 part Q: setup blocks (powers, digit array, constant tables)
-/

namespace SubsetSumPartialMatch.SubsetSum.C32
open SubsetSumPartialMatch.SubsetSum

/-- `r := (reg bs)^(reg cn)` by repeated multiplication. -/
def powB (r bs cn : ℕ) : Block :=
  I (.const r 1) ;; I (.const 19 0) ;; I (.add 19 19 cn) ;; forLoop 19 9 (I (.mul r r bs))

def powCost (e : ℕ) : ℕ := 1 + (1 + (1 + (e * (1 + 3) + 1)))

theorem rq_powB {W Γ : ℕ} (hW8 : 8 ≤ W) (hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W)
    (r bs cn : ℕ) (hr : r < 64) (hbs : bs < 64) (hcn : cn < 64) (hr19 : r ≠ 19) (hr9 : r ≠ 9)
    (hbsr : bs ≠ r) (hbs19 : bs ≠ 19) (hcnr : cn ≠ r) (hcn19 : cn ≠ 19)
    (b e : ℕ) (hb : 1 ≤ b) (hΓ : b ^ e ≤ Γ) (he : e ≤ Γ) (m : Mem) (h1 : m bs = b) (h2 : m cn = e)
    (h9 : m 9 = 1) :
    RQ W (powB r bs cn) m (fun m' => m' r = ((b ^ e : ℕ) : ℤ) ∧ Fr [r, 19] [] m m' ∧ m' 9 = 1)
      (powCost e) := by
  refine RQ.seq (rq_const (v := 1) hr (by simpa using wl_small (c := 1) hW8 (by norm_num)))
    fun m1 ⟨e1, o1⟩ => ?_
  refine RQ.seq (rq_const (v := 0) (by norm_num) (by simpa using wl_small (c := 0) hW8 (by norm_num)))
    fun m2 ⟨e2, o2⟩ => ?_
  refine RQ.seq (rq_add (by norm_num) (by norm_num) hcn ?_) fun m3 ⟨e3, o3⟩ => ?_
  · apply hwl; rw [e2, o2 cn hcn19, o1 cn hcnr, h2]; simpa using he
  have F3 : Fr [r, 19] [] m m3 :=
    (only1_fr (by simp) o1).trans ((only1_fr (by simp) o2).trans (only1_fr (by simp) o3))
  have g19 : m3 19 = e := by rw [e3, e2, o2 cn hcn19, o1 cn hcnr, h2]; simp
  have gr : m3 r = 1 := by rw [o3 r hr19, o2 r hr19, e1]
  have g9 : m3 9 = 1 := by rw [fr_reg' F3 (by norm_num) (by simp; omega), h9]
  have gb : m3 bs = b := by rw [fr_reg' F3 hbs (by simp; omega), h1]
  refine RQ.mono (RQ.for (I := fun t m' => m' r = ((b ^ t : ℕ) : ℤ) ∧ Fr [r, 19] [] m3 m')
    (by norm_num) (by norm_num) (by norm_num) e (hwl _ (by simpa using he)) ?_ ?_
    ⟨by simpa using gr, Fr.refl _ _ _⟩ g19 g9) (fun m' ⟨⟨a, b'⟩, _, c'⟩ => ⟨a, F3.trans b', c'⟩) le_rfl
  · intro t m' v ⟨a, b'⟩
    exact ⟨by rw [Function.update_of_ne hr19]; exact a, b'.trans (Fr.upd_reg (by simp) v)⟩
  · intro t ht m' ⟨a, b'⟩ _ h9'
    have gb' : m' bs = b := by rw [fr_reg' b' hbs (by simp; omega), gb]
    have hpt : b ^ (t + 1) ≤ b ^ e := Nat.pow_le_pow_right hb ht
    refine (rq_mul hr hr hbs ?_).mono (fun m'' ⟨x1, x2⟩ => ⟨⟨?_, b'.trans (only1_fr (by simp) x2)⟩,
      x2 19 (Ne.symm hr19), by rw [x2 9 (Ne.symm hr9), h9']⟩) le_rfl
    · apply hwl; rw [a, gb', ← Nat.cast_mul, Int.natAbs_natCast, ← pow_succ]; omega
    · rw [x1, a, gb', pow_succ]; push_cast; ring

/-- Digit array: `DIG[p] = IN[p+1]` for `p < n`, `0` for `n ≤ p < n+h`, `e2` beyond. -/
def digBody (e2 : ℤ) : Block :=
  I (.sub 22 2 21) ;;
    Block.ite 22 (I (.add 23 21 9) ;; Block.straight (rd 25 0 23))
      (I (.const 25 e2) ;; I (.add 22 2 3) ;; I (.sub 22 22 21) ;; Block.ite 22 (I (.const 25 0)) Block.skip) ;;
    Block.straight (wr 11 21 25) ;; I (.add 21 21 9)

def digB (e2 : ℤ) : Block :=
  I (.const 21 0) ;; I (.const 19 0) ;; I (.add 19 19 1) ;; forLoop 19 9 (digBody e2)

def digCost (N : ℕ) : ℕ := 1 + (1 + (1 + (N * ((1 + ((1 + 5) + 1 + (5 + 1))) + 3) + 1)))

def digRegs : List ℕ := [19, 21, 22, 23, 25, 62, 63]

def digF (n h : ℕ) (e2 : ℤ) (inp : ℕ → ℤ) (p : ℕ) : ℤ :=
  if p < n then inp (p + 1) else if p < n + h then 0 else e2

theorem rq_digB {W Γ : ℕ} (hW8 : 8 ≤ W) (hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W)
    (e2 : ℤ) (he2 : e2.natAbs ≤ 2) (n h N : ℕ) (hΓ : 64 + 16 * (N + n + h + 2) ≤ Γ)
    (inp : ℕ → ℤ)
    (m : Mem) (h1 : m 1 = N) (h2 : m 2 = n) (h3 : m 3 = h) (h9 : m 9 = 1)
    (hIn : ∀ p, p < n → m (ad 0 (p + 1)) = inp (p + 1)) :
    RQ W (digB e2) m (fun m' => (∀ p < N, m' (ad 11 p) = digF n h e2 inp p) ∧ Fr digRegs [11] m m' ∧
      m' 9 = 1) (digCost N) := by
  have hb : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W := hwl
  refine RQ.seq (rq_const (v := 0) (by norm_num) (by simpa using wl_small (c := 0) hW8 (by norm_num)))
    fun m1 ⟨e1, o1⟩ => ?_
  refine RQ.seq (rq_const (v := 0) (by norm_num) (by simpa using wl_small (c := 0) hW8 (by norm_num)))
    fun m2 ⟨e2', o2⟩ => ?_
  refine RQ.seq (rq_add (by norm_num) (by norm_num) (by norm_num) ?_) fun m3 ⟨e3, o3⟩ => ?_
  · apply hb; rw [e2', o2 1 (by norm_num), o1 1 (by norm_num), h1]; simp; omega
  have F3 : Fr digRegs [11] m m3 := (only1_fr (by simp [digRegs]) o1).trans
    ((only1_fr (by simp [digRegs]) o2).trans (only1_fr (by simp [digRegs]) o3))
  have g19 : m3 19 = N := by rw [e3, e2', o2 1 (by norm_num), o1 1 (by norm_num), h1]; simp
  have g21 : m3 21 = ((0 : ℕ) : ℤ) := by rw [o3 21 (by norm_num), o2 21 (by norm_num), e1]; simp
  have g9 : m3 9 = 1 := by rw [fr_reg' F3 (by norm_num) (by simp [digRegs]), h9]
  refine RQ.mono (RQ.for (I := fun t m' => m' 21 = ((t : ℕ) : ℤ) ∧ (∀ p < t, m' (ad 11 p) = digF n h e2 inp p) ∧
      Fr digRegs [11] m m') (by norm_num) (by norm_num) (by norm_num) N (hb _ (by simp; omega)) ?_ ?_
    ⟨g21, fun p hp => absurd hp (by omega), F3⟩ g19 g9) (fun m' ⟨⟨_, a, b'⟩, _, c'⟩ => ⟨a, b', c'⟩) le_rfl
  · intro t m' v ⟨a, b', c'⟩
    refine ⟨by rw [Function.update_of_ne (by norm_num)]; exact a, fun p hp => ?_,
      c'.trans (Fr.upd_reg (by simp [digRegs]) v)⟩
    rw [Function.update_of_ne (ad_ne_reg (by norm_num))]; exact b' p hp
  intro t ht m' ⟨a21, aD, aF⟩ _ h9'
  have r : ∀ x, x < 64 → x ∉ digRegs → m' x = m x := fun x hx hn => fr_reg' aF hx hn
  have q2 : m' 2 = n := by rw [r 2 (by norm_num) (by simp [digRegs]), h2]
  have q3 : m' 3 = h := by rw [r 3 (by norm_num) (by simp [digRegs]), h3]
  refine RQ.seq (rq_sub (by norm_num) (by norm_num) (by norm_num) ?_) fun m1 ⟨e1, o1⟩ => ?_
  · apply hb; rw [q2, a21]; omega
  have k21 : m1 21 = t := by rw [o1 21 (by norm_num), a21]
  have k9 : m1 9 = 1 := by rw [o1 9 (by norm_num), h9']
  -- value of the digit, in register 25
  refine RQ.seq' (T₂ := 5 + 1) (Q₁ := fun m2 => m2 25 = digF n h e2 inp t ∧ Fr [22, 23, 25, 62, 63] [] m1 m2)
    (RQ.ite (r := 22) (T := 1 + 5) (by norm_num) (fun hpos => ?_) (fun hneg => ?_))
    (fun m2 ⟨d25, F2⟩ => ?_) (by norm_num)
  · have htn : t < n := by rw [e1, q2, a21] at hpos; omega
    refine RQ.seq (rq_add (by norm_num) (by norm_num) (by norm_num) ?_) fun m5 ⟨e5, o5⟩ => ?_
    · apply hb; rw [k21, k9]; omega
    have k23 : m5 23 = ((t + 1 : ℕ) : ℤ) := by rw [e5, k21, k9]; push_cast; ring
    refine RQ.mono (rq_rd (by norm_num) (by norm_num) (by norm_num) hW8 k23 (hb _ ?_))
      (fun m6 ⟨e6, o6⟩ => ⟨?_, (only1_fr (by simp) o5).trans
        (only3_fr_reg (by simp) (by simp) (by simp) o6)⟩) (by omega)
    · simp; unfold ad; omega
    · rw [e6, o5 _ (ad_ne_reg (by norm_num)), o1 _ (ad_ne_reg (by norm_num)),
        fr_arr' aF (by norm_num) (by simp) (by simp) (by simp [digRegs]), hIn t htn, digF, if_pos htn]
  · have htn : ¬ t < n := by rw [e1, q2, a21] at hneg; omega
    refine RQ.seq' (T₂ := 4) (rq_const (v := e2) (by norm_num) (hb _ (by omega))) (fun m5 ⟨e5, o5⟩ => ?_)
      (by norm_num)
    refine RQ.seq' (T₂ := 3) (rq_add (d := 22) (a := 2) (b := 3) (by norm_num) (by norm_num) (by norm_num) ?_)
      (fun m6 ⟨e6, o6⟩ => ?_) (by norm_num)
    · apply hb; rw [o5 2 (by norm_num), o5 3 (by norm_num), o1 2 (by norm_num), o1 3 (by norm_num),
        q2, q3]; omega
    refine RQ.seq' (T₂ := 2) (rq_sub (d := 22) (a := 22) (b := 21) (by norm_num) (by norm_num) (by norm_num) ?_)
      (fun m7 ⟨e7, o7⟩ => ?_) (by norm_num)
    · apply hb; rw [e6, o6 21 (by norm_num), o5 2 (by norm_num), o5 3 (by norm_num), o5 21 (by norm_num),
        o1 2 (by norm_num), o1 3 (by norm_num), k21, q2, q3]; omega
    have g22 : m7 22 = (n : ℤ) + h - t := by
      rw [e7, e6, o6 21 (by norm_num), o5 2 (by norm_num), o5 3 (by norm_num), o5 21 (by norm_num),
        o1 2 (by norm_num), o1 3 (by norm_num), k21, q2, q3]
    have F7 : Fr [22, 23, 25, 62, 63] [] m1 m7 := (only1_fr (by simp) o5).trans
      ((only1_fr (by simp) o6).trans (only1_fr (by simp) o7))
    refine RQ.mono (RQ.ite (r := 22) (T := 1) (by norm_num) (fun hp => ?_) (fun hn => ?_)) (fun m' h' => h')
      (by norm_num)
    · refine (rq_const (v := 0) (by norm_num) (by simpa using wl_small (c := 0) hW8 (by norm_num))).mono
        (fun m8 ⟨e8, o8⟩ => ⟨?_, F7.trans (only1_fr (by simp) o8)⟩) le_rfl
      rw [g22] at hp; rw [e8, digF, if_neg htn, if_pos (by omega)]
    · refine RQ.skip ⟨?_, F7⟩ 1
      rw [g22] at hn; rw [o7 25 (by norm_num), o6 25 (by norm_num), e5, digF, if_neg htn, if_neg (by omega)]
  have k21' : m2 21 = t := by rw [fr_reg' F2 (by norm_num) (by simp), k21]
  refine RQ.seq (rq_wr (by norm_num) (by norm_num) (by norm_num) hW8 k21' (hb _ ?_)) fun m3 ⟨e3', o3'⟩ => ?_
  · simp; unfold ad; omega
  have k21'' : m3 21 = t := by rw [o3' 21 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), k21']
  have k9' : m3 9 = 1 := by
    rw [o3' 9 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), fr_reg' F2 (by norm_num) (by simp), k9]
  refine RQ.mono (rq_add (by norm_num) (by norm_num) (by norm_num) ?_) (fun m4 ⟨e4, o4⟩ => ?_) le_rfl
  · apply hb; rw [k21'', k9']; omega
  have F4 : Fr digRegs [11] m' m4 := (only1_fr (by simp [digRegs]) o1).trans ((F2.mono
    (by simp [digRegs]) (by simp)).trans ((only3_fr_arr (by simp) (by simp [digRegs]) (by simp [digRegs]) o3').trans
    (only1_fr (by simp [digRegs]) o4)))
  refine ⟨⟨by rw [e4, k21'', k9']; push_cast; ring, fun p hp => ?_, aF.trans F4⟩, ?_, ?_⟩
  · rw [o4 _ (ad_ne_reg (by norm_num))]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | rfl
    · rw [o3' _ (ad_ne_ad (by norm_num) (by norm_num) (Or.inr (by omega))) (ad_ne_reg (by norm_num))
        (ad_ne_reg (by norm_num)), F2.arr (by norm_num) (by simp) _ (by simp),
        o1 _ (ad_ne_reg (by norm_num)), aD p hp]
    · rw [e3', d25]
  · rw [o4 19 (by norm_num), o3' 19 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num),
      fr_reg' F2 (by norm_num) (by simp), o1 19 (by norm_num)]
  · rw [o4 9 (by norm_num)]; exact k9'


/-! ## Constant tables -/

def cellB (e : ℕ × ℕ × ℤ) : Block :=
  I (.const 21 (e.2.1 : ℤ)) ;; I (.const 22 e.2.2) ;; Block.straight (wr e.1 21 22)

def tblB : List (ℕ × ℕ × ℤ) → Block
  | [] => Block.skip
  | e :: l => cellB e ;; tblB l

theorem rq_tblB {W Γ : ℕ} (hW8 : 8 ≤ W) (hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W)
    (F : ℕ → ℕ → ℤ) : ∀ (l : List (ℕ × ℕ × ℤ)), (∀ e ∈ l, e.2.2 = F e.1 e.2.1 ∧ e.1 < 16 ∧
      ad e.1 e.2.1 ≤ Γ ∧ e.2.2.natAbs ≤ Γ) → ∀ m : Mem,
    RQ W (tblB l) m (fun m' => (∀ e ∈ l, m' (ad e.1 e.2.1) = F e.1 e.2.1) ∧
      ∀ a, a ≠ 21 → a ≠ 22 → a ≠ 62 → a ≠ 63 → (∀ e ∈ l, a ≠ ad e.1 e.2.1) → m' a = m a) (l.length * 7)
  | [], _, m => RQ.skip ⟨fun e he => absurd he (by simp), fun _ _ _ _ _ _ => rfl⟩ _
  | e :: l, hl, m => by
    obtain ⟨hF, hj, hA, hv⟩ := hl e (by simp)
    have hi : e.2.1 ≤ Γ := by have : e.2.1 ≤ ad e.1 e.2.1 := by unfold ad; omega
                              omega
    refine RQ.seq' (T₁ := 1 + (1 + 5)) (T₂ := l.length * 7) (Q₁ := fun m1 => m1 (ad e.1 e.2.1) = F e.1 e.2.1 ∧
      ∀ a, a ≠ 21 → a ≠ 22 → a ≠ 62 → a ≠ 63 → a ≠ ad e.1 e.2.1 → m1 a = m a) ?_
      (fun m1 ⟨a1, b1⟩ => (rq_tblB hW8 hwl F l (fun e' he' => hl e' (by simp [he'])) m1).mono
        (fun m' ⟨c1, d1⟩ => ⟨?_, ?_⟩) le_rfl) (by rw [List.length_cons, Nat.succ_mul]; omega)
    · unfold cellB
      refine RQ.seq (rq_const (d := 21) (by norm_num) (hwl _ (by simpa using hi))) fun m2 ⟨e2, o2⟩ => ?_
      refine RQ.seq (rq_const (d := 22) (by norm_num) (hwl _ hv)) fun m3 ⟨e3, o3⟩ => ?_
      have g21 : m3 21 = ((e.2.1 : ℕ) : ℤ) := by rw [o3 21 (by norm_num), e2]
      refine RQ.mono (rq_wr (by norm_num) (by norm_num) hj hW8 g21 (hwl _ (by simpa using hA)))
        (fun m4 ⟨e4, o4⟩ => ⟨by rw [e4, e3, hF], fun a h21 h22 h62 h63 ha => ?_⟩)
        (by norm_num)
      rw [o4 a ha h62 h63, o3 a h22, o2 a h21]
    · intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · by_cases hin : ∃ e'' ∈ l, ad e'.1 e'.2.1 = ad e''.1 e''.2.1
        · obtain ⟨e'', he'', hq⟩ := hin
          obtain ⟨h1, h2⟩ := (ad_inj hj (hl e'' (by simp [he''])).2.1).mp hq
          rw [hq, c1 e'' he'', h1, h2]
        · push Not at hin
          have hne : ∀ x ∈ [21, 22, 62, 63], ad e'.1 e'.2.1 ≠ x := fun x hx => ad_ne_reg (by simp at hx; omega)
          rw [d1 _ (hne 21 (by simp)) (hne 22 (by simp)) (hne 62 (by simp)) (hne 63 (by simp)) hin, a1]
      · exact c1 e' he'
    · intro a h21 h22 h62 h63 ha
      rw [d1 a h21 h22 h62 h63 (fun e' he' => ha e' (by simp [he'])), b1 a h21 h22 h62 h63 (ha e (by simp))]


def tblCells (M B : ℕ) (rowOf : ℕ → List (ℕ × ℤ)) : List (ℕ × ℕ × ℤ) :=
  (List.range M).flatMap fun c => (5, c, ((rowOf c).length : ℤ)) ::
    (List.range (rowOf c).length).flatMap fun v =>
      [(3, c * B + v, (((rowOf c).getD v (0, 0)).1 : ℤ)), (4, c * B + v, ((rowOf c).getD v (0, 0)).2)]

def tblF (B : ℕ) (rowOf : ℕ → List (ℕ × ℤ)) (j i : ℕ) : ℤ :=
  if j = 5 then ((rowOf i).length : ℤ) else if j = 3 then (((rowOf (i / B)).getD (i % B) (0, 0)).1 : ℤ)
  else ((rowOf (i / B)).getD (i % B) (0, 0)).2

theorem mem_tblCells {M B : ℕ} {rowOf : ℕ → List (ℕ × ℤ)} {e : ℕ × ℕ × ℤ} (he : e ∈ tblCells M B rowOf) :
    ∃ c < M, (e = (5, c, ((rowOf c).length : ℤ))) ∨ ∃ v < (rowOf c).length,
      e = (3, c * B + v, (((rowOf c).getD v (0, 0)).1 : ℤ)) ∨ e = (4, c * B + v, ((rowOf c).getD v (0, 0)).2) := by
  simp only [tblCells, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at he
  obtain ⟨c, hc, h⟩ := he
  refine ⟨c, hc, ?_⟩
  rcases h with h | ⟨v, hv, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨v, hv, h⟩

def tblCost (M B : ℕ) (rowOf : ℕ → List (ℕ × ℤ)) : ℕ := (tblCells M B rowOf).length * 7

theorem rq_tables {W Γ : ℕ} (hW8 : 8 ≤ W) (hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W)
    (M B : ℕ) (rowOf : ℕ → List (ℕ × ℤ)) (hB : ∀ c, (rowOf c).length < B)
    (hΓ : 64 + 16 * (M * B) + 16 ≤ Γ) (hq : ∀ c, ∀ q ∈ rowOf c, q.1 ≤ Γ ∧ q.2.natAbs ≤ Γ) (m : Mem) :
    RQ W (tblB (tblCells M B rowOf)) m (fun m' =>
      (∀ c < M, m' (ad 5 c) = (rowOf c).length ∧ RowRep m' (c * B) (rowOf c)) ∧
      Fr [21, 22, 62, 63] [3, 4, 5] m m') (tblCost M B rowOf) := by
  have hcell : ∀ e ∈ tblCells M B rowOf, e.2.2 = tblF B rowOf e.1 e.2.1 ∧ e.1 < 16 ∧
      ad e.1 e.2.1 ≤ Γ ∧ e.2.2.natAbs ≤ Γ := by
    intro e he
    obtain ⟨c, hc, h | ⟨v, hv, h | h⟩⟩ := mem_tblCells he
    · have : c ≤ M * B := le_trans hc.le (Nat.le_mul_of_pos_right _ (by have := hB 0; omega))
      have := hB c
      have : B ≤ M * B := Nat.le_mul_of_pos_left _ (by omega)
      subst h; dsimp only; refine ⟨by simp [tblF], by norm_num, by unfold ad; omega, by simp; omega⟩
    · have hcv : c * B + v < M * B := by
        have := hB c
        calc c * B + v < c * B + B := by omega
          _ = (c + 1) * B := by ring
          _ ≤ M * B := Nat.mul_le_mul_right _ hc
      have hmem := hq c ((rowOf c).getD v (0, 0)) (by rw [List.getD_eq_getElem _ _ hv]; exact List.getElem_mem hv)
      have hdiv : (c * B + v) / B = c := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by have := hB c; omega), Nat.div_eq_of_lt (by have := hB c; omega)]
        simp
      have hmod : (c * B + v) % B = v := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := hB c; omega)]
      subst h; dsimp only; refine ⟨by simp [tblF, hdiv, hmod], by norm_num, by unfold ad; omega, by simpa using hmem.1⟩
    · have hcv : c * B + v < M * B := by
        have := hB c
        calc c * B + v < c * B + B := by omega
          _ = (c + 1) * B := by ring
          _ ≤ M * B := Nat.mul_le_mul_right _ hc
      have hmem := hq c ((rowOf c).getD v (0, 0)) (by rw [List.getD_eq_getElem _ _ hv]; exact List.getElem_mem hv)
      have hdiv : (c * B + v) / B = c := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by have := hB c; omega), Nat.div_eq_of_lt (by have := hB c; omega)]
        simp
      have hmod : (c * B + v) % B = v := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := hB c; omega)]
      subst h; dsimp only; refine ⟨by simp [tblF, hdiv, hmod], by norm_num, by unfold ad; omega, hmem.2⟩
  refine (rq_tblB hW8 hwl (tblF B rowOf) _ hcell m).mono (fun m' ⟨a, b⟩ => ⟨fun c hc => ?_, ?_⟩) le_rfl
  · have hmem : ∀ e, e ∈ tblCells M B rowOf ↔ _ := fun e => Iff.rfl
    have h5 : (5, c, ((rowOf c).length : ℤ)) ∈ tblCells M B rowOf := by
      simp only [tblCells, List.mem_flatMap, List.mem_range]
      exact ⟨c, hc, by simp⟩
    refine ⟨by rw [a _ h5]; simp [tblF], fun v hv => ?_⟩
    have h3 : (3, c * B + v, (((rowOf c).getD v (0, 0)).1 : ℤ)) ∈ tblCells M B rowOf := by
      simp only [tblCells, List.mem_flatMap, List.mem_range]
      exact ⟨c, hc, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, by simp⟩)⟩
    have h4 : (4, c * B + v, ((rowOf c).getD v (0, 0)).2) ∈ tblCells M B rowOf := by
      simp only [tblCells, List.mem_flatMap, List.mem_range]
      exact ⟨c, hc, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, by simp⟩)⟩
    have hdiv : (c * B + v) / B = c := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by have := hB c; omega), Nat.div_eq_of_lt (by have := hB c; omega)]
      simp
    have hmod : (c * B + v) % B = v := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := hB c; omega)]
    exact ⟨by rw [a _ h3]; simp [tblF, hdiv, hmod], by rw [a _ h4]; simp [tblF, hdiv, hmod]⟩
  · intro x hx hj
    refine b x (fun h => hx (by simp [h])) (fun h => hx (by simp [h])) (fun h => hx (by simp [h]))
      (fun h => hx (by simp [h])) fun e he => ?_
    obtain ⟨c, _, h | ⟨v, _, h | h⟩⟩ := mem_tblCells he <;> subst h <;> exact hj _ (by simp) _

end SubsetSumPartialMatch.SubsetSum.C32


