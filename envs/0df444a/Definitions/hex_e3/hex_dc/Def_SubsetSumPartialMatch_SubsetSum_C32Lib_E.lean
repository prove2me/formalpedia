-- Prove2me | Definitions.hex_e3.hex_dc.Def_SubsetSumPartialMatch_SubsetSum_C32Lib_E
-- name    : SubsetSumPartialMatch_SubsetSum_C32Lib_E
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T23:46:27.044862+00:00
-- url     : https://prove2.me/theorems/e3dc718b-08ee-4009-94fe-41209f3c7e9b
-- title:
--   C32 library E: correctness of the produced edge lists and natural-number cost bounds for the two edge listers
-- statement:
--   Supporting library for Corollary 3.2 (uniform edge listing). It identifies the words produced by $A_L$ on input $(n,x)$ with the edge words of $C_n$ at $x$, and does the same for $A_R$ at a query $y$, with the edge lists enumerating the nonzero edges without repetition. It bounds the sizes of all intermediate words and proves `Outputs` and natural-number `CostWithin` bounds for both programs. It also proves polynomial bounds on the loop costs and shows that both programs are deterministic.
-- source:
--   Subset Sum via Partial Match, Corollary 3.2 and its proof, pp. 17-18 (balanced construction of Theorem 3.1)

import Mathlib
import Definitions.hex_a0.hex_e0.Def_SubsetSumPartialMatch_SubsetSum_C32Lib_D2


/-!
# C32 part T: what the left program lists (correspondence with the circuit `Cn`)
-/

namespace SubsetSumPartialMatch.SubsetSum.C32
open SubsetSumPartialMatch.SubsetSum
open SubsetSumPartialMatch.SubsetSum.BalanceStack

section
variable {c : ℕ} (C0 : LinCircuit (BinStr (2 * c)) (PMCol (2 * c) (1 / 2)))

noncomputable def elist : List C0.Mid :=
  (List.finRange (Fintype.card C0.Mid)).map (Fintype.equivFin C0.Mid).symm

theorem elist_nodup : (elist C0).Nodup :=
  (List.nodup_finRange _).map (Fintype.equivFin C0.Mid).symm.injective

theorem mem_elist (e : C0.Mid) : e ∈ elist C0 :=
  List.mem_map.mpr ⟨Fintype.equivFin C0.Mid e, List.mem_finRange _, by simp⟩

def decX (k code : ℕ) : BinStr k := fun t => decide (code / 2 ^ (t : ℕ) % 2 = 1)

noncomputable def esL (code : ℕ) : List C0.Mid :=
  (elist C0).filter fun e => C0.L (decX (2 * c) code) e ≠ 0

noncomputable def rowL (code : ℕ) : List (ℕ × ℤ) :=
  (esL C0 code).map fun e => (enc C0 e, C0.L (decX (2 * c) code) e)

end

/-- The input words of the left program as a function. -/
def inpX {n : ℕ} (x : BinStr n) (i : ℕ) : ℤ := (((n : ℤ) :: binWords x).getD i 0)

theorem inpX_succ {n : ℕ} (x : BinStr n) (p : ℕ) (hp : p < n) :
    inpX x (p + 1) = if x ⟨p, hp⟩ then 1 else 0 := by
  simp [inpX, binWords, List.getD_eq_getElem?_getD, hp]

theorem digL_eq (c n : ℕ) (x : BinStr n) (p : ℕ) :
    digL c n (inpX x) p = if padX x p then 1 else 0 := by
  unfold digL digF padX
  by_cases hp : p < n
  · rw [if_pos hp, dif_pos hp, inpX_succ x p hp]; split_ifs <;> rfl
  · rw [if_neg hp, dif_neg hp]; split_ifs <;> simp_all

theorem posOf_eq_sigma (k N v : ℕ) (q : Fin N) :
    posOf k (Rv v) N q = (sigma k N (bitset N v) q).1 := by
  have hR : runWith k (Rv v) N =
      runWith k (fun i => if hi : i < N then decide ((⟨i, hi⟩ : Fin N) ∈ bitset N v) else false) N := by
    apply runWith_congr
    intro j hj
    simp [Rv, hj, bitset]
  have hlt := (runWith_len k (Rv v) N).2
  unfold posOf sigma outOf
  rw [← hR]
  by_cases h : q.1 < (runWith k (Rv v) N).out.length
  · rw [if_pos h, dif_pos h, dif_pos (by
      have := hlt _ (List.mem_append_right _ (List.getElem_mem h)); simpa using this)]
    simp [List.getD_eq_getElem?_getD, h]
  · rw [if_neg h, dif_neg h]

theorem decX_codeOf (c n v : ℕ) (x : BinStr n) (b : Fin (dd c n)) :
    decX (2 * c) (codeOf (2 * c) 2 (posOf (2 * c) (Rv v) (2 * c * dd c n)) (digL c n (inpX x)) b) =
      blkX c (dd c n) x (bitset (2 * c * dd c n) v) b := by
  funext t
  unfold decX codeOf
  rw [digits_decode 2 (by norm_num) (2 * c) _ (fun s _ => by rw [digL_eq]; split_ifs <;> norm_num) t t.2,
    digL_eq]
  have e := posOf_eq_sigma (2 * c) (2 * c * dd c n) v (idx c (dd c n) b t)
  have hi : (idx c (dd c n) b t).1 = 2 * c * b + t := by simp [idx]; ring
  rw [hi] at e
  rw [e]
  unfold blkX
  split_ifs <;> simp_all


section
variable (c : ℕ) (C0 : LinCircuit (BinStr (2 * c)) (PMCol (2 * c) (1 / 2))) (n : ℕ)

/-- The edge rows used for mask `v`. -/
noncomputable def esV (x : BinStr n) (v : ℕ) (b : ℕ) : List C0.Mid :=
  esL C0 (codeOf (2 * c) 2 (posOf (2 * c) (Rv v) (2 * c * dd c n)) (digL c n (inpX x)) b)

noncomputable def mkMid (S : Finset (Fin (2 * c * dd c n)))
    (hS : S ∈ Finset.powersetCard (dd c n) (Finset.univ : Finset (Fin (2 * c * dd c n))))
    (τ : Fin (dd c n) → C0.Mid) : (Cn c C0 n).Mid := (τ, ⟨S, hS⟩)

/-- The edges listed by the left program. -/
noncomputable def esAll (x : BinStr n) : List (Cn c C0 n).Mid :=
  (popList (2 * c * dd c n) (dd c n)).attach.flatMap fun v =>
    (tup (esV c C0 n x v.1) (dd c n)).map (mkMid c C0 n _ (bitset_mem_powersetCard v.2))

theorem Cn_L (x : BinStr n) (τ : Fin (dd c n) → C0.Mid) (S) (hS) :
    (Cn c C0 n).L x (mkMid c C0 n S hS τ) = ∏ b, C0.L (blkX c (dd c n) x S b) (τ b) := rfl

theorem nameN_mk (S) (hS) (τ : Fin (dd c n) → C0.Mid) :
    nameN c C0 n (mkMid c C0 n S hS τ) =
      (∑ i : Fin (dd c n), ((enc C0 (τ i) : ℕ) : ℤ) * ((base C0 : ℕ) : ℤ) ^ (i : ℕ)) +
        ((base C0 ^ dd c n * xOf S : ℕ) : ℤ) := by
  simp only [nameN, mkMid, tupNum]; push_cast; rfl

theorem words_v (x : BinStr n) (v : ℕ) (hv : v < 2 ^ (2 * c * dd c n)) (hS) :
    ((tup (esV c C0 n x v) (dd c n)).map (mkMid c C0 n (bitset (2 * c * dd c n) v) hS)).flatMap
      (fun e => [nameN c C0 n e, (Cn c C0 n).L x e]) =
      outL (2 * c) 2 (base C0) (2 * c * dd c n) (dd c n) (base C0 ^ dd c n) (rowL C0) (digL c n (inpX x)) v := by
  unfold outL outW
  rw [prodL_eq (esV c C0 n x v) (enc C0)
    (fun b e => C0.L (decX (2 * c) (codeOf (2 * c) 2 (posOf (2 * c) (Rv v) (2 * c * dd c n))
      (digL c n (inpX x)) b)) e) (base C0)
    (fun b => rowL C0 (codeOf (2 * c) 2 (posOf (2 * c) (Rv v) (2 * c * dd c n)) (digL c n (inpX x)) b))
    (fun b => rfl), List.flatMap_map, List.flatMap_map]
  congr 1; funext τ
  simp only [List.cons.injEq, and_true]
  refine ⟨by rw [nameN_mk, xOf_bitset hv], ?_⟩
  refine (Cn_L c C0 n x τ _ hS).trans (Finset.prod_congr rfl fun b _ => ?_)
  rw [decX_codeOf]

theorem words_AL (x : BinStr n) :
    edgeWords (nameN c C0 n) (fun e => (Cn c C0 n).L x e) (esAll c C0 n x) =
      (popList (2 * c * dd c n) (dd c n)).flatMap
        (outL (2 * c) 2 (base C0) (2 * c * dd c n) (dd c n) (base C0 ^ dd c n) (rowL C0) (digL c n (inpX x))) := by
  unfold edgeWords esAll
  conv_rhs => rw [← List.attach_map_subtype_val (popList (2 * c * dd c n) (dd c n)), List.flatMap_map]
  rw [List.flatMap_assoc]
  congr 1; funext v
  exact words_v c C0 n x v.1 (mem_popList.mp v.2).1 _

theorem enum_AL (x : BinStr n) :
    Enumerates (esAll c C0 n x) {e | (Cn c C0 n).L x e ≠ 0} := by
  have hes : ∀ v b, (esV c C0 n x v b).Nodup := fun v b => (elist_nodup C0).filter _
  have hdec : ∀ v (b : Fin (dd c n)), v < 2 ^ (2 * c * dd c n) → ∀ e,
      e ∈ esV c C0 n x v b ↔ C0.L (blkX c (dd c n) x (bitset (2 * c * dd c n) v) b) e ≠ 0 := by
    intro v b _ e
    simp only [esV, esL, List.mem_filter, decide_eq_true_eq, decX_codeOf, mem_elist, true_and]
  refine ⟨?_, fun e => ?_⟩
  · unfold esAll
    rw [List.nodup_flatMap]
    refine ⟨fun v _ => (tup_nodup _ (hes v.1) _).map fun τ τ' h => by
      exact congrArg Prod.fst h, ?_⟩
    refine (List.nodup_attach.mpr (popList_nodup _ _)).pairwise_of_forall_ne fun v _ v' _ hne => ?_
    rw [Function.onFun, List.disjoint_left]
    intro e h1 h2
    simp only [List.mem_map] at h1 h2
    obtain ⟨τ, _, rfl⟩ := h1
    obtain ⟨τ', _, h⟩ := h2
    apply hne
    have := congrArg (fun e : (Cn c C0 n).Mid => (e.2 : Finset (Fin (2 * c * dd c n)))) h
    simp only [mkMid] at this
    apply Subtype.ext
    rw [← xOf_bitset (mem_popList.mp v.2).1, ← xOf_bitset (mem_popList.mp v'.2).1, this]
  · simp only [esAll, List.mem_flatMap, List.mem_attach, true_and, List.mem_map, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨v, hv⟩, τ, hτ, rfl⟩
      show ∏ b, C0.L (blkX c (dd c n) x _ b) (τ b) ≠ 0
      rw [Finset.prod_ne_zero_iff]
      intro b _
      rw [mem_tup] at hτ
      exact (hdec v b (mem_popList.mp hv).1 _).mp (hτ b)
    · intro he
      obtain ⟨τ, ⟨S, hS⟩⟩ := e
      have hSc := (Finset.mem_powersetCard.mp hS).2
      have hmem : xOf S ∈ popList (2 * c * dd c n) (dd c n) := by
        rw [mem_popList]
        refine ⟨xOf_lt S, ?_⟩
        rw [← card_bitset (xOf_lt S), bitset_xOf, hSc]
      refine ⟨⟨xOf S, hmem⟩, τ, ?_, ?_⟩
      · have he' : ∏ b, C0.L (blkX c (dd c n) x S b) (τ b) ≠ 0 := he
        rw [Finset.prod_ne_zero_iff] at he'
        exact (mem_tup _ _ τ).mpr fun b => by
          rw [hdec _ b (xOf_lt S), bitset_xOf]; exact he' b (Finset.mem_univ _)
      · simp only [mkMid, bitset_xOf]; rfl

end

end SubsetSumPartialMatch.SubsetSum.C32


/-!
# C32 part U: what the right program lists (correspondence with the circuit `Cn`)
-/

namespace SubsetSumPartialMatch.SubsetSum.C32
open SubsetSumPartialMatch.SubsetSum
open SubsetSumPartialMatch.SubsetSum.BalanceStack

/-- Blocks of the balanced padded query are columns of `P_{2c,1/2}` (extracted from Lemma 3.1). -/
theorem blk_ok (c d h a : ℕ) (hc : 1 ≤ c) (hh : 2 * c * d = 2 * a + 2 * h) (y : PMCol (2 * a) (1 / 2)) :
    blkOK c d h y.1 ∧ remSet (2 * c) (2 * c * d) (wild y.1 h) ∈
      Finset.powersetCard d (Finset.univ : Finset (Fin (2 * c * d))) ∧
    (runQ (2 * c) (wild y.1 h) (2 * c * d)).out.length = 2 * c * d ∧
    (∀ x ∈ (runQ (2 * c) (wild y.1 h) (2 * c * d)).out, x < 2 * c * d) := by
  have hwc : (List.range (2 * c * d)).countP (wild y.1 h) = c * d :=
    wild_count a c d h hh y.1 (by rw [y.2, floor_half]; omega)
  have hkey := key c d hc (wild y.1 h) hwc
  have hsig := sigma_rem c d (wild y.1 h) hkey.1 hkey.2.2.1
  refine ⟨?_, ?_, hkey.1, hkey.2.2.1⟩
  · intro j
    rw [floor_half (2 * c)]
    set F := (runQ (2 * c) (wild y.1 h) (2 * c * d)).out with hF
    set G := (F.drop (2 * c * j)).take (2 * c) with hG
    have hjd : 2 * c * j.1 + 2 * c ≤ 2 * c * d := by
      have := Nat.mul_le_mul_left (2 * c) (Nat.succ_le_of_lt j.2); linarith [Nat.mul_succ (2 * c) j.1]
    have hFl : F.length = 2 * c * d := hkey.1
    have hGl : G.length = 2 * c := by
      rw [hG, List.length_take, List.length_drop, hFl]
      exact min_eq_left (Nat.le_sub_of_add_le' hjd)
    have hGc : G.countP (wild y.1 h) = c := hkey.2.2.2.1 j j.2
    rw [countP_eq_sum_getD, hGl] at hGc
    have hGd : ∀ t < 2 * c, G.getD t 0 = F.getD (t + 2 * c * j) 0 := by
      intro t ht
      simp only [hG, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos ht,
        List.getElem?_drop]
      rw [add_comm]
    have hnone : (Finset.univ.filter fun t : Fin (2 * c) => ¬ qY c d h y.1 j t ≠ none).card = c := by
      rw [Finset.card_filter]
      refine Eq.trans ?_ hGc
      rw [← Fin.sum_univ_eq_sum_range (fun t => if wild y.1 h (G.getD t 0) then 1 else 0)]
      apply Finset.sum_congr rfl
      intro t _
      simp only [qY, hsig, idx, hGd t t.2, wild, not_not, Option.isNone_iff_eq_none]
    have hs := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * c)))) (fun t => qY c d h y.1 j t ≠ none)
    simp only [Finset.card_univ, Fintype.card_fin] at hs
    unfold specified
    omega
  · rw [Finset.mem_powersetCard, card_remSet]
    exact ⟨Finset.subset_univ _, hkey.2.2.2.2⟩

section
variable {c : ℕ} (C0 : LinCircuit (BinStr (2 * c)) (PMCol (2 * c) (1 / 2)))

def qOfDig (a : ℕ) : Option Bool := if a = 0 then some false else if a = 1 then some true else none

def decQ (k code : ℕ) : QueryStr k := fun t => qOfDig (code / 3 ^ (t : ℕ) % 3)

noncomputable def rowR (code : ℕ) : List (ℕ × ℤ) :=
  if h : (specified (decQ (2 * c) code)).card = ⌊(1 / 2 : ℝ) * ((2 * c : ℕ) : ℝ)⌋₊ then
    ((elist C0).filter fun e => C0.R e ⟨decQ (2 * c) code, h⟩ ≠ 0).map fun e =>
      (enc C0 e, C0.R e ⟨decQ (2 * c) code, h⟩)
  else []

end

/-- The input words of the right program as a function. -/
def inpY {n : ℕ} (y : QueryStr n) (i : ℕ) : ℤ := (((n : ℤ) :: queryWords y).getD i 0)

theorem inpY_cases {n : ℕ} (y : QueryStr n) (p : ℕ) (hp : p < n) :
    (y ⟨p, hp⟩ = none ∧ inpY y (p + 1) = 2) ∨ (y ⟨p, hp⟩ = some true ∧ inpY y (p + 1) = 1) ∨
      (y ⟨p, hp⟩ = some false ∧ inpY y (p + 1) = 0) := by
  have e : inpY y (p + 1) = (queryWords y).getD p 0 := by simp [inpY]
  rw [e, List.getD_eq_getElem?_getD, queryWords, List.getElem?_ofFn]
  rcases hv : y ⟨p, hp⟩ with _ | _ | _ <;> simp [hp, hv]

theorem digR_q (c n : ℕ) (y : QueryStr n) (p : ℕ) :
    qOfDig (digR c n (inpY y) p) = padY y (hh c n) p := by
  unfold digR digF padY
  by_cases hp : p < n
  · rw [if_pos hp, dif_pos hp]
    rcases inpY_cases y p hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, qOfDig]
  · rw [if_neg hp, dif_neg hp]; split_ifs <;> simp [qOfDig]

theorem digR_lt (c n : ℕ) (y : QueryStr n) (p : ℕ) : digR c n (inpY y) p < 3 := by
  unfold digR digF
  by_cases hp : p < n
  · rw [if_pos hp]
    rcases inpY_cases y p hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h2]
  · rw [if_neg hp]; split_ifs <;> simp

theorem wOf_digR (c n : ℕ) (y : QueryStr n) : wOf (digR c n (inpY y)) = wild y (hh c n) := by
  funext p
  have e := digR_q c n y p
  have h3 := digR_lt c n y p
  unfold wOf wild
  rw [← e]
  unfold qOfDig
  rcases (show digR c n (inpY y) p = 0 ∨ digR c n (inpY y) p = 1 ∨ digR c n (inpY y) p = 2 by omega)
    with h | h | h <;> simp [h]


theorem accR_xOf (k N : ℕ) (w : ℕ → Bool) : accR (removals k w) N = xOf (remSet k N w) := by
  unfold accR xOf remSet
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if removals k w i = true then 2 ^ i else 0)]

section
variable (c : ℕ) (C0 : LinCircuit (BinStr (2 * c)) (PMCol (2 * c) (1 / 2))) (a : ℕ)

theorem decQ_codeOf (hc : 1 ≤ c) (y : PMCol (2 * a) (1 / 2)) (b : Fin (dd c (2 * a))) :
    decQ (2 * c) (codeOf (2 * c) 3 (posOf (2 * c) (removals (2 * c) (wOf (digR c (2 * a) (inpY y.1))))
      (2 * c * dd c (2 * a))) (digR c (2 * a) (inpY y.1)) b) = qY c (dd c (2 * a)) (hh c (2 * a)) y.1 b := by
  obtain ⟨_, _, hlen, hlt⟩ := blk_ok c (dd c (2 * a)) (hh c (2 * a)) a hc (dd_spec c a hc).2.1 y
  funext t
  unfold decQ codeOf
  rw [digits_decode 3 (by norm_num) (2 * c) _ (fun s _ => digR_lt c _ y.1 _) t t.2, digR_q]
  unfold qY
  congr 1
  rw [sigma_rem c (dd c (2 * a)) _ hlen hlt, wOf_digR]
  unfold posOf
  rw [← runQ_eq_runWith]
  have hi : (idx c (dd c (2 * a)) b t).1 = 2 * c * b + t := by simp [idx]; ring
  rw [hi, if_pos (by rw [hlen]; have := (idx c (dd c (2 * a)) b t).2; omega)]

/-- Edge rows of the right program for block `b` (in RAM terms). -/
noncomputable def esRb (y : PMCol (2 * a) (1 / 2)) (b : ℕ) : List C0.Mid :=
  let code := codeOf (2 * c) 3 (posOf (2 * c) (removals (2 * c) (wOf (digR c (2 * a) (inpY y.1))))
      (2 * c * dd c (2 * a))) (digR c (2 * a) (inpY y.1)) b
  if h : (specified (decQ (2 * c) code)).card = ⌊(1 / 2 : ℝ) * ((2 * c : ℕ) : ℝ)⌋₊ then
    (elist C0).filter fun e => C0.R e ⟨decQ (2 * c) code, h⟩ ≠ 0
  else []

noncomputable def fRb (y : PMCol (2 * a) (1 / 2)) (b : ℕ) (e : C0.Mid) : ℤ :=
  let code := codeOf (2 * c) 3 (posOf (2 * c) (removals (2 * c) (wOf (digR c (2 * a) (inpY y.1))))
      (2 * c * dd c (2 * a))) (digR c (2 * a) (inpY y.1)) b
  if h : (specified (decQ (2 * c) code)).card = ⌊(1 / 2 : ℝ) * ((2 * c : ℕ) : ℝ)⌋₊ then
    C0.R e ⟨decQ (2 * c) code, h⟩ else 0

theorem rowR_eq (y : PMCol (2 * a) (1 / 2)) (b : ℕ) :
    rowR C0 (codeOf (2 * c) 3 (posOf (2 * c) (removals (2 * c) (wOf (digR c (2 * a) (inpY y.1))))
      (2 * c * dd c (2 * a))) (digR c (2 * a) (inpY y.1)) b) =
      (esRb c C0 a y b).map fun e => (enc C0 e, fRb c C0 a y b e) := by
  unfold rowR esRb fRb
  simp only []
  split_ifs with h
  · simp only []
  · rfl

theorem esRb_fRb (hc : 1 ≤ c) (y : PMCol (2 * a) (1 / 2)) (b : Fin (dd c (2 * a))) :
    (∀ e, e ∈ esRb c C0 a y b ↔ C0.R e ⟨qY c (dd c (2 * a)) (hh c (2 * a)) y.1 b,
      (blk_ok c _ _ a hc (dd_spec c a hc).2.1 y).1 b⟩ ≠ 0) ∧
    ∀ e, fRb c C0 a y b e = C0.R e ⟨qY c (dd c (2 * a)) (hh c (2 * a)) y.1 b,
      (blk_ok c _ _ a hc (dd_spec c a hc).2.1 y).1 b⟩ := by
  have hq := decQ_codeOf c a hc y b
  have hok := (blk_ok c _ _ a hc (dd_spec c a hc).2.1 y).1 b
  set code := codeOf (2 * c) 3 (posOf (2 * c) (removals (2 * c) (wOf (digR c (2 * a) (inpY y.1))))
      (2 * c * dd c (2 * a))) (digR c (2 * a) (inpY y.1)) b with hcode
  have hok' : (specified (decQ (2 * c) code)).card = ⌊(1 / 2 : ℝ) * ((2 * c : ℕ) : ℝ)⌋₊ := by
    rw [hq]; exact hok
  have e : (⟨decQ (2 * c) code, hok'⟩ : PMCol (2 * c) (1 / 2)) =
      ⟨qY c (dd c (2 * a)) (hh c (2 * a)) y.1 b, hok⟩ := Subtype.ext hq
  unfold esRb fRb
  simp only [← hcode]
  refine ⟨fun e' => ?_, fun e' => ?_⟩
  · rw [dif_pos hok', e]; simp [mem_elist]
  · rw [dif_pos hok', e]

/-- The edges listed by the right program. -/
noncomputable def esAllR (hc : 1 ≤ c) (y : PMCol (2 * a) (1 / 2)) : List (Cn c C0 (2 * a)).Mid :=
  (tup (esRb c C0 a y) (dd c (2 * a))).map
    (mkMid c C0 (2 * a) _ (blk_ok c _ _ a hc (dd_spec c a hc).2.1 y).2.1)

open Classical in
theorem Cn_R (y : PMCol (2 * a) (1 / 2)) (τ : Fin (dd c (2 * a)) → C0.Mid) (S) (hS) :
    (Cn c C0 (2 * a)).R (mkMid c C0 (2 * a) S hS τ) y =
      if hy : S = remSet (2 * c) (2 * c * dd c (2 * a)) (wild y.1 (hh c (2 * a))) ∧
          blkOK c (dd c (2 * a)) (hh c (2 * a)) y.1 then
        ∏ j, C0.R (τ j) ⟨qY c (dd c (2 * a)) (hh c (2 * a)) y.1 j, hy.2 j⟩ else 0 := rfl

theorem words_AR (hc : 1 ≤ c) (y : PMCol (2 * a) (1 / 2)) :
    edgeWords (nameN c C0 (2 * a)) (fun e => (Cn c C0 (2 * a)).R e y) (esAllR c C0 a hc y) =
      outW ((base C0 ^ dd c (2 * a) *
        accR (removals (2 * c) (wOf (digR c (2 * a) (inpY y.1)))) (2 * c * dd c (2 * a)) : ℕ) : ℤ)
      (prodL (fun b => rowR C0 (codeOf (2 * c) 3 (posOf (2 * c)
        (removals (2 * c) (wOf (digR c (2 * a) (inpY y.1)))) (2 * c * dd c (2 * a)))
        (digR c (2 * a) (inpY y.1)) b)) (base C0) (dd c (2 * a))) := by
  have hb := blk_ok c _ _ a hc (dd_spec c a hc).2.1 y
  unfold edgeWords esAllR outW
  rw [prodL_eq (esRb c C0 a y) (enc C0) (fRb c C0 a y) (base C0) _ (rowR_eq c C0 a y),
    List.flatMap_map, List.flatMap_map]
  congr 1; funext τ
  simp only [List.cons.injEq, and_true]
  refine ⟨by rw [nameN_mk, wOf_digR, accR_xOf], ?_⟩
  rw [Cn_R, dif_pos ⟨rfl, hb.1⟩]
  exact Finset.prod_congr rfl fun j _ => ((esRb_fRb c C0 a hc y j).2 _).symm

theorem enum_AR (hc : 1 ≤ c) (y : PMCol (2 * a) (1 / 2)) :
    Enumerates (esAllR c C0 a hc y) {e | (Cn c C0 (2 * a)).R e y ≠ 0} := by
  have hb := blk_ok c _ _ a hc (dd_spec c a hc).2.1 y
  have hes : ∀ b, (esRb c C0 a y b).Nodup := by
    intro b; unfold esRb; simp only []; split_ifs
    · exact (elist_nodup C0).filter _
    · exact List.nodup_nil
  refine ⟨(tup_nodup _ hes _).map fun τ τ' h => by exact congrArg Prod.fst h, fun e => ?_⟩
  simp only [esAllR, List.mem_map, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    rw [Cn_R, dif_pos ⟨rfl, hb.1⟩, Finset.prod_ne_zero_iff]
    intro j _
    rw [mem_tup] at hτ
    exact ((esRb_fRb c C0 a hc y j).1 _).mp (hτ j)
  · intro he
    obtain ⟨τ, ⟨S, hS⟩⟩ := e
    have he' := he
    change (Cn c C0 (2 * a)).R (mkMid c C0 (2 * a) S hS τ) y ≠ 0 at he'
    rw [Cn_R c C0 a y τ S hS] at he'
    split_ifs at he' with hy
    · obtain ⟨rfl, _⟩ := hy
      rw [Finset.prod_ne_zero_iff] at he'
      exact ⟨τ, (mem_tup _ _ τ).mpr fun j => ((esRb_fRb c C0 a hc y j).1 _).mpr (he' j (Finset.mem_univ _)), rfl⟩
    · exact absurd rfl he'

end

end SubsetSumPartialMatch.SubsetSum.C32


/-!
# C32 part V: size bounds (rows, partial products, output length, costs)
-/

namespace SubsetSumPartialMatch.SubsetSum.C32
open SubsetSumPartialMatch.SubsetSum
open SubsetSumPartialMatch.SubsetSum.BalanceStack

theorem prodL_len_le (ℓ : ℕ → List (ℕ × ℤ)) (B D : ℕ) (h : ∀ b, (ℓ b).length ≤ D) :
    ∀ b, (prodL ℓ B b).length ≤ D ^ b
  | 0 => by simp [prodL]
  | b + 1 => by
    rw [prodL_succ, List.length_flatMap, pow_succ]
    have ih := prodL_len_le ℓ B D h b
    calc ((prodL ℓ B b).map fun p => (gx (B ^ b) (ℓ b) p).length).sum
        ≤ ((prodL ℓ B b).map fun _ => D).sum := by
          apply List.sum_le_sum; intro p _; simp [gx]; exact h b
      _ = (prodL ℓ B b).length * D := by simp
      _ ≤ D ^ b * D := Nat.mul_le_mul_right _ ih

theorem prodL_entries (ℓ : ℕ → List (ℕ × ℤ)) (B Cm : ℕ)
    (h : ∀ b, ∀ q ∈ ℓ b, q.1 < B ∧ q.2.natAbs ≤ Cm) :
    ∀ b, ∀ p ∈ prodL ℓ B b, 0 ≤ p.1 ∧ p.1 < ((B ^ b : ℕ) : ℤ) ∧ p.2.natAbs ≤ Cm ^ b
  | 0 => by simp [prodL]
  | b + 1 => by
    intro p hp
    rw [prodL_succ, List.mem_flatMap] at hp
    obtain ⟨p', hp', hpq⟩ := hp
    simp only [gx, List.mem_map] at hpq
    obtain ⟨q, hq, rfl⟩ := hpq
    obtain ⟨a1, a2, a3⟩ := prodL_entries ℓ B Cm h b p' hp'
    obtain ⟨q1, q2⟩ := h b q hq
    refine ⟨by positivity, ?_, ?_⟩
    · have : (q.1 : ℤ) * ((B ^ b : ℕ) : ℤ) + ((B ^ b : ℕ) : ℤ) ≤ ((B ^ (b + 1) : ℕ) : ℤ) := by
        rw [pow_succ]; push_cast
        have : ((q.1 : ℤ) + 1) ≤ (B : ℤ) := by exact_mod_cast q1
        nlinarith [pow_nonneg (show (0 : ℤ) ≤ B by positivity) b]
      linarith
    · rw [Int.natAbs_mul, pow_succ]; exact Nat.mul_le_mul a3 q2

theorem flatMap_len_le {α β : Type} (l : List α) (f : α → List β) (K : ℕ) (h : ∀ a ∈ l, (f a).length ≤ K) :
    (l.flatMap f).length ≤ l.length * K := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := h a (by simp)
    have := ih (fun b hb => h b (by simp [hb]))
    omega

theorem outW_len (M : ℤ) (l : List (ℤ × ℤ)) : (outW M l).length = 2 * l.length := by
  unfold outW
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]; ring

section
variable {c : ℕ} (C0 : LinCircuit (BinStr (2 * c)) (PMCol (2 * c) (1 / 2)))

theorem filter_elist_len (p : C0.Mid → Bool) :
    ((elist C0).filter p).length = (Finset.univ.filter fun e => p e = true).card := by
  classical
  rw [← List.toFinset_card_of_nodup ((elist_nodup C0).filter p)]
  congr 1
  ext e; simp [mem_elist]

theorem rowL_len (code : ℕ) : (rowL C0 code).length ≤ C0.degL := by
  unfold rowL esL
  rw [List.length_map, filter_elist_len]
  refine le_trans (le_of_eq ?_) (Finset.le_sup (f := C0.degLAt) (Finset.mem_univ (decX (2 * c) code)))
  unfold LinCircuit.degLAt; simp

theorem rowR_len (code : ℕ) : (rowR C0 code).length ≤ C0.degR := by
  unfold rowR
  split_ifs with h
  · rw [List.length_map, filter_elist_len]
    refine le_trans (le_of_eq ?_) (Finset.le_sup (f := C0.degRAt) (Finset.mem_univ ⟨decQ (2 * c) code, h⟩))
    unfold LinCircuit.degRAt; simp
  · simp

theorem card_le_base (code : ℕ) : (rowL C0 code).length < base C0 ∧ (rowR C0 code).length < base C0 := by
  have h1 : (rowL C0 code).length ≤ Fintype.card C0.Mid := by
    unfold rowL esL; rw [List.length_map, filter_elist_len]; exact Finset.card_le_univ _
  have h2 : (rowR C0 code).length ≤ Fintype.card C0.Mid := by
    unfold rowR; split_ifs
    · rw [List.length_map, filter_elist_len]; exact Finset.card_le_univ _
    · simp
  unfold base; omega

/-- A bound on all coefficients of `C0`. -/
noncomputable def cmax : ℕ :=
  (Finset.univ.sup fun p : BinStr (2 * c) × C0.Mid => (C0.L p.1 p.2).natAbs) +
    (Finset.univ.sup fun p : C0.Mid × PMCol (2 * c) (1 / 2) => (C0.R p.1 p.2).natAbs) + 1

theorem rows_entries (code : ℕ) :
    (∀ q ∈ rowL C0 code, q.1 < base C0 ∧ q.2.natAbs ≤ cmax C0) ∧
    (∀ q ∈ rowR C0 code, q.1 < base C0 ∧ q.2.natAbs ≤ cmax C0) := by
  constructor
  · intro q hq
    unfold rowL at hq
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hq
    refine ⟨enc_lt C0 e, ?_⟩
    have := Finset.le_sup (f := fun p : BinStr (2 * c) × C0.Mid => (C0.L p.1 p.2).natAbs)
      (Finset.mem_univ (decX (2 * c) code, e))
    unfold cmax; simp only at this ⊢; omega
  · intro q hq
    unfold rowR at hq
    split_ifs at hq with h
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hq
      refine ⟨enc_lt C0 e, ?_⟩
      have := Finset.le_sup (f := fun p : C0.Mid × PMCol (2 * c) (1 / 2) => (C0.R p.1 p.2).natAbs)
        (Finset.mem_univ (e, ⟨decQ (2 * c) code, h⟩))
      unfold cmax; simp only at this ⊢; omega
    · simp at hq

end

end SubsetSumPartialMatch.SubsetSum.C32

namespace SubsetSumPartialMatch.SubsetSum.C32

theorem bodyLCost_mono (k N d D L Y : ℕ) (hk : k ≤ Y) (hN : N ≤ Y) (hd : d ≤ Y) (hD : D ≤ Y) :
    bodyLCost k N d D L ≤ bodyLCost Y Y Y Y L := by
  unfold bodyLCost perCost stCost prodCost codeCost expCost outerT cbCost appCost gCost
  gcongr

theorem bodyLCost_poly (Y L : ℕ) : bodyLCost Y Y Y Y L ≤ 2000 * (Y + 1) ^ 2 * (L + 1) := by
  unfold bodyLCost perCost stCost prodCost codeCost expCost outerT cbCost appCost gCost innerT
  simp only [Nat.sub_zero]
  nlinarith [Nat.zero_le Y, Nat.zero_le L, Nat.zero_le (Y * L), Nat.zero_le (Y * Y * L), Nat.zero_le (Y * Y)]

theorem perRCost_le (k N d D L Y : ℕ) (hk : k ≤ Y) (hN : N ≤ Y) (hd : d ≤ Y) (hD : D ≤ Y) :
    perCost k (drCost k) N d D L ≤ 4000 * (Y + 1) ^ 2 * (L + 1) := by
  have : perCost k (drCost k) N d D L ≤ perCost Y (drCost Y) Y Y Y L := by
    unfold perCost stCost prodCost codeCost expCost outerT cbCost appCost drCost cntCost
    gcongr
  refine le_trans this ?_
  unfold perCost stCost prodCost codeCost expCost outerT cbCost appCost drCost cntCost innerT
  simp only [Nat.sub_zero]
  nlinarith [Nat.zero_le Y, Nat.zero_le L, Nat.zero_le (Y * L), Nat.zero_le (Y * Y * L), Nat.zero_le (Y * Y)]

theorem pow_le_two_pow_mul (a e : ℕ) : a ^ e ≤ 2 ^ (a * e) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le e

end SubsetSumPartialMatch.SubsetSum.C32


/-!
# C32 part W: the left program meets its specification (outputs and a natural-number cost bound)
-/

namespace SubsetSumPartialMatch.SubsetSum.C32
open SubsetSumPartialMatch.SubsetSum
open SubsetSumPartialMatch.SubsetSum.BalanceStack

section
variable (c : ℕ) (C0 : LinCircuit (BinStr (2 * c)) (PMCol (2 * c) (1 / 2)))

/-- A constant dominating the circuit data. -/
noncomputable def Eb : ℕ := base C0 + cmax C0 + C0.degL + C0.degR + 2 * c + 20

noncomputable def Mx (n : ℕ) : ℕ := 20 * (Eb c C0 * (n + 1)) + 20

theorem dd_le (n : ℕ) (hc : 1 ≤ c) (hn : 1 ≤ n) : 1 ≤ dd c n ∧ dd c n ≤ n := by
  unfold dd
  constructor
  · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  · apply Nat.div_le_of_le_mul
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 : 2 * c * (m + 1) = 2 * c * m + 2 * c := by ring
    have h2 : m ≤ 2 * c * m := Nat.le_mul_of_pos_left m (by omega)
    omega

/-- General size facts used by both programs. -/
theorem sizes (n : ℕ) (hc : 1 ≤ c) (hn : 1 ≤ n) (D : ℕ) (hD : D ≤ Eb c C0) :
    let P := Eb c C0 * (n + 1)
    dd c n ≤ n + 1 ∧ 2 * c * dd c n ≤ P ∧ n + 1 ≤ P ∧ 2 * c ≤ P ∧
    base C0 ^ dd c n ≤ 2 ^ P ∧ cmax C0 ^ dd c n ≤ 2 ^ P ∧ D ^ dd c n ≤ 2 ^ P ∧
    base C0 ≤ 2 ^ P ∧ cmax C0 ≤ 2 ^ P ∧ 4 ^ (2 * c) ≤ 2 ^ (2 * P) := by
  intro P
  have hE1 : 1 ≤ Eb c C0 := by unfold Eb; omega
  have hd := dd_le c n hc hn
  have hB : base C0 ≤ Eb c C0 := by unfold Eb; omega
  have hC : cmax C0 ≤ Eb c C0 := by unfold Eb; omega
  have h2c : 2 * c ≤ Eb c C0 := by unfold Eb; omega
  have hP1 : n + 1 ≤ P := by
    show n + 1 ≤ Eb c C0 * (n + 1); exact Nat.le_mul_of_pos_left _ (by omega)
  have hmul : ∀ a, a ≤ Eb c C0 → a * dd c n ≤ P := fun a ha =>
    Nat.mul_le_mul ha (by omega)
  have hpow : ∀ a, a ≤ Eb c C0 → a ^ dd c n ≤ 2 ^ P := fun a ha =>
    (pow_le_two_pow_mul a _).trans (Nat.pow_le_pow_right (by norm_num) (hmul a ha))
  refine ⟨by omega, hmul _ h2c, hP1, ?_, hpow _ hB, hpow _ hC, hpow _ hD, ?_, ?_, ?_⟩
  · exact le_trans h2c (Nat.le_mul_of_pos_right _ (by omega))
  · exact le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_right (by norm_num)
      (le_trans hB (Nat.le_mul_of_pos_right _ (by omega))))
  · exact le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_right (by norm_num)
      (le_trans hC (Nat.le_mul_of_pos_right _ (by omega))))
  · rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by
      have : 2 * c ≤ P := le_trans h2c (Nat.le_mul_of_pos_right _ (by omega))
      omega)

noncomputable def progL : Program := (harness (bodyAL c (base C0) (rowL C0))).toProgram

theorem outL_len (a : ℕ) (x : BinStr (2 * a)) (D : ℕ) (hD1 : 1 ≤ D) (hDL : C0.degL ≤ D) :
    ((popList (2 * c * dd c (2 * a)) (dd c (2 * a))).flatMap
      (outL (2 * c) 2 (base C0) (2 * c * dd c (2 * a)) (dd c (2 * a)) (base C0 ^ dd c (2 * a)) (rowL C0)
        (digL c (2 * a) (inpX x)))).length ≤
      2 ^ (2 * c * dd c (2 * a)) * (2 * D ^ dd c (2 * a)) := by
  refine le_trans (flatMap_len_le _ _ (2 * D ^ dd c (2 * a)) fun v _ => ?_) ?_
  · unfold outL; rw [outW_len]
    have := prodL_len_le (fun b => rowL C0 (codeOf (2 * c) 2 (posOf (2 * c) (Rv v) (2 * c * dd c (2 * a)))
      (digL c (2 * a) (inpX x)) b)) (base C0) D (fun b => (rowL_len C0 _).trans hDL) (dd c (2 * a))
    omega
  · rw [popList_length]; exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)

theorem AL_spec (hc : 1 ≤ c) (a : ℕ) (ha : 1 ≤ a) (x : BinStr (2 * a)) :
    Outputs (progL c C0) blankTape (((2 * a : ℕ) : ℤ) :: binWords x)
      (edgeWords (nameN c C0 (2 * a)) (fun e => (Cn c C0 (2 * a)).L x e) (esAll c C0 (2 * a) x)) ∧
    CostWithin (progL c C0) blankTape (((2 * a : ℕ) : ℤ) :: binWords x)
      ((200 + (((((2 * a : ℕ) : ℤ) :: binWords x).length * (11 + 3) + 1) +
        (costAL c (base C0) (rowL C0) (2 * a) (max 1 C0.degL) ((max 1 C0.degL) ^ dd c (2 * a)) +
        epiCost (edgeWords (nameN c C0 (2 * a)) (fun e => (Cn c C0 (2 * a)).L x e)
          (esAll c C0 (2 * a) x)).length))) * κ (Mx c C0 (2 * a) + 2) : ℕ) := by
  have hMx : Mx c C0 (2 * a) = 20 * (Eb c C0 * (2 * a + 1)) + 20 := rfl
  obtain ⟨hNn, hNh, hNlt⟩ := dd_spec c a hc
  have hdd := dd_le c (2 * a) hc (by omega)
  have hDE : (max 1 C0.degL) ≤ Eb c C0 := by unfold Eb; omega
  obtain ⟨s1, s2, s3, s4, sB, sC, sD, sB1, sC1, s4c⟩ := sizes c C0 (2 * a) hc (by omega) (max 1 C0.degL) hDE
  have hD1 : 1 ≤ (max 1 C0.degL) := le_max_left _ _
  have hB1 : 1 ≤ (base C0) := by unfold base; omega
  have hCm1 : 1 ≤ (cmax C0) := by unfold cmax; omega
  have hPP : (Eb c C0 * (2 * a + 1)) < 2 ^ (Eb c C0 * (2 * a + 1)) := Nat.lt_two_pow_self
  have hEP : Eb c C0 ≤ Eb c C0 * (2 * a + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hDP : max 1 C0.degL ≤ 2 ^ (Eb c C0 * (2 * a + 1)) := by omega
  have two : ∀ e, e ≤ 20 * (Eb c C0 * (2 * a + 1)) + 20 → 2 ^ e ≤ (2 ^ Mx c C0 (2 * a)) := fun e he => by
    rw [hMx]; exact Nat.pow_le_pow_right (by norm_num) he
  have g2 : 2 ^ (Eb c C0 * (2 * a + 1)) * 2 ^ (Eb c C0 * (2 * a + 1)) = 2 ^ (2 * (Eb c C0 * (2 * a + 1))) := by rw [← pow_add]; ring_nf
  have g3 : 2 ^ (2 * (Eb c C0 * (2 * a + 1))) * 2 ^ (Eb c C0 * (2 * a + 1)) = 2 ^ (3 * (Eb c C0 * (2 * a + 1))) := by rw [← pow_add]; ring_nf
  have G : 2 ^ (8 * (Eb c C0 * (2 * a + 1))) * 4096 ≤ (2 ^ Mx c C0 (2 * a)) := by
    rw [show (4096 : ℕ) = 2 ^ 12 by rfl, ← pow_add]; exact two _ (by omega)
  have m2 : 2 ^ (2 * (Eb c C0 * (2 * a + 1))) ≤ 2 ^ (8 * (Eb c C0 * (2 * a + 1))) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have m3 : 2 ^ (3 * (Eb c C0 * (2 * a + 1))) ≤ 2 ^ (8 * (Eb c C0 * (2 * a + 1))) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have m1 : 2 ^ (Eb c C0 * (2 * a + 1)) ≤ 2 ^ (2 * (Eb c C0 * (2 * a + 1))) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hNP : 2 ^ (2 * c * dd c (2 * a)) ≤ 2 ^ (Eb c C0 * (2 * a + 1)) := Nat.pow_le_pow_right (by norm_num) s2
  have h2c : 2 ^ (2 * c) ≤ 4 ^ (2 * c) := Nat.pow_le_pow_left (by norm_num) _
  have hW8 : 8 ≤ Mx c C0 (2 * a) + 2 := by omega
  have hΓw : wordLen ((2 ^ Mx c C0 (2 * a) : ℕ) : ℤ) ≤ Mx c C0 (2 * a) + 2 := by
    refine le_trans (wordLen_le_of_lt_two_pow (m := Mx c C0 (2 * a) + 1) ?_) (by omega)
    rw [Int.natAbs_natCast]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hwl : ∀ v : ℤ, v.natAbs ≤ (2 ^ Mx c C0 (2 * a)) → wordLen v ≤ Mx c C0 (2 * a) + 2 := fun v hv =>
    wordLen_le_of_natAbs_le hΓw hv
  generalize hGam : 2 ^ Mx c C0 (2 * a) = Γ at G two hΓw hwl ⊢
  have hDL : C0.degL ≤ (max 1 C0.degL) := le_max_right _ _
  have hlenL : ∀ R : ℕ → Bool, ∀ b, (prodL (fun b => rowL C0 (codeOf (2 * c) 2 (posOf (2 * c) R (2 * c * dd c (2 * a)))
      (digL c (2 * a) (inpX x)) b)) (base C0) b).length ≤ (max 1 C0.degL) ^ b := fun R b =>
    prodL_len_le _ (base C0) (max 1 C0.degL) (fun b => (rowL_len C0 _).trans hDL) b
  have hent : ∀ R : ℕ → Bool, ∀ b, ∀ p ∈ prodL (fun b => rowL C0 (codeOf (2 * c) 2 (posOf (2 * c) R (2 * c * dd c (2 * a)))
      (digL c (2 * a) (inpX x)) b)) (base C0) b, 0 ≤ p.1 ∧ p.1 < (((base C0) ^ b : ℕ) : ℤ) ∧ p.2.natAbs ≤ (cmax C0) ^ b := fun R b =>
    prodL_entries _ (base C0) (cmax C0) (fun b q hq => (rows_entries C0 _).1 q hq) b
  have hDd : (max 1 C0.degL) ^ (dd c (2 * a)) ≤ 2 ^ (Eb c C0 * (2 * a + 1)) := sD
  have hout := outL_len c C0 a x (max 1 C0.degL) hD1 hDL
  have hOUT2 : ((popList (2 * c * dd c (2 * a)) (dd c (2 * a))).flatMap (outL (2 * c) 2 (base C0) (2 * c * dd c (2 * a)) (dd c (2 * a)) ((base C0) ^ (dd c (2 * a))) (rowL C0) (digL c (2 * a) (inpX x)))).length ≤ 2 ^ (2 * (Eb c C0 * (2 * a + 1))) * 2 := by
    have h1 : 2 ^ (2 * c * dd c (2 * a)) * (2 * (max 1 C0.degL) ^ (dd c (2 * a))) ≤ 2 ^ (Eb c C0 * (2 * a + 1)) * (2 * 2 ^ (Eb c C0 * (2 * a + 1))) := Nat.mul_le_mul hNP (by omega)
    have h2 : 2 ^ (Eb c C0 * (2 * a + 1)) * (2 * 2 ^ (Eb c C0 * (2 * a + 1))) = 2 ^ (2 * (Eb c C0 * (2 * a + 1))) * 2 := by rw [← g2]; ring
    exact le_trans hout (le_trans h1 (le_of_eq h2))
  have hw := words_AL c C0 (2 * a) x
  have hbody := rq_bodyAL hW8 hwl c (base C0) (2 * a) (max 1 C0.degL) ((max 1 C0.degL) ^ (dd c (2 * a))) (rowL C0) (inpX x) hc (by omega) hNn hdd.1 hB1
    (fun p => by
      unfold inpX
      by_cases hp : p < (2 * a)
      · simp [binWords, List.getD_eq_getElem?_getD, hp]; split_ifs <;> norm_num
      · simp [binWords, List.getD_eq_getElem?_getD, hp])
    (fun code => (card_le_base C0 code).1) (fun code => (rowL_len C0 code).trans hDL)
    (fun code q hq => by
      have h := (rows_entries C0 code).1 q hq
      exact ⟨by omega, by omega⟩)
    (by omega) (by have : hh c (2 * a) ≤ (2 * c * dd c (2 * a)) := by omega
                   omega)
    (by have : 2 ^ (2 * c) * (base C0) ≤ 2 ^ (2 * (Eb c C0 * (2 * a + 1))) * 2 ^ (Eb c C0 * (2 * a + 1)) := Nat.mul_le_mul (by omega) sB1
        omega)
    (by omega) (by omega) (by omega) (by omega)
    (fun R b hb => le_trans (hlenL R b) (Nat.pow_le_pow_right hD1 hb))
    (by have : 2 ^ (2 * c) * (base C0) ≤ 2 ^ (2 * (Eb c C0 * (2 * a + 1))) * 2 ^ (Eb c C0 * (2 * a + 1)) := Nat.mul_le_mul (by omega) sB1
        omega)
    (fun R b hb => by
      have hBb : (base C0) ^ (b + 1) ≤ (base C0) ^ (dd c (2 * a)) := Nat.pow_le_pow_right hB1 hb
      have hCb : (cmax C0) ^ (b + 1) ≤ (cmax C0) ^ (dd c (2 * a)) := Nat.pow_le_pow_right hCm1 hb
      refine ⟨by omega, fun p hp q hq => ?_⟩
      obtain ⟨p1, p2, p3⟩ := hent R b p hp
      obtain ⟨q1, q2⟩ := (rows_entries C0 _).1 q hq
      have e1n : (q.1 + 1) * (base C0) ^ b ≤ (base C0) ^ (b + 1) := by
        rw [pow_succ, mul_comm ((base C0) ^ b) (base C0)]; exact Nat.mul_le_mul_right _ q1
      have e1m := add_one_mul q.1 ((base C0) ^ b)
      have e2 : (p.2 * q.2).natAbs ≤ (cmax C0) ^ (b + 1) := by
        rw [Int.natAbs_mul, pow_succ]; exact Nat.mul_le_mul p3 q2
      have ec : (q.1 : ℤ) * (((base C0) ^ b : ℕ) : ℤ) = ((q.1 * (base C0) ^ b : ℕ) : ℤ) := by push_cast; ring
      rw [ec]
      refine ⟨by rw [Int.natAbs_natCast]; omega, by omega, by omega⟩)
    (by have : (base C0) ^ (dd c (2 * a)) * 2 ^ (2 * c * dd c (2 * a)) ≤ 2 ^ (Eb c C0 * (2 * a + 1)) * 2 ^ (Eb c C0 * (2 * a + 1)) := Nat.mul_le_mul sB hNP
        omega)
    (by have := hOUT2; omega)
    (fun R x' hx' p hp => by
      obtain ⟨p1, p2, -⟩ := hent R (dd c (2 * a)) p hp
      have : (base C0) ^ (dd c (2 * a)) * x' ≤ 2 ^ (Eb c C0 * (2 * a + 1)) * 2 ^ (Eb c C0 * (2 * a + 1)) := Nat.mul_le_mul sB (by omega)
      have e : p.1 + (((base C0) ^ (dd c (2 * a)) * x' : ℕ) : ℤ) ≤ (Γ : ℤ) := by
        have : (((base C0) ^ (dd c (2 * a)) * x' : ℕ) : ℤ) + (((base C0) ^ (dd c (2 * a)) : ℕ) : ℤ) ≤ (Γ : ℤ) := by
          exact_mod_cast (show (base C0) ^ (dd c (2 * a)) * x' + (base C0) ^ (dd c (2 * a)) ≤ Γ by omega)
        omega
      have : (0 : ℤ) ≤ (((base C0) ^ (dd c (2 * a)) * x' : ℕ) : ℤ) := Int.natCast_nonneg _
      omega)
  have hlen : ((((2 * a) : ℕ) : ℤ) :: binWords x).length = (2 * a) + 1 := by simp [binWords]
  refine harness_spec hW8 hΓw _ _ _ _ (by rw [hlen]; omega) (by rw [hlen]; simp)
    (fun w hw' => ?_) ?_ ?_ (fun m₀ hm => ?_)
  · rcases List.mem_cons.mp hw' with rfl | hw'
    · simp; omega
    · simp only [binWords, List.mem_ofFn] at hw'
      obtain ⟨i, rfl⟩ := hw'
      split_ifs <;> simp <;> omega
  · rw [hlen]
    have : ((2 * a) + 1) ^ 8 ≤ (2 ^ (Eb c C0 * (2 * a + 1))) ^ 8 := Nat.pow_le_pow_left (le_trans s3 hPP.le) 8
    have : (2 ^ (Eb c C0 * (2 * a + 1))) ^ 8 = 2 ^ (8 * (Eb c C0 * (2 * a + 1))) := by rw [← pow_mul]; ring_nf
    omega
  · have := hOUT2; rw [hw]; omega
  · have h0 : m₀ (ad 0 0) = (2 * a) := by rw [hm 0 (by rw [hlen]; omega)]; simp
    have hIn : ∀ p, p < (2 * a) → m₀ (ad 0 (p + 1)) = inpX x (p + 1) := fun p hp => by
      rw [hm (p + 1) (by rw [hlen]; omega)]; rfl
    refine (hbody m₀ h0 hIn).mono (fun m' h' => ?_) le_rfl
    rw [hw]; exact h'


noncomputable def progR : Program := (harness (bodyAR c (base C0) (rowR C0))).toProgram

theorem AR_spec (hc : 1 ≤ c) (a : ℕ) (ha : 1 ≤ a) (y : PMCol (2 * a) (1 / 2)) :
    Outputs (progR c C0) blankTape (((2 * a : ℕ) : ℤ) :: queryWords y.1)
      (edgeWords (nameN c C0 (2 * a)) (fun e => (Cn c C0 (2 * a)).R e y) (esAllR c C0 a hc y)) ∧
    CostWithin (progR c C0) blankTape (((2 * a : ℕ) : ℤ) :: queryWords y.1)
      ((200 + (((((2 * a : ℕ) : ℤ) :: queryWords y.1).length * (11 + 3) + 1) +
        (costAR c (base C0) (rowR C0) (2 * a) (max 1 C0.degR) ((max 1 C0.degR) ^ dd c (2 * a)) +
        epiCost (edgeWords (nameN c C0 (2 * a)) (fun e => (Cn c C0 (2 * a)).R e y)
          (esAllR c C0 a hc y)).length))) * κ (Mx c C0 (2 * a) + 2) : ℕ) := by
  have hMx : Mx c C0 (2 * a) = 20 * (Eb c C0 * (2 * a + 1)) + 20 := rfl
  obtain ⟨hNn, hNh, hNlt⟩ := dd_spec c a hc
  have hdd := dd_le c (2 * a) hc (by omega)
  have hDE : (max 1 C0.degR) ≤ Eb c C0 := by unfold Eb; omega
  obtain ⟨s1, s2, s3, s4, sB, sC, sD, sB1, sC1, s4c⟩ := sizes c C0 (2 * a) hc (by omega) (max 1 C0.degR) hDE
  have hD1 : 1 ≤ (max 1 C0.degR) := le_max_left _ _
  have hB1 : 1 ≤ (base C0) := by unfold base; omega
  have hCm1 : 1 ≤ (cmax C0) := by unfold cmax; omega
  have hPP : (Eb c C0 * (2 * a + 1)) < 2 ^ (Eb c C0 * (2 * a + 1)) := Nat.lt_two_pow_self
  have hEP : Eb c C0 ≤ Eb c C0 * (2 * a + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hDP : max 1 C0.degR ≤ 2 ^ (Eb c C0 * (2 * a + 1)) := by omega
  have two : ∀ e, e ≤ 20 * (Eb c C0 * (2 * a + 1)) + 20 → 2 ^ e ≤ (2 ^ Mx c C0 (2 * a)) := fun e he => by
    rw [hMx]; exact Nat.pow_le_pow_right (by norm_num) he
  have g2 : 2 ^ (Eb c C0 * (2 * a + 1)) * 2 ^ (Eb c C0 * (2 * a + 1)) = 2 ^ (2 * (Eb c C0 * (2 * a + 1))) := by rw [← pow_add]; ring_nf
  have g3 : 2 ^ (2 * (Eb c C0 * (2 * a + 1))) * 2 ^ (Eb c C0 * (2 * a + 1)) = 2 ^ (3 * (Eb c C0 * (2 * a + 1))) := by rw [← pow_add]; ring_nf
  have G : 2 ^ (8 * (Eb c C0 * (2 * a + 1))) * 4096 ≤ (2 ^ Mx c C0 (2 * a)) := by
    rw [show (4096 : ℕ) = 2 ^ 12 by rfl, ← pow_add]; exact two _ (by omega)
  have m2 : 2 ^ (2 * (Eb c C0 * (2 * a + 1))) ≤ 2 ^ (8 * (Eb c C0 * (2 * a + 1))) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have m3 : 2 ^ (3 * (Eb c C0 * (2 * a + 1))) ≤ 2 ^ (8 * (Eb c C0 * (2 * a + 1))) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have m1 : 2 ^ (Eb c C0 * (2 * a + 1)) ≤ 2 ^ (2 * (Eb c C0 * (2 * a + 1))) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hNP : 2 ^ (2 * c * dd c (2 * a)) ≤ 2 ^ (Eb c C0 * (2 * a + 1)) := Nat.pow_le_pow_right (by norm_num) s2
  have h3c : 3 ^ (2 * c) ≤ 4 ^ (2 * c) := Nat.pow_le_pow_left (by norm_num) _
  have hcc : 2 * c * (2 * c) ≤ 2 ^ (Eb c C0 * (2 * a + 1)) * 2 ^ (Eb c C0 * (2 * a + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hW8 : 8 ≤ Mx c C0 (2 * a) + 2 := by omega
  have hΓw : wordLen ((2 ^ Mx c C0 (2 * a) : ℕ) : ℤ) ≤ Mx c C0 (2 * a) + 2 := by
    refine le_trans (wordLen_le_of_lt_two_pow (m := Mx c C0 (2 * a) + 1) ?_) (by omega)
    rw [Int.natAbs_natCast]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hwl : ∀ v : ℤ, v.natAbs ≤ (2 ^ Mx c C0 (2 * a)) → wordLen v ≤ Mx c C0 (2 * a) + 2 := fun v hv =>
    wordLen_le_of_natAbs_le hΓw hv
  generalize hGam : 2 ^ Mx c C0 (2 * a) = Γ at G two hΓw hwl ⊢
  have hDL : C0.degR ≤ (max 1 C0.degR) := le_max_right _ _
  have hlenL : ∀ b, (prodL (fun b => rowR C0 (codeOf (2 * c) 3 (posOf (2 * c)
      (removals (2 * c) (wOf (digR c (2 * a) (inpY y.1)))) (2 * c * dd c (2 * a)))
      (digR c (2 * a) (inpY y.1)) b)) (base C0) b).length ≤ (max 1 C0.degR) ^ b := fun b =>
    prodL_len_le _ (base C0) (max 1 C0.degR) (fun b => (rowR_len C0 _).trans hDL) b
  have hent : ∀ b, ∀ p ∈ prodL (fun b => rowR C0 (codeOf (2 * c) 3 (posOf (2 * c)
      (removals (2 * c) (wOf (digR c (2 * a) (inpY y.1)))) (2 * c * dd c (2 * a)))
      (digR c (2 * a) (inpY y.1)) b)) (base C0) b,
      0 ≤ p.1 ∧ p.1 < (((base C0) ^ b : ℕ) : ℤ) ∧ p.2.natAbs ≤ (cmax C0) ^ b := fun b =>
    prodL_entries _ (base C0) (cmax C0) (fun b q hq => (rows_entries C0 _).2 q hq) b
  have hw := words_AR c C0 a hc y
  have hbody := rq_bodyAR hW8 hwl c (base C0) (2 * a) (max 1 C0.degR) ((max 1 C0.degR) ^ (dd c (2 * a)))
    (rowR C0) (inpY y.1) hc (by omega) hNn hB1
    (fun p => by
      by_cases hp : p < 2 * a
      · rcases inpY_cases y.1 p hp with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> norm_num
      · have : inpY y.1 (p + 1) = 0 := by simp [inpY, queryWords, List.getD_eq_getElem?_getD, hp]
        rw [this]; norm_num)
    (fun code => (card_le_base C0 code).2) (fun code => (rowR_len C0 code).trans hDL)
    (fun code q hq => by
      have h := (rows_entries C0 code).2 q hq
      exact ⟨by omega, by omega⟩)
    (by omega) (by have : hh c (2 * a) ≤ (2 * c * dd c (2 * a)) := by omega
                   omega)
    (by have : 3 ^ (2 * c) * (base C0) ≤ 2 ^ (2 * (Eb c C0 * (2 * a + 1))) * 2 ^ (Eb c C0 * (2 * a + 1)) := Nat.mul_le_mul (by omega) sB1
        omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun b hb => le_trans (hlenL b) (Nat.pow_le_pow_right hD1 hb))
    (by have : 3 ^ (2 * c) * (base C0) ≤ 2 ^ (2 * (Eb c C0 * (2 * a + 1))) * 2 ^ (Eb c C0 * (2 * a + 1)) := Nat.mul_le_mul (by omega) sB1
        omega)
    (fun b hb => by
      have hBb : (base C0) ^ (b + 1) ≤ (base C0) ^ (dd c (2 * a)) := Nat.pow_le_pow_right hB1 hb
      have hCb : (cmax C0) ^ (b + 1) ≤ (cmax C0) ^ (dd c (2 * a)) := Nat.pow_le_pow_right hCm1 hb
      refine ⟨by omega, fun p hp q hq => ?_⟩
      obtain ⟨p1, p2, p3⟩ := hent b p hp
      obtain ⟨q1, q2⟩ := (rows_entries C0 _).2 q hq
      have e1n : (q.1 + 1) * (base C0) ^ b ≤ (base C0) ^ (b + 1) := by
        rw [pow_succ, mul_comm ((base C0) ^ b) (base C0)]; exact Nat.mul_le_mul_right _ q1
      have e1m := add_one_mul q.1 ((base C0) ^ b)
      have e2 : (p.2 * q.2).natAbs ≤ (cmax C0) ^ (b + 1) := by
        rw [Int.natAbs_mul, pow_succ]; exact Nat.mul_le_mul p3 q2
      have ec : (q.1 : ℤ) * (((base C0) ^ b : ℕ) : ℤ) = ((q.1 * (base C0) ^ b : ℕ) : ℤ) := by push_cast; ring
      rw [ec]
      refine ⟨by rw [Int.natAbs_natCast]; omega, by omega, by omega⟩)
    (by have : (base C0) ^ (dd c (2 * a)) * 2 ^ (2 * c * dd c (2 * a)) ≤ 2 ^ (Eb c C0 * (2 * a + 1)) * 2 ^ (Eb c C0 * (2 * a + 1)) := Nat.mul_le_mul sB hNP
        omega)
    (by omega)
    (fun x' hx' p hp => by
      obtain ⟨p1, p2, -⟩ := hent (dd c (2 * a)) p hp
      have : (base C0) ^ (dd c (2 * a)) * x' ≤ 2 ^ (Eb c C0 * (2 * a + 1)) * 2 ^ (Eb c C0 * (2 * a + 1)) := Nat.mul_le_mul sB (by omega)
      have e : p.1 + (((base C0) ^ (dd c (2 * a)) * x' : ℕ) : ℤ) ≤ (Γ : ℤ) := by
        have : (((base C0) ^ (dd c (2 * a)) * x' : ℕ) : ℤ) + (((base C0) ^ (dd c (2 * a)) : ℕ) : ℤ) ≤ (Γ : ℤ) := by
          exact_mod_cast (show (base C0) ^ (dd c (2 * a)) * x' + (base C0) ^ (dd c (2 * a)) ≤ Γ by omega)
        omega
      have : (0 : ℤ) ≤ (((base C0) ^ (dd c (2 * a)) * x' : ℕ) : ℤ) := Int.natCast_nonneg _
      omega)
  have hlen : ((((2 * a) : ℕ) : ℤ) :: queryWords y.1).length = (2 * a) + 1 := by simp [queryWords]
  have hOL : (edgeWords (nameN c C0 (2 * a)) (fun e => (Cn c C0 (2 * a)).R e y) (esAllR c C0 a hc y)).length
      ≤ 2 * 2 ^ (Eb c C0 * (2 * a + 1)) := by
    rw [hw, outW_len]; have := hlenL (dd c (2 * a)); omega
  refine harness_spec hW8 hΓw _ _ _ _ (by rw [hlen]; omega) (by rw [hlen]; simp)
    (fun w hw' => ?_) ?_ ?_ (fun m₀ hm => ?_)
  · rcases List.mem_cons.mp hw' with rfl | hw'
    · simp; omega
    · simp only [queryWords, List.mem_ofFn] at hw'
      obtain ⟨i, rfl⟩ := hw'
      rcases y.1 i with _ | _ | _ <;> simp <;> omega
  · rw [hlen]
    have : ((2 * a) + 1) ^ 8 ≤ (2 ^ (Eb c C0 * (2 * a + 1))) ^ 8 := Nat.pow_le_pow_left (le_trans s3 hPP.le) 8
    have : (2 ^ (Eb c C0 * (2 * a + 1))) ^ 8 = 2 ^ (8 * (Eb c C0 * (2 * a + 1))) := by rw [← pow_mul]; ring_nf
    omega
  · omega
  · have h0 : m₀ (ad 0 0) = (2 * a) := by rw [hm 0 (by rw [hlen]; omega)]; simp
    have hIn : ∀ p, p < (2 * a) → m₀ (ad 0 (p + 1)) = inpY y.1 (p + 1) := fun p hp => by
      rw [hm (p + 1) (by rw [hlen]; omega)]; rfl
    refine (hbody m₀ h0 hIn).mono (fun m' h' => ?_) le_rfl
    rw [hw]; exact h'

end

end SubsetSumPartialMatch.SubsetSum.C32

/-!
# C32 part X: natural-number cost bounds of the two programs
-/

namespace SubsetSumPartialMatch.SubsetSum.C32
open SubsetSumPartialMatch.SubsetSum
open SubsetSumPartialMatch.SubsetSum.BalanceStack

theorem harness_cost_le (T0 Y L Ch n M cost outlen : ℕ)
    (hcost : cost ≤ (T0 + 2200) * ((Y + 1) ^ 2 * (L + 1) * Ch)) (hout : outlen ≤ 2 * (L * Ch))
    (hn : n ≤ Y) (hM : M = 20 * Y + 20) (hCh : 1 ≤ Ch) :
    (200 + (((n + 1) * (11 + 3) + 1) + (cost + epiCost outlen))) * κ (M + 2) ≤
      576 * (T0 + 4000) * ((Y + 1) ^ 4 * (L + 1) * Ch) := by
  have hk : κ (M + 2) ≤ 576 * (Y + 1) ^ 2 := by
    unfold κ; rw [hM]
    have : 20 * Y + 20 + 2 + 2 ≤ 24 * (Y + 1) := by omega
    calc (20 * Y + 20 + 2 + 2) ^ 2 ≤ (24 * (Y + 1)) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 576 * (Y + 1) ^ 2 := by ring
  have e4 : 576 * (T0 + 4000) * ((Y + 1) ^ 4 * (L + 1) * Ch) =
      (T0 + 4000) * ((Y + 1) ^ 2 * (L + 1) * Ch) * (576 * (Y + 1) ^ 2) := by ring
  rw [e4]
  refine Nat.mul_le_mul ?_ hk
  have hY2 : Y + 1 ≤ (Y + 1) ^ 2 := by nlinarith
  have hLC : L * Ch ≤ (Y + 1) ^ 2 * (L + 1) * Ch := by
    calc L * Ch ≤ (L + 1) * Ch := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (Y + 1) ^ 2 * ((L + 1) * Ch) := Nat.le_mul_of_pos_left _ (by positivity)
      _ = _ := by ring
  have hSX : (Y + 1) ^ 2 ≤ (Y + 1) ^ 2 * (L + 1) * Ch := by
    rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
  rw [add_mul] at hcost
  rw [add_mul (T0) 4000]
  have hT0 : T0 ≤ T0 * ((Y + 1) ^ 2 * (L + 1) * Ch) := Nat.le_mul_of_pos_right _ (by omega)
  unfold epiCost
  generalize T0 * ((Y + 1) ^ 2 * (L + 1) * Ch) = TX at *
  generalize (Y + 1) ^ 2 * (L + 1) * Ch = X at *
  generalize (Y + 1) ^ 2 = S at *
  generalize L * Ch = LC at *
  omega

theorem costAL_le (c B n D L Y : ℕ) (rowOf : ℕ → List (ℕ × ℤ))
    (h1 : 2 * c ≤ Y) (h2 : 2 * c * dd c n ≤ Y) (h3 : dd c n ≤ Y) (h4 : D ≤ Y) (hd : dd c n ≤ 2 * c * dd c n) :
    costAL c B rowOf n D L ≤ (tblCost (2 ^ (2 * c)) B rowOf + 2200) *
      ((Y + 1) ^ 2 * (L + 1) * (2 * c * dd c n).choose (dd c n)) := by
  have hCh1 : 1 ≤ (2 * c * dd c n).choose (dd c n) := Nat.choose_pos hd
  have hb := (bodyLCost_mono (2 * c) (2 * c * dd c n) (dd c n) D L Y h1 h2 h3 h4).trans (bodyLCost_poly Y L)
  have hY2 : Y + 1 ≤ (Y + 1) ^ 2 := by nlinarith
  unfold costAL preCost powCost digCost
  generalize (2 * c * dd c n).choose (dd c n) = Ch at *
  generalize bodyLCost (2 * c) (2 * c * dd c n) (dd c n) D L = bb at *
  generalize tblCost (2 ^ (2 * c)) B rowOf = T0 at *
  generalize 2 * c * dd c n = N at *
  generalize dd c n = d at *
  generalize (Y + 1) ^ 2 = S at *
  have hbc : Ch * (bb + 2) ≤ 2000 * (S * (L + 1) * Ch) + 2 * Ch := by
    calc Ch * (bb + 2) ≤ Ch * (2000 * S * (L + 1) + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hSX : S ≤ S * (L + 1) * Ch := by
    rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
  have hChX : Ch ≤ S * (L + 1) * Ch := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have hT0 : T0 ≤ T0 * (S * (L + 1) * Ch) := Nat.le_mul_of_pos_right _ (by omega)
  rw [add_mul]
  generalize T0 * (S * (L + 1) * Ch) = TX at *
  generalize S * (L + 1) * Ch = X at *
  generalize Ch * (bb + 2) = CB at *
  omega

theorem costAR_le (c B n D L Y : ℕ) (rowOf : ℕ → List (ℕ × ℤ))
    (h1 : 2 * c ≤ Y) (h2 : 2 * c * dd c n ≤ Y) (h3 : dd c n ≤ Y) (h4 : D ≤ Y) :
    costAR c B rowOf n D L ≤ (tblCost (3 ^ (2 * c)) B rowOf + 2200 + 2000) * ((Y + 1) ^ 2 * (L + 1) * 1) := by
  have hb := perRCost_le (2 * c) (2 * c * dd c n) (dd c n) D L Y h1 h2 h3 h4
  have hY2 : Y + 1 ≤ (Y + 1) ^ 2 := by nlinarith
  unfold costAR preCost powCost digCost
  generalize perCost (2 * c) (drCost (2 * c)) (2 * c * dd c n) (dd c n) D L = pp at *
  generalize tblCost (3 ^ (2 * c)) B rowOf = T0 at *
  generalize 2 * c * dd c n = N at *
  generalize dd c n = d at *
  generalize (Y + 1) ^ 2 = S at *
  have e : 4000 * S * (L + 1) = 4000 * (S * (L + 1) * 1) := by ring
  have hSX : S ≤ S * (L + 1) * 1 := by rw [mul_one]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hT0 : T0 ≤ T0 * (S * (L + 1) * 1) := Nat.le_mul_of_pos_right _ (by omega)
  rw [add_mul, add_mul]
  generalize T0 * (S * (L + 1) * 1) = TX at *
  generalize S * (L + 1) * 1 = X at *
  omega

end SubsetSumPartialMatch.SubsetSum.C32


/-!
# C32 part Y: the two programs never toss a coin
-/

namespace SubsetSumPartialMatch.SubsetSum.C32
open SubsetSumPartialMatch.SubsetSum
open SubsetSumPartialMatch.SubsetSum.BalanceStack

theorem tblB_noRand (l : List (ℕ × ℕ × ℤ)) : (tblB l).NoRand := by
  induction l with
  | nil => exact Block.noRand_skip
  | cons e l ih => exact Block.NoRand.seq (by unfold cellB; repeat' (first | exact Block.noRand_skip | apply Block.NoRand.seq | apply Block.NoRand.ite | apply Block.NoRand.while | apply noRand_forLoop | (apply Block.noRand_instr; intro d h; cases h) | (apply Block.noRand_straight; intro d; simp [rd, wr]))) ih

theorem bodyAL_noRand (c B : ℕ) (rowOf : ℕ → List (ℕ × ℤ)) : (bodyAL c B rowOf).NoRand := by
  unfold bodyAL preB powB digB digBody loopL bodyL
  repeat' (first
    | exact Block.noRand_skip
    | apply Block.NoRand.seq
    | apply Block.NoRand.ite
    | apply Block.NoRand.while
    | apply noRand_forLoop
    | (apply Block.noRand_instr; intro d h; cases h)
    | (apply Block.noRand_straight; intro d; simp [rd, wr]))
  all_goals exact tblB_noRand _

theorem bodyAR_noRand (c B : ℕ) (rowOf : ℕ → List (ℕ × ℤ)) : (bodyAR c B rowOf).NoRand := by
  unfold bodyAR preB powB digB digBody
  repeat' (first
    | exact Block.noRand_skip
    | apply Block.NoRand.seq
    | apply Block.NoRand.ite
    | apply Block.NoRand.while
    | apply noRand_forLoop
    | (apply Block.noRand_instr; intro d h; cases h)
    | (apply Block.noRand_straight; intro d; simp [rd, wr]))
  all_goals exact tblB_noRand _

theorem progL_det (c : ℕ) (C0 : LinCircuit (BinStr (2 * c)) (PMCol (2 * c) (1 / 2))) :
    Deterministic (progL c C0) := (harness_noRand (bodyAL_noRand _ _ _)).toProgram

theorem progR_det (c : ℕ) (C0 : LinCircuit (BinStr (2 * c)) (PMCol (2 * c) (1 / 2))) :
    Deterministic (progR c C0) := (harness_noRand (bodyAR_noRand _ _ _)).toProgram

end SubsetSumPartialMatch.SubsetSum.C32


