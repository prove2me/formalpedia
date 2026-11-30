-- Prove2me | Definitions.hex_c4.hex_3f.Def_HRC_CORE3
-- name    : HRC_CORE3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T17:03:16.096159+00:00
-- url     : https://prove2.me/theorems/c43fe4f1-92f1-55c9-aab6-df8e1ddf8726
-- title:
--   Hypergraph recovery library, part CORE3 (CORE)
-- statement:
--   Part `HRC_CORE3` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.CORE.K2Inst`: CORE / K2Inst — the k = 2 component (K2, Theorem D.1) in the register convention and its contract
--
--   It builds on the parts `HRC_CORE2`, `HRC_K22`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Mathlib
import Definitions.hex_a3.hex_e4.Def_HRC_CORE2
import Definitions.hex_d0.hex_ec.Def_HRC_K22

section
open PunctSketch
namespace HypRecov.CORE
open HypRecov.ALG HypRecov.PR HypRecov.AGM HypRecov.GF HypRecov.FIN HypRecov.K2 Finset
theorem blk_bitsOf {T B : ℕ} (ω : Fin (T * B) → Fin 2) (t : Fin T) :
    blk B t.val (bitsOf ω) = bitsOf (coinBlock T B ω t) := by
  have ht := t.isLt
  have hle : t.val * B + B ≤ T * B := by nlinarith
  apply List.ext_getElem
  · simp [blk, length_bitsOf]; omega
  · intro j h1 h2
    simp only [blk, List.getElem_take, List.getElem_drop]
    simp [bitsOf, coinBlock]
    rfl
theorem primeL_bits (P : ℕ) (w : Fin (primeTrials P finS * primeBits P) → Fin 2) :
    primeL P (bitsOf w) = finPrime P (coinBlock (primeTrials P finS) (primeBits P) w) := by
  unfold primeL finPrime
  congr 1
  funext i j
  have hlt := block_index_lt i j
  rw [getD_bitsOf w _ hlt]
  exact fin2_ite _
theorem primeL_bitsK (n r : ℕ) (w : Fin (nPK n r) → Fin 2) :
    primeL (k2P n r) (bitsOf w) =
      finPrime (k2P n r) (coinBlock (primeTrials (k2P n r) finS) (primeBits (k2P n r)) w) :=
  primeL_bits (k2P n r) w
theorem primeL_bitsF (n r : ℕ) (w : Fin (nPF n r) → Fin 2) :
    primeL (k2PF n r) (bitsOf w) =
      finPrime (k2PF n r) (coinBlock (primeTrials (k2PF n r) finS) (primeBits (k2PF n r)) w) :=
  primeL_bits (k2PF n r) w
theorem primeL_prime (P : ℕ) (ρ : List Bool) : (primeL P ρ).Prime := by
  unfold primeL; exact pickPrime_prime _ _ _ _
def colEq (L n c : ℕ) : (Fin (L * (n * c)) → Fin 2) ≃ (Fin L → Fin n → Fin (2 ^ c)) :=
  (coinBlockEquiv (Fin 2) L (n * c)).trans
    (Equiv.piCongrRight fun _ => (coinBlockEquiv (Fin 2) n c).trans
      (Equiv.piCongrRight fun _ => finFunctionFinEquiv))
def sdEq (L h m : ℕ) : (Fin (L * (h * m)) → Fin 2) ≃ (Fin L → Fin h → (Fin m → Fin 2)) :=
  (coinBlockEquiv (Fin 2) L (h * m)).trans (Equiv.piCongrRight fun _ => coinBlockEquiv (Fin 2) h m)
theorem colL_bits (n r : ℕ) (x : Fin (nCol n r) → Fin 2) :
    colL n r (bitsOf x) = colOf (colEq (k2L n r) n (k2c r) x) := by
  unfold colL colOf
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  apply List.ext_getElem (by simp)
  intro a g1 g2
  simp only [List.length_map, List.length_range] at g1
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  have hb1 := blk_bitsOf (T := k2L n r) (B := n * k2c r) x ⟨i, h1⟩
  have hb2 := blk_bitsOf (T := n) (B := k2c r) (coinBlock (k2L n r) (n * k2c r) x ⟨i, h1⟩) ⟨a, g1⟩
  erw [hb1, hb2, natOfBits_bitsOf_eq_equiv]
  rfl
theorem seedL_bits (n r : ℕ) (x : Fin (nSd n r) → Fin 2) :
    seedL n r (bitsOf x) = seedOf (sdEq (k2L n r) (k2h r) (k2m n (k2B n r) (k2P n r)) x) := by
  unfold seedL seedOf
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  apply List.ext_getElem (by simp)
  intro c g1 g2
  simp only [List.length_map, List.length_range] at g1
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  have hb1 := blk_bitsOf (T := k2L n r) (B := k2h r * k2m n (k2B n r) (k2P n r)) x ⟨i, h1⟩
  have hb2 := blk_bitsOf (T := k2h r) (B := k2m n (k2B n r) (k2P n r))
    (coinBlock (k2L n r) (k2h r * k2m n (k2B n r) (k2P n r)) x ⟨i, h1⟩) ⟨c, g1⟩
  erw [hb1, hb2]
  rfl
section regs
variable {p : ℕ} {ι : Type*}
theorem fEntryU_sum (T : Finset ι) (f : ι → ZMod p) (W : ι → ℕ → ℕ → ZMod p) (n l : ℕ) (U : List ℕ)
    (seeds : List (List (List Bool))) (a φ ρ j c : ℕ) :
    fEntryU p n l U seeds (fun u v => ∑ b ∈ T, f b * W b u v) a φ ρ j c =
      ∑ b ∈ T, f b * fEntryU p n l U seeds (W b) a φ ρ j c := by
  unfold fEntryU
  have : inc n U (fun u v => ∑ b ∈ T, f b * W b u v) a =
      fun i => ∑ b ∈ T, f b * inc n U (W b) a i := funext (inc_sum T f W n _ a)
  rw [this, meas_sum, triC_sum]
theorem inc_congrU {n : ℕ} {U : List ℕ} (hU : ∀ u ∈ U, u < n) {W W' : ℕ → ℕ → ZMod p}
    (hW : ∀ u v, u < n → v < n → W u v = W' u v) (a : ℕ) : inc n U W a = inc n U W' a := by
  funext i
  unfold inc
  by_cases h : i / n < i % n ∧ i / n ∈ U ∧ i % n ∈ U
  · rw [if_pos h, if_pos h, hW _ _ (hU _ h.2.1) (hU _ h.2.2)]
  · rw [if_neg h, if_neg h]
theorem fEntryU_congr {n l : ℕ} {U : List ℕ} (hU : ∀ u ∈ U, u < n) (seeds : List (List (List Bool)))
    {W W' : ℕ → ℕ → ZMod p} (hW : ∀ u v, u < n → v < n → W u v = W' u v) (a φ ρ j c : ℕ) :
    fEntryU p n l U seeds W a φ ρ j c = fEntryU p n l U seeds W' a φ ρ j c := by
  unfold fEntryU; rw [inc_congrU hU hW]
end regs
theorem mem_sampU {n : ℕ} {col : List (List ℕ)} {i c a : ℕ} (h : a ∈ sampU n col i c) :
    a < n ∧ colAt col i a = c := by
  unfold sampU at h
  rw [List.mem_filter, List.mem_range, beq_iff_eq] at h
  exact h
theorem sampU_lt {n : ℕ} (col : List (List ℕ)) (i c : ℕ) : ∀ u ∈ sampU n col i c, u < n :=
  fun _ hu => (mem_sampU hu).1
theorem cast_getD_valsK {p : ℕ} [NeZero p] (n r q l Lφ B S L D1 : ℕ) (col : List (List ℕ))
    (seedBits : List (List (List Bool))) (y : Finset (Fin n) → ℤ) {i a φ ρ j c : ℕ}
    (hi : i < L) (ha : a < n) (hφ : φ < Lφ) (hρ : ρ < B) (hj : j < D1) (hc : c < 3) :
    (((valsOf q (List.replicate (L * n * Lφ * B * D1 * 3) p)
        (fun i A => (gK p n r q l Lφ B S D1 col seedBits i A).val) y).getD
          (fIdx Lφ B D1 (i * n + a) φ ρ j c) 0 : ℕ) : ZMod p) =
      fEntryU p n l (sampU n col i (colAt col i a)) (sampSeeds Lφ B S seedBits i (colAt col i a))
        (pairW p r q n y) a φ ρ j c := by
  have hia : i * n + a < L * n := lt_mul_aux hi ha
  have hlt := fIdx_lt (n := L * n) hia hφ hρ hj hc
  have hmd : (List.replicate (L * n * Lφ * B * D1 * 3) p).getD (fIdx Lφ B D1 (i * n + a) φ ρ j c) 1
      = p := by
    simp [List.getD_eq_getElem?_getD, hlt]
  obtain ⟨d1, d2, d3, d4, d5⟩ := fIdx_decode (a := i * n + a) hφ hρ hj hc
  obtain ⟨e1, e2⟩ := divmod_aux (x := i) ha
  rw [getD_valsOf _ _ _ _ (by simpa using hlt), hmd, cast_regV, Int.cast_sum,
    fEntryU_congr (sampU_lt col _ _) _ (fun u v hu hv => pairW_eq p r q n y u v hu hv),
    fEntryU_sum]
  refine Finset.sum_congr rfl fun Bs _ => ?_
  have hg : gK p n r q l Lφ B S D1 col seedBits (fIdx Lφ B D1 (i * n + a) φ ρ j c) (canon Bs) =
      pairInv p r q * fEntryU p n l (sampU n col i (colAt col i a))
        (sampSeeds Lφ B S seedBits i (colAt col i a)) (indW p (canon Bs)) a φ ρ j c := by
    unfold gK; rw [d1, d2, d3, d4, d5, e1, e2]
  split_ifs
  · rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, hg]; ring
  · simp
theorem unflatK_vals {p : ℕ} [NeZero p] (n r q l Lφ B S L h : ℕ) (col : List (List ℕ))
    (seedBits : List (List (List Bool))) (y : Finset (Fin n) → ℤ) :
    unflatK p n L h Lφ B (d l + 1) col (valsOf q (List.replicate (L * n * Lφ * B * (d l + 1) * 3) p)
        (fun i A => (gK p n r q l Lφ B S (d l + 1) col seedBits i A).val) y) =
      k2Regs p n l Lφ B S L h col seedBits (pairW p r q n y) := by
  unfold unflatK k2Regs vertexRegs measRows
  apply List.map_congr_left; intro i hi
  apply List.map_congr_left; intro c _
  apply List.map_congr_left; intro a ha
  obtain ⟨han, hca⟩ := mem_sampU ha
  apply List.map_congr_left; intro φ hφ
  apply List.map_congr_left; intro ρ hρ
  apply List.map_congr_left; intro j hj
  rw [List.mem_range] at hi hφ hρ hj
  have e0 := cast_getD_valsK (p := p) n r q l Lφ B S L (d l + 1) col seedBits y (c := 0) hi han hφ hρ hj
    (by norm_num)
  have e1 := cast_getD_valsK (p := p) n r q l Lφ B S L (d l + 1) col seedBits y (c := 1) hi han hφ hρ hj
    (by norm_num)
  have e2 := cast_getD_valsK (p := p) n r q l Lφ B S L (d l + 1) col seedBits y (c := 2) hi han hφ hρ hj
    (by norm_num)
  rw [hca] at e0 e1 e2
  have i1 : fIdx Lφ B (d l + 1) (i * n + a) φ ρ j 0 + 1 = fIdx Lφ B (d l + 1) (i * n + a) φ ρ j 1 := by
    unfold fIdx; omega
  have i2 : fIdx Lφ B (d l + 1) (i * n + a) φ ρ j 0 + 2 = fIdx Lφ B (d l + 1) (i * n + a) φ ρ j 2 := by
    unfold fIdx; omega
  simp only [triOf]
  rw [i1, i2, e0, e1, e2]
  simp [fEntryU, triC]
theorem k2DecL_eq (n r : ℕ) (ρ : List Bool) (y : Finset (Fin n) → ℤ) :
    k2DecL n r ρ (valsOf 2 (k2Md n r ρ) (k2G n r ρ) y) =
      k2OutP n r y (colL n r (cb1 n r ρ)) (seedL n r (cb3 n r ρ)) (primeL (k2P n r) (cb2 n r ρ))
        (primeL (k2PF n r) (cb4 n r ρ)) (cutSeeds (agmL n) (k2BF n) (k2S n (k2PF n r)) (cb5 n r ρ)) := by
  have : NeZero (primeL (k2P n r) (cb2 n r ρ)) := ⟨(primeL_prime _ _).ne_zero⟩
  have : NeZero (primeL (k2PF n r) (cb4 n r ρ)) := ⟨(primeL_prime _ _).ne_zero⟩
  unfold k2DecL k2Md k2G k2OutP
  rw [show catG (nRK n r) = catG (List.replicate (nRK n r) (primeL (k2P n r) (cb2 n r ρ))).length by
    simp, valsOf_append, List.take_left' (by simp [length_valsOf]),
    List.drop_left' (by simp [length_valsOf])]
  unfold nRK nRF finD1
  rw [unflatK_vals, unflat_vals]
  rfl
theorem cb_split (n r : ℕ) (b1 b2 b3 b4 b5 : List Bool) (h1 : b1.length = nCol n r)
    (h2 : b2.length = nPK n r) (h3 : b3.length = nSd n r) (h4 : b4.length = nPF n r) :
    cb1 n r (b1 ++ (b2 ++ (b3 ++ (b4 ++ b5)))) = b1 ∧ cb2 n r (b1 ++ (b2 ++ (b3 ++ (b4 ++ b5)))) = b2 ∧
      cb3 n r (b1 ++ (b2 ++ (b3 ++ (b4 ++ b5)))) = b3 ∧
        cb4 n r (b1 ++ (b2 ++ (b3 ++ (b4 ++ b5)))) = b4 ∧
          cb5 n r (b1 ++ (b2 ++ (b3 ++ (b4 ++ b5)))) = b5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold cb1; exact List.take_left' h1
  · unfold cb2; rw [List.drop_left' h1]; exact List.take_left' h2
  · unfold cb3; rw [List.drop_left' h1, List.drop_left' h2]; exact List.take_left' h3
  · unfold cb4; rw [List.drop_left' h1, List.drop_left' h2, List.drop_left' h3]
    exact List.take_left' h4
  · unfold cb5; rw [List.drop_left' h1, List.drop_left' h2, List.drop_left' h3]
    exact List.drop_left' h4
def k2Comp (n r : ℕ) : K2C n r where
  N := k2N n r
  md := k2Md n r
  g := k2G n r
  dec := k2DecL n r
  md_pos := by
    intro ρ m hm
    unfold k2Md at hm
    simp only [List.mem_append] at hm
    rcases hm with h | h <;> rw [List.eq_of_mem_replicate h] <;> exact (primeL_prime _ _).pos
def k2Eq (n r : ℕ) : (Fin (k2N n r) → Fin 2) ≃ K2Ω n r :=
  ((splitAppendEquiv (Fin 2) (nCol n r) _).trans
    (Equiv.prodCongr (colEq (k2L n r) n (k2c r))
      ((splitAppendEquiv (Fin 2) (nPK n r) _).trans
        (Equiv.prodCongr (coinBlockEquiv (Fin 2) _ _)
          ((splitAppendEquiv (Fin 2) (nSd n r) _).trans
            (Equiv.prodCongr (sdEq (k2L n r) (k2h r) (k2m n (k2B n r) (k2P n r)))
              ((splitAppendEquiv (Fin 2) (nPF n r) (nSF n r)).trans
                (Equiv.prodCongr (coinBlockEquiv (Fin 2) _ _) (Equiv.refl _))))))))).trans
  { toFun := fun x => ((x.1, (x.2.1, x.2.2.1)), x.2.2.2)
    invFun := fun y => (y.1.1, (y.1.2.1, (y.1.2.2, y.2)))
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
theorem bits5 (a b c d e : ℕ) (ω : Fin (a + (b + (c + (d + e)))) → Fin 2) :
    bitsOf ω = bitsOf (splitAppend a _ ω).1 ++ (bitsOf (splitAppend b _ (splitAppend a _ ω).2).1 ++
      (bitsOf (splitAppend c _ (splitAppend b _ (splitAppend a _ ω).2).2).1 ++
        (bitsOf (splitAppend d e (splitAppend c _ (splitAppend b _ (splitAppend a _ ω).2).2).2).1 ++
          bitsOf (splitAppend d e (splitAppend c _ (splitAppend b _ (splitAppend a _ ω).2).2).2).2))) := by
  rw [bitsOf_split a _ ω, bitsOf_split b _ (splitAppend a _ ω).2,
    bitsOf_split c _ (splitAppend b _ (splitAppend a _ ω).2).2,
    bitsOf_split d e (splitAppend c _ (splitAppend b _ (splitAppend a _ ω).2).2).2]
theorem k2DecL_coins (n r : ℕ) (σ : List (Finset (Fin n) × ℤ)) (ω : Fin (k2N n r) → Fin 2) :
    k2DecL n r (bitsOf ω) (valsOf 2 (k2Md n r (bitsOf ω)) (k2G n r (bitsOf ω)) (net σ)) =
      k2Out n r σ (k2Eq n r ω) := by
  have hb : @bitsOf (k2N n r) ω = _ := bits5 (nCol n r) (nPK n r) (nSd n r) (nPF n r) (nSF n r) ω
  set w1 := splitAppend (nCol n r) (nPK n r + (nSd n r + (nPF n r + nSF n r))) ω with hw1
  set w2 := splitAppend (nPK n r) (nSd n r + (nPF n r + nSF n r)) w1.2 with hw2
  set w3 := splitAppend (nSd n r) (nPF n r + nSF n r) w2.2 with hw3
  set w4 := splitAppend (nPF n r) (nSF n r) w3.2 with hw4
  obtain ⟨c1, c2, c3, c4, c5⟩ := cb_split n r (bitsOf w1.1) (bitsOf w2.1) (bitsOf w3.1) (bitsOf w4.1)
    (bitsOf w4.2) (length_bitsOf _) (length_bitsOf _) (length_bitsOf _) (length_bitsOf _)
  rw [k2DecL_eq, hb, c1, c2, c3, c4, c5, colL_bits n r w1.1, seedL_bits n r w3.1,
    primeL_bitsK n r w2.1, primeL_bitsF n r w4.1]
  rfl
theorem qid_two {r : ℕ} (hr : 2 ≤ r) : qid r 2 = 2 := by
  unfold qid
  have : Nat.clog 2 2 = 1 := by decide
  omega
theorem k2_spec {n r : ℕ} (hr : 2 ≤ r) : K2Spec (k2Comp n r) (1 / 8) := by
  intro E hE σ hσ
  rw [qid_two hr] at hσ
  simp only [qid_two hr]
  calc coinProb (fun ω : Fin (k2N n r) → Fin 2 => k2DecL n r (bitsOf ω)
        (valsOf 2 (k2Md n r (bitsOf ω)) (k2G n r (bitsOf ω)) (net σ)) ≠ canonOut E 2)
      = coinProb (fun ω : Fin (k2N n r) → Fin 2 => k2Out n r σ (k2Eq n r ω) ≠ canonOut E 2) := by
        apply coinProb_congr; intro ω; rw [k2DecL_coins]
    _ = coinProb (fun x : K2Ω n r => k2Out n r σ x ≠ canonOut E 2) :=
        coinProb_comp_equiv (k2Eq n r) (fun x => k2Out n r σ x ≠ canonOut E 2)
    _ ≤ 1 / 8 := k2Dec_prob hr E hE σ hσ
end HypRecov.CORE

end


