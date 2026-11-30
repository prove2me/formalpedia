-- Prove2me | Definitions.hex_74.hex_4d.Def_HRC_ORC1
-- name    : HRC_ORC1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T16:25:29.325398+00:00
-- url     : https://prove2.me/theorems/744d4725-83eb-5fc0-aefc-55a2deea1a6e
-- title:
--   Hypergraph recovery library, part ORC1 (capped-cut oracle)
-- statement:
--   Part `HRC_ORC1` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   **Component ORC (capped-cut oracle).** This part contains modules of a component that, as a whole (possibly spread over several parts), provides the following. The capped-cut oracle: register layout, register values, the oracle query and its deterministic properties, per-query agreement with the ideal oracle with high probability, and explicit size bounds of the layout.
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.ORC.Layout`: ORC/Layout — register layout of the capped-cut oracle (computable)
--
--   - `Solutions.ORC.Regs`: ORC/Regs — register values of the oracle layout
--
--   - `Solutions.ORC.Size`: ORC/Size — explicit size bounds of the oracle layout
--
--   It builds on the parts `HRC_ALG2`, `HRC_VER1`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf; Appendix A.6 and Appendix E

import Mathlib
import Definitions.hex_f5.hex_e2.Def_HypRecov_qid
import Definitions.hex_0a.hex_e1.Def_HRC_ALG2
import Definitions.hex_86.hex_3a.Def_HRC_VER1

section
namespace HypRecov.ORC
open HypRecov.ALG HypRecov.MEAS HypRecov.SYN HypRecov.GF HypRecov.PR
def qv (r k : ℕ) : ℕ := VER.qOf r (k - 1)
def Fd (n r : ℕ) : ℕ := d (levB n r)
def nSyn (n r k : ℕ) : ℕ := n * (2 * (k - 1)) * Fd n r
def synIdx (n r k v j t : ℕ) : ℕ := (v * (2 * (k - 1)) + j) * Fd n r + t
def liftMod (r k : ℕ) : ℕ := 2 ^ (liftA r (qv r k) + 1)
@[irreducible] def verP (n r k Tq : ℕ) : ℕ := VER.Pver n r (k - 1) 1 (64 * Tq)
def pBits (n r k Tq : ℕ) : ℕ := primeBits (verP n r k Tq)
def pTrials (n r k Tq : ℕ) : ℕ := primeTrials (verP n r k Tq) (lenP (verP n r k Tq))
def nPrimeCoins (n r k Tq : ℕ) : ℕ := pTrials n r k Tq * pBits n r k Tq
def parBits (n r k Tq : ℕ) : ℕ := lenP (verP n r k Tq)
def nParCoins (n r k Tq : ℕ) : ℕ := qv r k * (n + 1) * parBits n r k Tq
def orcCoins (n r k Tq : ℕ) : ℕ := nPrimeCoins n r k Tq + nParCoins n r k Tq
def coinFn (ρ : List Bool) (off B t : ℕ) : Fin t → Fin B → Fin 2 :=
  fun i j => if ρ.getD (off + i.val * B + j.val) false then 1 else 0
@[irreducible] def orcPrime (n r k Tq : ℕ) (ρ : List Bool) : ℕ :=
  pickPrime (verP n r k Tq) (pBits n r k Tq) (pTrials n r k Tq) (coinFn ρ 0 (pBits n r k Tq) (pTrials n r k Tq))
instance orcPrime_fact (n r k Tq : ℕ) (ρ : List Bool) : Fact (orcPrime n r k Tq ρ).Prime :=
  ⟨by unfold orcPrime; exact pickPrime_prime _ _ _ _⟩
def parAt (p n r k Tq : ℕ) (ρ : List Bool) (t j : ℕ) : ZMod p :=
  ((natOfBits (bitsOf (coinFn ρ (nPrimeCoins n r k Tq + (t * (n + 1) + j) * parBits n r k Tq)
      (parBits n r k Tq) 1 0)) : ℕ) : ZMod p)
def thP (p n r k Tq : ℕ) (ρ : List Bool) : ℕ → ℕ → ZMod p :=
  fun t j => if t < qv r k ∧ j < n + 1 then parAt p n r k Tq ρ t j else 0
def toFinL (n : ℕ) (A : List ℕ) : List (Fin n) :=
  A.filterMap (fun i => if h : i < n then some ⟨i, h⟩ else none)
def iotaG (n r : ℕ) : G (levB n r) →+ (Fin (Fd n r) → ZMod 2) where
  toFun x := fun t => if x.1.getD t.val false then 1 else 0
  map_zero' := by
    funext t
    show (if (gfZero (levB n r)).getD t.val false then (1 : ZMod 2) else 0) = 0
    simp [gfZero]
  map_add' x y := by
    funext t
    show (if (gfAdd x.1 y.1).getD t.val false then (1 : ZMod 2) else 0) = _
    have hx := x.2; have hy := y.2
    have ht : t.val < x.1.length := by rw [hx]; exact t.2
    have ht' : t.val < y.1.length := by rw [hy]; exact t.2
    have key : (gfAdd x.1 y.1).getD t.val false = xor (x.1.getD t.val false) (y.1.getD t.val false) := by
      simp only [gfAdd]
      rw [List.getD_eq_getElem _ _ (by simp [ht, ht']), List.getD_eq_getElem _ _ ht,
        List.getD_eq_getElem _ _ ht', List.getElem_zipWith]
    rw [key]
    show _ = (if x.1.getD t.val false then (1 : ZMod 2) else 0) + (if y.1.getD t.val false then 1 else 0)
    cases x.1.getD t.val false <;> cases y.1.getD t.val false <;> decide
def fcF (n r v j : ℕ) (C : List (Fin n)) : G (levB n r) :=
  (gLD n r).fcValL r v j (C.map Fin.val)
def pvF (p n r k Tq : ℕ) (ρ : List Bool) (v : ℕ) (C : List (Fin n)) : ZMod p :=
  VER.PvL (thP p n r k Tq ρ) n (qv r k) v (C.map Fin.val)
def orcMd (n r k Tq : ℕ) (ρ : List Bool) : List ℕ :=
  List.replicate (nSyn n r k) (liftMod r k) ++ List.replicate n (orcPrime n r k Tq ρ)
def synG (n r k v j t : ℕ) (A : List ℕ) : ℕ :=
  if h : t < Fd n r then
    (gLiftL r (qv r k) (iotaG n r) (fcF n r v j) (toFinL n A) ⟨t, h⟩).val
  else 0
def verGP (p : ℕ) [Fact p.Prime] (n r k Tq : ℕ) (ρ : List Bool) (v : ℕ) (A : List ℕ) : ℕ :=
  (gOddL r (qv r k) (pvF p n r k Tq ρ v) (toFinL n A)).val
def verG (n r k Tq : ℕ) (ρ : List Bool) (v : ℕ) (A : List ℕ) : ℕ :=
  verGP (orcPrime n r k Tq ρ) n r k Tq ρ v A
def orcG (n r k Tq : ℕ) (ρ : List Bool) (i : ℕ) (A : List ℕ) : ℕ :=
  if i < nSyn n r k then
    synG n r k (i / Fd n r / (2 * (k - 1))) (i / Fd n r % (2 * (k - 1))) (i % Fd n r) A
  else verG n r k Tq ρ (i - nSyn n r k) A
noncomputable def regValOf {n : ℕ} (q m : ℕ) (g : List ℕ → ℕ) (y : Finset (Fin n) → ℤ) : ℕ :=
  ((∑ B : Finset (Fin n), y B * (if B.card = q then (g (canon B) : ℤ) else 0) : ℤ) : ZMod m).val
noncomputable def orcVals (n r k Tq : ℕ) (ρ : List Bool) (y : Finset (Fin n) → ℤ) : List ℕ :=
  (List.range (orcMd n r k Tq ρ).length).map fun i =>
    regValOf (qid r k) ((orcMd n r k Tq ρ).getD i 1) (orcG n r k Tq ρ i) y
end HypRecov.ORC

end
section
namespace HypRecov.ORC
open Finset HypRecov.ALG HypRecov.MEAS HypRecov.SYN HypRecov.GF HypRecov.PR
set_option linter.unusedSectionVars false
section Trunc
variable {α : Type*} [DecidableEq α] {M : Type*} [AddCommGroup M]
def trunc (f : Finset α → M) (q : ℕ) (C : Finset α) : M :=
  ∑ B ∈ C.powerset.filter (fun B => B.card ≤ q), mob f B
theorem mob_trunc (f : Finset α → M) (q : ℕ) (B : Finset α) :
    mob (trunc f q) B = if B.card ≤ q then mob f B else 0 := by
  apply mob_eq_of_sum
  intro C _
  unfold trunc
  rw [sum_filter]
theorem degLE_trunc (f : Finset α → M) (q : ℕ) : DegLE (trunc f q) q := by
  intro B hB
  rw [mob_trunc, if_neg (by omega)]
theorem trunc_eq_of_degLE {f : Finset α → M} {q : ℕ} (hf : DegLE f q) (C : Finset α) :
    trunc f q C = f C := sum_mob_filter f q hf C
theorem trunc_eq_of_card_le (f : Finset α → M) {q : ℕ} {C : Finset α} (hC : C.card ≤ q) :
    trunc f q C = f C := by
  unfold trunc
  rw [filter_true_of_mem, mob_inversion]
  intro B hB
  exact (card_le_card (mem_powerset.1 hB)).trans hC
theorem gLift_trunc {F : Type*} [AddCommGroup F] {ℓ : ℕ} (r q : ℕ) (ι : F →+ (Fin ℓ → ZMod 2))
    (f : Finset α → F) {A : Finset α} (hA : A.card ≤ q) :
    gLift r q ι (trunc f q) A = gLift r q ι f A := by
  unfold gLift
  refine sum_congr rfl fun B hB => ?_
  rw [mob_trunc, if_pos ((card_le_card (mem_powerset.1 hB)).trans hA)]
end Trunc
section RegSum
variable {n : ℕ}
theorem powersetCard_univ_eq_filter (q : ℕ) :
    (univ : Finset (Fin n)).powersetCard q = univ.filter (fun B => B.card = q) := by
  ext B; simp [mem_powersetCard]
theorem cast_regValOf {q m : ℕ} [NeZero m] (G : List ℕ → ZMod m) (y : Finset (Fin n) → ℤ) :
    ((regValOf q m (fun A => (G A).val) y : ℕ) : ZMod m)
      = ∑ B ∈ (univ : Finset (Fin n)).powersetCard q, y B • G (canon B) := by
  unfold regValOf
  rw [ZMod.natCast_zmod_val, Int.cast_sum, powersetCard_univ_eq_filter, sum_filter]
  refine sum_congr rfl fun B _ => ?_
  split_ifs
  · rw [Int.cast_mul, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  · simp
theorem lift_reg_sum {F : Type*} [AddCommGroup F] {ℓ : ℕ} {r q : ℕ} (hqr : q ≤ r)
    (ι : F →+ (Fin ℓ → ZMod 2)) (f : Finset (Fin n) → F) (hf : q = r ∨ DegLE f q)
    (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r) (y : Finset (Fin n) → ℤ)
    (hy : ∀ B : Finset (Fin n), B.card = q → y B = yOf r (indF E) B) :
    ∑ B ∈ (univ : Finset (Fin n)).powersetCard q, y B • gLift r q ι f B
      = ∑ e ∈ E, encHom (liftA r q) ι (f e) := by
  have h1 : ∑ B ∈ (univ : Finset (Fin n)).powersetCard q, y B • gLift r q ι f B
      = regLift r q ι (trunc f q) (indF E) := by
    unfold regLift
    refine sum_congr rfl fun B hB => ?_
    have hBq := (mem_powersetCard.1 hB).2
    rw [hy B hBq, gLift_trunc r q ι f hBq.le]
  rw [h1, regLift_indF hqr ι _ (degLE_trunc f q) E hE]
  refine sum_congr rfl fun e he => ?_
  congr 1
  rcases hf with h | h
  · exact trunc_eq_of_card_le f (by rw [hE e he, h])
  · exact trunc_eq_of_degLE h e
theorem odd_reg_sum {𝕜 : Type*} [Field 𝕜] {r q : ℕ} (hqr : q ≤ r) (hchar : (r.factorial : 𝕜) ≠ 0)
    (f : Finset (Fin n) → 𝕜) (hf : DegLE f q)
    (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r) (y : Finset (Fin n) → ℤ)
    (hy : ∀ B : Finset (Fin n), B.card = q → y B = yOf r (indF E) B) :
    ∑ B ∈ (univ : Finset (Fin n)).powersetCard q, y B • gOdd r q f B = ∑ e ∈ E, f e := by
  have h1 : ∑ B ∈ (univ : Finset (Fin n)).powersetCard q, y B • gOdd r q f B
      = regOdd r q f (indF E) := by
    unfold regOdd
    refine sum_congr rfl fun B hB => ?_
    rw [hy B (mem_powersetCard.1 hB).2]
  rw [h1, regOdd_indF hqr hchar f hf E hE]
end RegSum
section Bridge
variable {n : ℕ}
theorem mem_toFinL {A : List ℕ} {x : Fin n} : x ∈ toFinL n A ↔ x.val ∈ A := by
  unfold toFinL
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, hx⟩
    split_ifs at hx with h
    · cases hx; exact ha
  · intro hx
    exact ⟨x.val, hx, by simp [x.2]⟩
theorem nodup_toFinL {A : List ℕ} (hA : A.Nodup) : (toFinL n A).Nodup := by
  unfold toFinL
  refine hA.filterMap ?_
  intro a a' b ha ha'
  simp only [Option.mem_def] at ha ha'
  by_cases h : a < n
  · by_cases h' : a' < n
    · rw [dif_pos h] at ha; rw [dif_pos h'] at ha'
      have := (Option.some.inj ha).trans (Option.some.inj ha').symm
      exact congrArg Fin.val this
    · rw [dif_neg h'] at ha'; cases ha'
  · rw [dif_neg h] at ha; cases ha
theorem toFinset_toFinL_canon (B : Finset (Fin n)) : (toFinL n (canon B)).toFinset = B := by
  ext x
  rw [List.mem_toFinset, mem_toFinL, (VER.rep_canon B).mem_iff]
theorem nodup_toFinL_canon (B : Finset (Fin n)) : (toFinL n (canon B)).Nodup :=
  nodup_toFinL (VER.rep_canon B).1
theorem rep_map_val {C : List (Fin n)} (hC : C.Nodup) : VER.Rep n (C.map Fin.val) C.toFinset := by
  refine ⟨hC.map Fin.val_injective, fun i => ?_⟩
  simp only [List.mem_map, List.mem_toFinset]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
  · rintro ⟨h, hx⟩; exact ⟨_, hx, rfl⟩
def gamF (n r : ℕ) (w : Fin n) : G (levB n r) := (gLD n r).gam r w.val
theorem alphaL_rep {l : List ℕ} {e : Finset (Fin n)} (h : VER.Rep n l e) (r : ℕ) :
    (gLD n r).alphaL r l = alphaS (gamF n r) e := by
  unfold LabelData.alphaL alphaS
  exact h.sum_eq _
theorem fcValL_rep {l : List ℕ} {e : Finset (Fin n)} (h : VER.Rep n l e) (r j : ℕ) (v : Fin n) :
    (gLD n r).fcValL r v.val j l = fFC (gamF n r) v j e := by
  unfold LabelData.fcValL fFC
  by_cases hv : v ∈ e
  · rw [if_pos ((h.mem_iff v).2 hv), if_pos hv, alphaL_rep h]; rfl
  · rw [if_neg (fun h' => hv ((h.mem_iff v).1 h')), if_neg hv]
theorem fcF_eq (r v j : ℕ) (hv : v < n) {C : List (Fin n)} (hC : C.Nodup) :
    fcF n r v j C = fFC (gamF n r) ⟨v, hv⟩ j C.toFinset :=
  fcValL_rep (rep_map_val hC) r j ⟨v, hv⟩
theorem pvF_eq (p n r k Tq : ℕ) (ρ : List Bool) (v : ℕ) (hv : v < n) {C : List (Fin n)}
    (hC : C.Nodup) :
    pvF p n r k Tq ρ v C = VER.PvF (thP p n r k Tq ρ) (qv r k) ⟨v, hv⟩ C.toFinset :=
  VER.PvL_eq _ _ ⟨v, hv⟩ (rep_map_val hC)
end Bridge
section Arith
theorem length_orcMd (n r k Tq : ℕ) (ρ : List Bool) : (orcMd n r k Tq ρ).length = nSyn n r k + n := by
  simp [orcMd]
theorem synIdx_lt {n r k v j t : ℕ} (hv : v < n) (hj : j < 2 * (k - 1)) (ht : t < Fd n r) :
    synIdx n r k v j t < nSyn n r k := by
  unfold synIdx nSyn
  have h1 : v * (2 * (k - 1)) + j + 1 ≤ n * (2 * (k - 1)) := by
    have : (v + 1) * (2 * (k - 1)) ≤ n * (2 * (k - 1)) := Nat.mul_le_mul_right _ hv
    nlinarith
  have h2 : (v * (2 * (k - 1)) + j + 1) * Fd n r ≤ n * (2 * (k - 1)) * Fd n r :=
    Nat.mul_le_mul_right _ h1
  nlinarith
theorem synIdx_div {n r k v j t : ℕ} (hj : j < 2 * (k - 1)) (ht : t < Fd n r) :
    synIdx n r k v j t / Fd n r / (2 * (k - 1)) = v ∧ synIdx n r k v j t / Fd n r % (2 * (k - 1)) = j ∧
      synIdx n r k v j t % Fd n r = t := by
  have hF : 0 < Fd n r := by omega
  have hK : 0 < 2 * (k - 1) := by omega
  unfold synIdx
  have e1 : ((v * (2 * (k - 1)) + j) * Fd n r + t) / Fd n r = v * (2 * (k - 1)) + j := by
    rw [mul_comm _ (Fd n r), Nat.mul_add_div hF, Nat.div_eq_of_lt ht, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, mul_comm v, Nat.mul_add_div hK, Nat.div_eq_of_lt hj, add_zero]
  · rw [e1, mul_comm v, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  · rw [mul_comm _ (Fd n r), Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
theorem getD_orcVals {n r k Tq : ℕ} (ρ : List Bool) (y : Finset (Fin n) → ℤ) {i : ℕ}
    (hi : i < nSyn n r k + n) :
    (orcVals n r k Tq ρ y).getD i 0 =
      regValOf (qid r k) ((orcMd n r k Tq ρ).getD i 1) (orcG n r k Tq ρ i) y := by
  unfold orcVals
  rw [List.getD_eq_getElem _ _ (by simp [length_orcMd, hi])]
  simp
theorem getD_orcMd_syn {n r k Tq : ℕ} (ρ : List Bool) {i : ℕ} (hi : i < nSyn n r k) :
    (orcMd n r k Tq ρ).getD i 1 = liftMod r k := by
  unfold orcMd
  rw [List.getD_append _ _ _ _ (by simpa using hi)]
  simp [hi]
theorem getD_orcMd_ver {n r k Tq : ℕ} (ρ : List Bool) {v : ℕ} (hv : v < n) :
    (orcMd n r k Tq ρ).getD (nSyn n r k + v) 1 = orcPrime n r k Tq ρ := by
  unfold orcMd
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp [hv]
theorem getD_orcVals_syn {n r k Tq : ℕ} (ρ : List Bool) (y : Finset (Fin n) → ℤ) {v j t : ℕ}
    (hv : v < n) (hj : j < 2 * (k - 1)) (ht : t < Fd n r) :
    (orcVals n r k Tq ρ y).getD (synIdx n r k v j t) 0 =
      regValOf (qid r k) (liftMod r k) (synG n r k v j t) y := by
  have hlt := synIdx_lt hv hj ht
  rw [getD_orcVals ρ y (by omega), getD_orcMd_syn ρ hlt]
  obtain ⟨h1, h2, h3⟩ := synIdx_div (v := v) hj ht
  congr 1; funext A
  unfold orcG
  rw [if_pos hlt, h1, h2, h3]
theorem getD_orcVals_ver {n r k Tq : ℕ} (ρ : List Bool) (y : Finset (Fin n) → ℤ) {v : ℕ}
    (hv : v < n) :
    (orcVals n r k Tq ρ y).getD (nSyn n r k + v) 0 =
      regValOf (qid r k) (orcPrime n r k Tq ρ) (verG n r k Tq ρ v) y := by
  rw [getD_orcVals ρ y (by omega), getD_orcMd_ver ρ hv]
  congr 1; funext A
  unfold orcG
  rw [if_neg (by omega), Nat.add_sub_cancel_left]
end Arith
section SynRegs
variable {n r k : ℕ}
theorem qid_eq_qv {r k : ℕ} (hk : 1 ≤ k) : qid r k = qv r k := by
  unfold qid qv VER.qOf; rw [Nat.sub_add_cancel hk]
theorem degLE_fFC_q (hk : 1 ≤ k) (v : Fin n) {j : ℕ} (hj : j < 2 * (k - 1)) :
    qv r k = r ∨ DegLE (fFC (gamF n r) v j) (qv r k) := by
  rw [← qid_eq_qv hk]
  unfold qid
  by_cases h : r ≤ 1 + Nat.clog 2 k
  · left; exact min_eq_left h
  · right
    rw [min_eq_right (by omega)]
    exact (degLE_fFC_clog (gamF n r) v k j hj).mono (by omega)
theorem cast_synReg {Tq : ℕ} (hk : 1 ≤ k) (ρ : List Bool) (E : Finset (Finset (Fin n)))
    (hE : ∀ e ∈ E, e.card = r) (y : Finset (Fin n) → ℤ)
    (hy : ∀ B : Finset (Fin n), B.card = qid r k → y B = yOf r (indF E) B)
    {v j t : ℕ} (hv : v < n) (hj : j < 2 * (k - 1)) (ht : t < Fd n r) :
    (((orcVals n r k Tq ρ y).getD (synIdx n r k v j t) 0 : ℕ) : ZMod (2 ^ (liftA r (qv r k) + 1)))
      = encHom (liftA r (qv r k)) (iotaG n r) (∑ e ∈ E, fFC (gamF n r) ⟨v, hv⟩ j e) ⟨t, ht⟩ := by
  rw [getD_orcVals_syn ρ y hv hj ht, qid_eq_qv hk]
  rw [qid_eq_qv hk] at hy
  have hg : synG n r k v j t = fun A =>
      (gLiftL r (qv r k) (iotaG n r) (fcF n r v j) (toFinL n A) ⟨t, ht⟩).val := by
    funext A; unfold synG; rw [dif_pos ht]
  rw [hg, liftMod, cast_regValOf (fun A => gLiftL r (qv r k) (iotaG n r) (fcF n r v j) (toFinL n A) ⟨t, ht⟩) y]
  have hB : ∀ B : Finset (Fin n), gLiftL r (qv r k) (iotaG n r) (fcF n r v j) (toFinL n (canon B))
      = gLift r (qv r k) (iotaG n r) (fFC (gamF n r) ⟨v, hv⟩ j) B := by
    intro B
    rw [gLiftL_eq r (qv r k) (iotaG n r) (fcF n r v j) (fFC (gamF n r) ⟨v, hv⟩ j) _
      (nodup_toFinL_canon B) (fun C hC => fcF_eq r v j hv ((nodup_toFinL_canon B).sublist hC)),
      toFinset_toFinL_canon]
  simp only [hB]
  have hqr : qv r k ≤ r := min_le_left _ _
  have := lift_reg_sum hqr (iotaG n r) (fFC (gamF n r) ⟨v, hv⟩ j) (degLE_fFC_q hk ⟨v, hv⟩ hj) E hE y hy
  rw [map_sum, ← this, Finset.sum_apply]
  rfl
theorem orcVals_syn_ne_zero_iff {Tq : ℕ} (hk : 1 ≤ k) (ρ : List Bool) (E : Finset (Finset (Fin n)))
    (hE : ∀ e ∈ E, e.card = r) (y : Finset (Fin n) → ℤ)
    (hy : ∀ B : Finset (Fin n), B.card = qid r k → y B = yOf r (indF E) B)
    {v j t : ℕ} (hv : v < n) (hj : j < 2 * (k - 1)) (ht : t < Fd n r) :
    (orcVals n r k Tq ρ y).getD (synIdx n r k v j t) 0 ≠ 0 ↔
      (∑ e ∈ E, fFC (gamF n r) ⟨v, hv⟩ j e).1.getD t false = true := by
  have hc := cast_synReg (Tq := Tq) hk ρ E hE y hy hv hj ht
  have hval : (orcVals n r k Tq ρ y).getD (synIdx n r k v j t) 0 =
      ((encHom (liftA r (qv r k)) (iotaG n r) (∑ e ∈ E, fFC (gamF n r) ⟨v, hv⟩ j e) ⟨t, ht⟩)).val := by
    rw [← hc]; symm; apply ZMod.val_natCast_of_lt
    rw [getD_orcVals_syn ρ y hv hj ht]; unfold regValOf
    have : NeZero (liftMod r k) := ⟨by unfold liftMod; positivity⟩
    exact ZMod.val_lt _
  rw [hval, Ne, ZMod.val_eq_zero, ← Ne, encHom_ne_zero_iff]
  show (if _ then (1 : ZMod 2) else 0) ≠ 0 ↔ _
  split_ifs with h
  · exact iff_of_true one_ne_zero h
  · exact iff_of_false (fun h0 => h0 rfl) h
end SynRegs
section VerRegs
variable {n r k : ℕ}
theorem factorial_ne_zero_zmod {p r : ℕ} [Fact p.Prime] (h : r < p) : (r.factorial : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  have := (Nat.Prime.dvd_factorial (Fact.out : p.Prime)).1 hd
  omega
theorem cast_verReg {Tq : ℕ} (hk : 1 ≤ k) (ρ : List Bool) (hrp : r < orcPrime n r k Tq ρ) (hq : 2 ≤ qv r k)
    (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r) (y : Finset (Fin n) → ℤ)
    (hy : ∀ B : Finset (Fin n), B.card = qid r k → y B = yOf r (indF E) B) (v : Fin n) :
    (((orcVals n r k Tq ρ y).getD (nSyn n r k + v.val) 0 : ℕ) : ZMod (orcPrime n r k Tq ρ))
      = VER.regF (thP (orcPrime n r k Tq ρ) n r k Tq ρ) (qv r k) E v := by
  rw [getD_orcVals_ver ρ y v.2, qid_eq_qv hk]
  rw [qid_eq_qv hk] at hy
  unfold verG verGP
  rw [cast_regValOf (fun A => gOddL r (qv r k) (pvF (orcPrime n r k Tq ρ) n r k Tq ρ v.val) (toFinL n A)) y]
  have hB : ∀ B : Finset (Fin n),
      gOddL r (qv r k) (pvF (orcPrime n r k Tq ρ) n r k Tq ρ v.val) (toFinL n (canon B))
      = gOdd r (qv r k) (VER.PvF (thP (orcPrime n r k Tq ρ) n r k Tq ρ) (qv r k) v) B := by
    intro B
    rw [gOddL_eq r (qv r k) _ (VER.PvF (thP (orcPrime n r k Tq ρ) n r k Tq ρ) (qv r k) v) _
      (nodup_toFinL_canon B) (fun C hC => pvF_eq _ n r k Tq ρ v.val v.2 ((nodup_toFinL_canon B).sublist hC)),
      toFinset_toFinL_canon]
  simp only [hB]
  exact odd_reg_sum (min_le_left _ _) (factorial_ne_zero_zmod hrp) _ (VER.PvF_degLE _ hq v) E hE y hy
end VerRegs
end HypRecov.ORC

end
section
namespace HypRecov.ORC
open HypRecov.ALG HypRecov.MEAS HypRecov.SYN HypRecov.GF HypRecov.PR
theorem Fd_le (n r : ℕ) : Fd n r ≤ (3 * Nat.log2 n + 6) * (6 * r + 1) := by
  unfold Fd
  rw [d_eq_mul (levA_le_levB n r)]
  have h1 : d (levA n) ≤ 3 * Nat.log2 n + 6 := by
    have := d_gfLevel_le (Nat.log2 n + 1); unfold levA; omega
  have h2 : 3 ^ (levB n r - levA n) ≤ 6 * r + 1 := by
    have h3 : levB n r - levA n = gfLevel (4 * r) := by unfold levB; omega
    have := d_gfLevel_le (4 * r)
    rw [h3]; unfold d at this; omega
  exact Nat.mul_le_mul h1 h2
theorem liftMod_le {r : ℕ} (k : ℕ) (hr : 1 ≤ r) : liftMod r k ≤ 2 * r := by
  unfold liftMod
  have h := liftA_le_log r (qv r k) (min_le_left _ _)
  have h2 : 2 ^ Nat.log 2 r ≤ r := Nat.pow_log_le_self 2 (by omega)
  calc 2 ^ (liftA r (qv r k) + 1) = 2 * 2 ^ liftA r (qv r k) := by ring
    _ ≤ 2 * 2 ^ Nat.log 2 r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h)
    _ ≤ 2 * r := by omega
theorem verP_le (n r k Tq : ℕ) :
    verP n r k Tq ≤ 2 ^ 22 * (VER.Yv n r (k - 1) 1 (64 * Tq) + 1) ^ 2 := by
  unfold verP; exact VER.Pver_le _ _ _ _ _
theorem lenP_verP (n r k Tq : ℕ) :
    lenP (verP n r k Tq) = 2 * (Nat.log 2 (VER.Yv n r (k - 1) 1 (64 * Tq)) + 1) + 23 := by
  unfold verP VER.Pver; rw [VER.lenP_two_pow]
theorem orcPrime_lt (n r k Tq : ℕ) (ρ : List Bool) : orcPrime n r k Tq ρ < 4 * verP n r k Tq := by
  have h := pickPrime_mem (verP n r k Tq) (pBits n r k Tq) (pTrials n r k Tq)
    (by unfold verP VER.Pver; exact Nat.one_le_two_pow) (coinFn ρ 0 (pBits n r k Tq) (pTrials n r k Tq))
  unfold orcPrime; exact h.2
theorem pBits_le_lenP (P : ℕ) : primeBits P ≤ lenP P := by
  unfold primeBits lenP
  have := Nat.log_mono_right (b := 2) (show 3 * P ≤ 4 * P by omega)
  omega
theorem orcCoins_le (n r k Tq : ℕ) :
    orcCoins n r k Tq ≤ 6 * lenP (verP n r k Tq) ^ 3 + r * (n + 1) * lenP (verP n r k Tq) := by
  unfold orcCoins nPrimeCoins nParCoins pTrials pBits parBits primeTrials
  have h1 := pBits_le_lenP (verP n r k Tq)
  have h2 : qv r k ≤ r := min_le_left _ _
  set L := lenP (verP n r k Tq)
  have h3 : 6 * L * L * primeBits (verP n r k Tq) ≤ 6 * L ^ 3 := by
    calc 6 * L * L * primeBits (verP n r k Tq) ≤ 6 * L * L * L := Nat.mul_le_mul_left _ h1
      _ = 6 * L ^ 3 := by ring
  have h4 : qv r k * (n + 1) * L ≤ r * (n + 1) * L :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
  omega
theorem length_orcVals (n r k Tq : ℕ) (ρ : List Bool) (y : Finset (Fin n) → ℤ) :
    (orcVals n r k Tq ρ y).length = nSyn n r k + n := by
  simp [orcVals, length_orcMd]
theorem orcMd_pos (n r k Tq : ℕ) (ρ : List Bool) {i : ℕ} (hi : i < nSyn n r k + n) :
    0 < (orcMd n r k Tq ρ).getD i 1 := by
  by_cases h : i < nSyn n r k
  · rw [getD_orcMd_syn ρ h]; unfold liftMod; positivity
  · obtain ⟨v, rfl⟩ : ∃ v, i = nSyn n r k + v := ⟨i - nSyn n r k, by omega⟩
    rw [getD_orcMd_ver ρ (by omega)]
    exact (orcPrime_fact n r k Tq ρ).out.pos
theorem orcVals_lt (n r k Tq : ℕ) (ρ : List Bool) (y : Finset (Fin n) → ℤ) {i : ℕ}
    (hi : i < nSyn n r k + n) :
    (orcVals n r k Tq ρ y).getD i 0 < (orcMd n r k Tq ρ).getD i 1 := by
  rw [getD_orcVals ρ y hi]
  unfold regValOf
  have := orcMd_pos n r k Tq ρ hi
  have : NeZero ((orcMd n r k Tq ρ).getD i 1) := ⟨by omega⟩
  exact ZMod.val_lt _
end HypRecov.ORC

end


