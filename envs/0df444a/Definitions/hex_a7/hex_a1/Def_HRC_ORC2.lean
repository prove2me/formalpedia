-- Prove2me | Definitions.hex_a7.hex_a1.Def_HRC_ORC2
-- name    : HRC_ORC2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T16:31:30.757298+00:00
-- url     : https://prove2.me/theorems/a7a14279-fbe6-598e-899d-766e496bd942
-- title:
--   Hypergraph recovery library, part ORC2 (capped-cut oracle)
-- statement:
--   Part `HRC_ORC2` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   **Component ORC (capped-cut oracle).** This part contains modules of a component that, as a whole (possibly spread over several parts), provides the following. The capped-cut oracle: register layout, register values, the oracle query and its deterministic properties, per-query agreement with the ideal oracle with high probability, and explicit size bounds of the layout.
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.ORC.QDefs`: ORC/QDefs — the capped-cut oracle query (computable)
--
--   - `Solutions.ORC.Query`: ORC/Query — deterministic properties of the oracle query
--
--   - `Solutions.ORC.Prob`: ORC/Prob — per-query ideal agreement of the capped-cut oracle
--
--   It builds on the parts `HRC_ORC1`, `HRC_SYN1`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf; Appendix A.6 and Appendix E

import Definitions.hex_74.hex_4d.Def_HRC_ORC1
import Definitions.hex_ea.hex_b8.Def_HRC_SYN1

section
namespace HypRecov.ORC
open HypRecov.ALG HypRecov.SYN HypRecov.GF
def mkG (l : ℕ) (x : List Bool) (h : x.length = d l) : G l := ⟨x, h⟩
def decG (n r k : ℕ) (vals : List ℕ) (v j : ℕ) : G (levB n r) :=
  if v < n ∧ j < 2 * (k - 1) then
    mkG (levB n r) (List.ofFn (fun t : Fin (Fd n r) => decide (vals.getD (synIdx n r k v j t.val) 0 ≠ 0)))
      (by simp [Fd])
  else 0
def synR (n r k : ℕ) (vals : List ℕ) (D : List (List ℕ)) (v j : ℕ) : G (levB n r) :=
  decG n r k vals v j - (D.map ((gLD n r).fcValL r v j)).sum
def canonS (n : ℕ) (S : List ℕ) : List ℕ := (List.range n).filter (fun v => decide (v ∈ S))
def verRegs (p n r k : ℕ) (vals : List ℕ) : List (ZMod p) :=
  (List.range n).map (fun v => ((vals.getD (nSyn n r k + v) 0 : ℕ) : ZMod p))
def verCheck (p n r k Tq : ℕ) (ρ : List Bool) (vals : List ℕ) (D : List (List ℕ)) (S : List ℕ)
    (L : List (List ℕ)) : Bool :=
  VER.verifyL (thP p n r k Tq ρ) n (qv r k) r (k - 1)
    (VER.subEdgesL (thP p n r k Tq ρ) n (qv r k) (verRegs p n r k vals) D) S L
def orcQuery (n r k Tq : ℕ) (ρ : List Bool) (vals : List ℕ) (D : List (List ℕ)) (S : List ℕ) :
    Option (List (List ℕ)) :=
  match gFullCutDec n r (k - 1) (synR n r k vals D) (canonS n S) with
  | none => none
  | some L => if verCheck (orcPrime n r k Tq ρ) n r k Tq ρ vals D (canonS n S) L then some L else none
end HypRecov.ORC

end
section
namespace HypRecov.ORC
open Finset HypRecov.ALG HypRecov.MEAS HypRecov.SYN HypRecov.GF HypRecov.PR
set_option linter.unusedSectionVars false
variable {n r k Tq : ℕ}
def DelOK (n : ℕ) (E : Finset (Finset (Fin n))) (D : List (List ℕ)) : Prop :=
  (∀ l ∈ D, toFS n l ∈ E ∧ l = canon (toFS n l)) ∧ D.Nodup
theorem delOK_of_genuine {E : Finset (Finset (Fin n))} {D : List (List ℕ)} (h : Genuine n k E D) :
    DelOK n E D := ⟨h.1, h.2.1⟩
theorem DelOK.rep {E : Finset (Finset (Fin n))} {D : List (List ℕ)} (h : DelOK n E D) :
    ∀ l ∈ D, VER.Rep n l (toFS n l) := fun l hl => by
  have := VER.rep_canon (toFS n l); rwa [← (h.1 l hl).2] at this
theorem DelOK.nodup_map {E : Finset (Finset (Fin n))} {D : List (List ℕ)} (h : DelOK n E D) :
    (D.map (toFS n)).Nodup :=
  h.2.map_on fun l hl l' hl' he => by rw [(h.1 l hl).2, (h.1 l' hl').2, he]
theorem DelOK.subset {E : Finset (Finset (Fin n))} {D : List (List ℕ)} (h : DelOK n E D) :
    toFam n D ⊆ E := by
  intro e he
  simp only [toFam, List.mem_toFinset, List.mem_map] at he
  obtain ⟨l, hl, rfl⟩ := he
  exact (h.1 l hl).1
theorem toFS_canonS (S : List ℕ) : toFS n (canonS n S) = toFS n S := by
  ext v; simp [toFS, canonS, v.2]
theorem wfS_canonS (S : List ℕ) : VER.wfS n (canonS n S) = true := by
  simp only [VER.wfS, canonS, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_filter,
    List.mem_range]
  exact ⟨decide_eq_true (List.nodup_range.filter _), fun x hx => hx.1⟩
theorem decG_orcVals (hk : 1 ≤ k) (ρ : List Bool) (E : Finset (Finset (Fin n)))
    (hE : ∀ e ∈ E, e.card = r) (y : Finset (Fin n) → ℤ)
    (hy : ∀ B : Finset (Fin n), B.card = qid r k → y B = yOf r (indF E) B)
    {v j : ℕ} (hv : v < n) (hj : j < 2 * (k - 1)) :
    decG n r k (orcVals n r k Tq ρ y) v j = ∑ e ∈ E, fFC (gamF n r) ⟨v, hv⟩ j e := by
  unfold decG
  rw [if_pos ⟨hv, hj⟩]
  apply Subtype.ext
  set X := ∑ e ∈ E, fFC (gamF n r) ⟨v, hv⟩ j e
  show List.ofFn _ = X.1
  apply List.ext_getElem (by simp [X.2, Fd])
  intro t h1 h2
  have ht : t < Fd n r := by simpa using h1
  rw [List.getElem_ofFn]
  have := orcVals_syn_ne_zero_iff (Tq := Tq) hk ρ E hE y hy hv hj ht
  rw [List.getD_eq_getElem _ _ h2] at this
  show decide _ = _
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact this
theorem synR_eq (hk : 1 ≤ k) (ρ : List Bool) (E : Finset (Finset (Fin n)))
    (hE : ∀ e ∈ E, e.card = r) (y : Finset (Fin n) → ℤ)
    (hy : ∀ B : Finset (Fin n), B.card = qid r k → y B = yOf r (indF E) B)
    {D : List (List ℕ)} (hD : DelOK n E D) {v j : ℕ} (hv : v < n) (hj : j < 2 * (k - 1)) :
    synR n r k (orcVals n r k Tq ρ y) D v j = gReg n r (E \ toFam n D) v j := by
  unfold synR
  rw [decG_orcVals hk ρ E hE y hy hv hj, gReg_sdiff n r E _ hD.subset]
  have h1 : ∀ e : Finset (Fin n), (gLD n r).fcValL r v j (canon e) = fFC (gamF n r) ⟨v, hv⟩ j e :=
    fun e => fcValL_rep (VER.rep_canon e) r j ⟨v, hv⟩
  have h2 : (D.map ((gLD n r).fcValL r v j)).sum = ∑ e ∈ toFam n D, (gLD n r).fcValL r v j (canon e) := by
    rw [toFam, List.sum_toFinset _ hD.nodup_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro l hl
    simp only [Function.comp_apply]
    rw [← (hD.1 l hl).2]
  rw [h2]
  simp only [gReg, LabelData.fcReg, h1]
theorem gFullCutDec_congr {Kb : ℕ} {R R' : ℕ → ℕ → G (levB n r)}
    (h : ∀ v < n, ∀ j < 2 * Kb, R v j = R' v j) (S : List ℕ) :
    gFullCutDec n r Kb R S = gFullCutDec n r Kb R' S := by
  have hT : (List.range (2 * Kb)).map (fun j =>
      (((List.range n).filter (fun v => decide (v ∈ S))).map (fun v => R v j)).sum) =
      (List.range (2 * Kb)).map (fun j =>
      (((List.range n).filter (fun v => decide (v ∈ S))).map (fun v => R' v j)).sum) := by
    apply List.map_congr_left
    intro j hj
    congr 1
    apply List.map_congr_left
    intro v hv
    exact h v (List.mem_range.1 (List.mem_filter.1 hv).1) j (List.mem_range.1 hj)
  unfold gFullCutDec LabelData.fullCutDec
  simp only [hT]
theorem gFullCutDec_synR (hk : 1 ≤ k) (ρ : List Bool) (E : Finset (Finset (Fin n)))
    (hE : ∀ e ∈ E, e.card = r) (y : Finset (Fin n) → ℤ)
    (hy : ∀ B : Finset (Fin n), B.card = qid r k → y B = yOf r (indF E) B)
    {D : List (List ℕ)} (hD : DelOK n E D) (S : List ℕ) :
    gFullCutDec n r (k - 1) (synR n r k (orcVals n r k Tq ρ y) D) S
      = gFullCutDec n r (k - 1) (gReg n r (E \ toFam n D)) S :=
  gFullCutDec_congr (fun v hv j hj => synR_eq hk ρ E hE y hy hD hv hj) S
theorem r_lt_orcPrime (ρ : List Bool) : r < orcPrime n r k Tq ρ := by
  have h1 := VER.r_lt_Pver n r (k - 1) 1 (64 * Tq)
  have h2 := pickPrime_mem (verP n r k Tq) (pBits n r k Tq) (pTrials n r k Tq) (by unfold verP; omega)
    (coinFn ρ 0 (pBits n r k Tq) (pTrials n r k Tq))
  unfold orcPrime
  unfold verP at h2 ⊢
  omega
theorem two_le_qv (hr : 2 ≤ r) (hk : 2 ≤ k) : 2 ≤ qv r k := VER.two_le_qOf hr (by omega)
theorem verRegs_regsOf (hr : 2 ≤ r) (hk : 2 ≤ k) (ρ : List Bool) (E : Finset (Finset (Fin n)))
    (hE : ∀ e ∈ E, e.card = r) (y : Finset (Fin n) → ℤ)
    (hy : ∀ B : Finset (Fin n), B.card = qid r k → y B = yOf r (indF E) B)
    {D : List (List ℕ)} (hD : DelOK n E D) :
    VER.RegsOf (thP (orcPrime n r k Tq ρ) n r k Tq ρ) (qv r k) (E \ toFam n D)
      (VER.subEdgesL (thP (orcPrime n r k Tq ρ) n r k Tq ρ) n (qv r k)
        (verRegs (orcPrime n r k Tq ρ) n r k (orcVals n r k Tq ρ y)) D) := by
  apply VER.regsOf_subEdgesL
  · intro v
    unfold verRegs
    rw [VER.getD_map_range _ _ v.2]
    exact cast_verReg (by omega) ρ (r_lt_orcPrime ρ) (two_le_qv hr hk) E hE y hy v
  · exact fun l hl => ⟨hD.rep l hl, (hD.1 l hl).1⟩
  · exact hD.nodup_map
theorem sdiff_uniform {E : Finset (Finset (Fin n))} (hE : ∀ e ∈ E, e.card = r)
    (D : Finset (Finset (Fin n))) : ∀ e ∈ E \ D, e.card = r :=
  fun e he => hE e (mem_sdiff.1 he).1
theorem orcQuery_eq_of_le (hr : 2 ≤ r) (hk : 2 ≤ k) (ρ : List Bool) (E : Finset (Finset (Fin n)))
    (hE : ∀ e ∈ E, e.card = r) (y : Finset (Fin n) → ℤ)
    (hy : ∀ B : Finset (Fin n), B.card = qid r k → y B = yOf r (indF E) B)
    {D : List (List ℕ)} (hD : DelOK n E D) (S : List ℕ)
    (hcut : (bdry (E \ toFam n D) (toFS n S)).card ≤ k - 1) :
    orcQuery n r k Tq ρ (orcVals n r k Tq ρ y) D S = idealOrc n (k - 1) E D S := by
  have hcut' : (bdry (E \ toFam n D) (toFS n (canonS n S))).card ≤ k - 1 := by
    rwa [toFS_canonS]
  have hdec := gFullCutDec_complete n r (k - 1) _ (sdiff_uniform hE _) _ hcut'
  rw [← gFullCutDec_synR (Tq := Tq) (by omega) ρ E hE y hy hD] at hdec
  have hver : verCheck (orcPrime n r k Tq ρ) n r k Tq ρ (orcVals n r k Tq ρ y) D (canonS n S)
      (((bdry (E \ toFam n D) (toFS n (canonS n S))).image canon).sort (· ≤ ·)) = true :=
    VER.verifyL_complete_sorted _ (verRegs_regsOf hr hk ρ E hE y hy hD) (sdiff_uniform hE _)
      (wfS_canonS S) hcut'
  unfold orcQuery
  rw [hdec]
  simp only [hver, if_true]
  rw [idealOrc, if_pos hcut, toFS_canonS]
noncomputable def synProp (n r k : ℕ) (E : Finset (Finset (Fin n))) (D : List (List ℕ)) (S : List ℕ) :
    Option (List (List ℕ)) :=
  gFullCutDec n r (k - 1) (gReg n r (E \ toFam n D)) (canonS n S)
theorem orcQuery_ne_imp (hk : 2 ≤ k) (ρ : List Bool) (E : Finset (Finset (Fin n)))
    (hE : ∀ e ∈ E, e.card = r) (y : Finset (Fin n) → ℤ)
    (hy : ∀ B : Finset (Fin n), B.card = qid r k → y B = yOf r (indF E) B)
    {D : List (List ℕ)} (hD : DelOK n E D) (S : List ℕ)
    (hcut : k - 1 < (bdry (E \ toFam n D) (toFS n S)).card)
    (hne : orcQuery n r k Tq ρ (orcVals n r k Tq ρ y) D S ≠ idealOrc n (k - 1) E D S) :
    ∃ L, synProp n r k E D S = some L ∧
      verCheck (orcPrime n r k Tq ρ) n r k Tq ρ (orcVals n r k Tq ρ y) D (canonS n S) L
        ≠ VER.idealAns n r (k - 1) (E \ toFam n D) (canonS n S) L := by
  have hI : idealOrc n (k - 1) E D S = none := by rw [idealOrc, if_neg (by omega)]
  rw [hI] at hne
  unfold orcQuery at hne
  rw [gFullCutDec_synR (Tq := Tq) (by omega) ρ E hE y hy hD] at hne
  unfold synProp
  cases hL : gFullCutDec n r (k - 1) (gReg n r (E \ toFam n D)) (canonS n S) with
  | none => rw [hL] at hne; exact absurd rfl hne
  | some L =>
    rw [hL] at hne
    refine ⟨L, rfl, ?_⟩
    have hv : verCheck (orcPrime n r k Tq ρ) n r k Tq ρ (orcVals n r k Tq ρ y) D (canonS n S) L = true := by
      by_contra h
      simp only [Bool.not_eq_true] at h
      simp [h] at hne
    have hid : VER.idealAns n r (k - 1) (E \ toFam n D) (canonS n S) L = false := by
      simp only [VER.idealAns, Bool.and_eq_false_iff]
      by_cases hw : VER.wfProp n r (k - 1) (canonS n S) L = true
      · right
        rw [decide_eq_false_iff_not]
        intro heq
        have hS := VER.rep_of_wfS (wfS_canonS (n := n) S)
        have := (VER.wfProp_spec hS hw).2.2.2
        rw [heq, toFS_canonS] at this
        omega
      · left; right; simpa using hw
    rw [hv, hid]; decide
end HypRecov.ORC

end
section
namespace HypRecov.ORC
open Finset PunctSketch HypRecov.ALG HypRecov.MEAS HypRecov.SYN HypRecov.GF HypRecov.PR
set_option linter.unusedSectionVars false
variable {n r k Tq : ℕ}
abbrev OrcV (n r k Tq : ℕ) : Type :=
  VER.VCoins n (VER.qOf r (k - 1)) (verP n r k Tq) (lenP (verP n r k Tq))
def orcCoinEquiv (n r k Tq : ℕ) : (Fin (orcCoins n r k Tq) → Fin 2) ≃ OrcV n r k Tq :=
  (splitAppendEquiv (Fin 2) (nPrimeCoins n r k Tq) (nParCoins n r k Tq)).trans
    (Equiv.prodCongr (coinBlockEquiv (Fin 2) (pTrials n r k Tq) (pBits n r k Tq))
      ((coinBlockEquiv (Fin 2) (qv r k * (n + 1)) (parBits n r k Tq)).trans
        (coinBlockEquiv (Fin (parBits n r k Tq) → Fin 2) (qv r k) (n + 1))))
theorem getD_bitsOf {N : ℕ} (ω : Fin N → Fin 2) (m : ℕ) (hm : m < N) :
    (if (bitsOf ω).getD m false then (1 : Fin 2) else 0) = ω ⟨m, hm⟩ := by
  unfold bitsOf
  rw [List.getD_eq_getElem _ _ (by simpa using hm), List.getElem_ofFn]
  have : ∀ x : Fin 2, (if decide (x.val = 1) then (1 : Fin 2) else 0) = x := by decide
  exact this _
theorem orcPrime_eq (ω : Fin (orcCoins n r k Tq) → Fin 2) :
    orcPrime n r k Tq (bitsOf ω) = VER.vPrime (verP n r k Tq) (lenP (verP n r k Tq)) (orcCoinEquiv n r k Tq ω).1 := by
  unfold orcPrime VER.vPrime
  congr 1
  funext i j
  have hlt : i.val * pBits n r k Tq + j.val < nPrimeCoins n r k Tq := by
    unfold nPrimeCoins
    have := i.2; have := j.2
    calc i.val * pBits n r k Tq + j.val < i.val * pBits n r k Tq + pBits n r k Tq := by omega
      _ = (i.val + 1) * pBits n r k Tq := by ring
      _ ≤ pTrials n r k Tq * pBits n r k Tq := Nat.mul_le_mul_right _ (by omega)
  unfold coinFn
  rw [show 0 + i.val * pBits n r k Tq + j.val = i.val * pBits n r k Tq + j.val by omega,
    getD_bitsOf ω _ (by unfold orcCoins; omega)]
  rfl
theorem thP_eq (p : ℕ) (ω : Fin (orcCoins n r k Tq) → Fin 2) :
    thP p n r k Tq (bitsOf ω) = VER.vTable n (VER.qOf r (k - 1)) (verP n r k Tq) p (orcCoinEquiv n r k Tq ω).2 := by
  funext t j
  unfold thP VER.vTable VER.ext qv
  by_cases h : t < VER.qOf r (k - 1) ∧ j < n + 1
  · rw [if_pos h, dif_pos h]
    unfold parAt VER.decZ
    congr 3
    funext b
    have hb := b.2
    have hlt : (t * (n + 1) + j) * parBits n r k Tq + b.val < nParCoins n r k Tq := by
      unfold nParCoins
      have h1 : t * (n + 1) + j + 1 ≤ qv r k * (n + 1) := by
        have : (t + 1) * (n + 1) ≤ qv r k * (n + 1) := Nat.mul_le_mul_right _ (by unfold qv; omega)
        nlinarith
      calc (t * (n + 1) + j) * parBits n r k Tq + b.val
          < (t * (n + 1) + j) * parBits n r k Tq + parBits n r k Tq := by omega
        _ = (t * (n + 1) + j + 1) * parBits n r k Tq := by ring
        _ ≤ qv r k * (n + 1) * parBits n r k Tq := Nat.mul_le_mul_right _ h1
    unfold coinFn
    rw [show nPrimeCoins n r k Tq + (t * (n + 1) + j) * parBits n r k Tq + (0 : Fin 1).val * parBits n r k Tq
        + b.val = nPrimeCoins n r k Tq + ((t * (n + 1) + j) * parBits n r k Tq + b.val) by simp; ring,
      getD_bitsOf ω _ (by unfold orcCoins; omega)]
    rfl
  · rw [if_neg h, dif_neg h]
theorem orcQuery_prob (hr : 2 ≤ r) (hk : 3 ≤ k) (hTq : 1 ≤ Tq) (E : Finset (Finset (Fin n)))
    (hE : ∀ e ∈ E, e.card = r) (y : Finset (Fin n) → ℤ)
    (hy : ∀ B : Finset (Fin n), B.card = qid r k → y B = yOf r (indF E) B)
    (D : List (List ℕ)) (hD : Genuine n k E D) (S : List ℕ) :
    coinProb (fun ω : Fin (orcCoins n r k Tq) → Fin 2 =>
        orcQuery n r k Tq (bitsOf ω) (orcVals n r k Tq (bitsOf ω) y) D S ≠ idealOrc n (k - 1) E D S)
      ≤ 1 / (64 * Tq) := by
  have hD' := delOK_of_genuine hD
  have hpos : (0 : ℝ) ≤ 1 / (64 * Tq) := by positivity
  by_cases hcut : (bdry (E \ toFam n D) (toFS n S)).card ≤ k - 1
  · rw [coinProb_eq_zero_of_forall fun ω h => h (orcQuery_eq_of_le hr (by omega) _ E hE y hy hD' S hcut)]
    exact hpos
  push Not at hcut
  cases hL : synProp n r k E D S with
  | none =>
    rw [coinProb_eq_zero_of_forall fun ω h => by
      obtain ⟨L, hL', -⟩ := orcQuery_ne_imp (by omega) _ E hE y hy hD' S hcut h
      rw [hL] at hL'; cases hL']
    exact hpos
  | some L =>
    let regsV : ∀ ω' : OrcV n r k Tq, List (ZMod (VER.vPrime (verP n r k Tq) (lenP (verP n r k Tq)) ω'.1)) := fun ω' =>
      VER.subEdgesL (VER.vTable n (VER.qOf r (k - 1)) (verP n r k Tq) (VER.vPrime (verP n r k Tq) (lenP (verP n r k Tq)) ω'.1) ω'.2) n
        (VER.qOf r (k - 1)) (verRegs (VER.vPrime (verP n r k Tq) (lenP (verP n r k Tq)) ω'.1) n r k (orcVals n r k Tq (bitsOf ((orcCoinEquiv n r k Tq).symm ω')) y)) D
    have hregs : ∀ ω' : OrcV n r k Tq,
        VER.RegsOf (VER.vTable n (VER.qOf r (k - 1)) (verP n r k Tq) (VER.vPrime (verP n r k Tq) (lenP (verP n r k Tq)) ω'.1) ω'.2) (VER.qOf r (k - 1)) (E \ toFam n D)
          (regsV ω') := by
      intro ω'
      have h := verRegs_regsOf (Tq := Tq) hr (by omega) (bitsOf ((orcCoinEquiv n r k Tq).symm ω')) E hE y hy hD'
      rw [thP_eq, orcPrime_eq, Equiv.apply_symm_apply] at h
      exact h
    let A : OrcV n r k Tq → Prop := fun ω' =>
      VER.verifyL (VER.vTable n (VER.qOf r (k - 1)) (verP n r k Tq)
          (VER.vPrime (verP n r k Tq) (lenP (verP n r k Tq)) ω'.1) ω'.2) n
        (VER.qOf r (k - 1)) r (k - 1) (regsV ω') (canonS n S) L
        ≠ VER.idealAns n r (k - 1) (E \ toFam n D) (canonS n S) L
    have hbound : coinProb A ≤ VER.δ n r (k - 1) (verP n r k Tq) :=
      VER.verifyL_ne_ideal_prob_lenP n r (k - 1) (verP n r k Tq) hr (by omega)
        (by unfold verP; exact VER.two_pow_20_le_Pver n r (k - 1) 1 (64 * Tq)) (E \ toFam n D)
        (sdiff_uniform hE _) (canonS n S) L regsV hregs
    have hδ : (1 : ℝ) * VER.δ n r (k - 1) (verP n r k Tq) ≤ 1 / ((64 * Tq : ℕ) : ℝ) := by
      have := VER.T_mul_δ_Pver_le n r (k - 1) 1 (64 * Tq) (by omega)
      unfold verP; exact_mod_cast this
    have hcomp : coinProb (fun ω : Fin (orcCoins n r k Tq) → Fin 2 => A (orcCoinEquiv n r k Tq ω))
        = coinProb A := coinProb_comp_equiv (orcCoinEquiv n r k Tq) A
    have hmono : coinProb (fun ω : Fin (orcCoins n r k Tq) → Fin 2 =>
        orcQuery n r k Tq (bitsOf ω) (orcVals n r k Tq (bitsOf ω) y) D S ≠ idealOrc n (k - 1) E D S)
        ≤ coinProb (fun ω : Fin (orcCoins n r k Tq) → Fin 2 => A (orcCoinEquiv n r k Tq ω)) := by
      apply coinProb_mono
      intro ω h
      obtain ⟨L', hL', hne⟩ := orcQuery_ne_imp (by omega) _ E hE y hy hD' S hcut h
      rw [hL] at hL'
      cases hL'
      simp only [A, regsV, Equiv.symm_apply_apply]
      unfold verCheck at hne
      rw [thP_eq, orcPrime_eq] at hne
      exact hne
    have h64 : (1 : ℝ) / ((64 * Tq : ℕ) : ℝ) = 1 / (64 * Tq) := by push_cast; ring
    calc _ ≤ _ := hmono
      _ = coinProb A := hcomp
      _ ≤ VER.δ n r (k - 1) (verP n r k Tq) := hbound
      _ ≤ 1 / (64 * Tq) := by rw [← h64]; simpa using hδ
noncomputable def orcOracle (n r k Tq : ℕ) (y : Finset (Fin n) → ℤ) (ω : Fin (orcCoins n r k Tq) → Fin 2)
    (Q : List (List ℕ) × List ℕ) : Option (List (List ℕ)) :=
  orcQuery n r k Tq (bitsOf ω) (orcVals n r k Tq (bitsOf ω) y) Q.1 Q.2
noncomputable def idealOracle (n k : ℕ) (E : Finset (Finset (Fin n))) (Q : List (List ℕ) × List ℕ) :
    Option (List (List ℕ)) :=
  idealOrc n (k - 1) E Q.1 Q.2
theorem orcOracle_err (hr : 2 ≤ r) (hk : 3 ≤ k) (hTq : 1 ≤ Tq) (E : Finset (Finset (Fin n)))
    (hE : ∀ e ∈ E, e.card = r) (y : Finset (Fin n) → ℤ)
    (hy : ∀ B : Finset (Fin n), B.card = qid r k → y B = yOf r (indF E) B)
    (Q : List (List ℕ) × List ℕ) (hQ : Genuine n k E Q.1) :
    coinProb (fun ω => orcOracle n r k Tq y ω Q ≠ idealOracle n k E Q) ≤ 1 / (64 * Tq) :=
  orcQuery_prob hr hk hTq E hE y hy Q.1 hQ Q.2
theorem orc_run_ne_le {R : Type*} (hr : 2 ≤ r) (hk : 3 ≤ k) (hTq : 1 ≤ Tq)
    (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r) (y : Finset (Fin n) → ℤ)
    (hy : ∀ B : Finset (Fin n), B.card = qid r k → y B = yOf r (indF E) B)
    (queries : (List (List ℕ) × List ℕ → Option (List (List ℕ))) → List (List (List ℕ) × List ℕ))
    (run : (List (List ℕ) × List ℕ → Option (List (List ℕ))) → R)
    (hloc : ∀ f g, (∀ Q ∈ queries f, f Q = g Q) → run f = run g)
    (hgen : ∀ Q ∈ queries (idealOracle n k E), Genuine n k E Q.1)
    (hlen : (queries (idealOracle n k E)).length ≤ Tq) :
    coinProb (fun ω => run (orcOracle n r k Tq y ω) ≠ run (idealOracle n k E)) ≤ 1 / 64 := by
  refine (coinProb_run_ne_le queries run hloc _ _).trans ?_
  have hsum : ∀ l : List (List (List ℕ) × List ℕ), (∀ Q ∈ l, Genuine n k E Q.1) →
      (l.map fun Q => coinProb (fun ω => orcOracle n r k Tq y ω Q ≠ idealOracle n k E Q)).sum
        ≤ l.length * (1 / (64 * Tq)) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := orcOracle_err hr hk hTq E hE y hy a (hl a (List.mem_cons_self ..))
      have h2 := ih (fun Q hQ => hl Q (List.mem_cons_of_mem _ hQ))
      push_cast
      linarith
  refine (hsum _ hgen).trans ?_
  have hT : (0 : ℝ) < Tq := by exact_mod_cast hTq
  have hl : ((queries (idealOracle n k E)).length : ℝ) ≤ Tq := by exact_mod_cast hlen
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith
end HypRecov.ORC

end


