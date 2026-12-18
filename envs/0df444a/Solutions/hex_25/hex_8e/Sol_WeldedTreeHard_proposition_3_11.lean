-- Prove2me | solution 1 for WeldedTreeHard.proposition_3_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:25:20.150383+00:00
-- url     : https://prove2.me/submissions/6f9962c8-b234-45f0-ba6e-2674424338b0

import Mathlib
import Definitions.hex_2e.hex_67.Def_WeldedTreeHard_Circ
import Definitions.hex_46.hex_9e.Def_WeldedTreeHard_Paths

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

open WeldedTreeHard

namespace WTH311

variable {n : ℕ}

lemma basisMap_ket {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y) (x : X) : basisMap f (WeldedPath.ket x) = WeldedPath.ket (f x) := by
  unfold basisMap
  rw [ContinuousLinearMap.sum_apply]
  simp only [ketBra, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [Finset.sum_eq_single x]
  · simp [WeldedPath.ket]
  · intro b _ hb
    simp [WeldedPath.ket, EuclideanSpace.inner_single_left, hb]
  · simp

lemma act_xor_ket {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [AddCommGroup κ] (f : ι → κ) (p : ι × κ) :
    act (xorOracle f) (WeldedPath.ket p) = WeldedPath.ket (p.1, p.2 + f p.1) := by
  ext q
  have h1 : (act (xorOracle f) (WeldedPath.ket p)) q = xorOracle f q p := by
    simp only [act, WeldedPath.ket, WithLp.ofLp_toLp]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [h1]
  simp only [xorOracle, Matrix.of_apply, WeldedPath.ket]
  simp only [PiLp.single_apply]
  by_cases h : q = (p.1, p.2 + f p.1)
  · subst h; simp
  · rw [if_neg h, if_neg]
    rintro ⟨h1, h2⟩
    exact h (Prod.ext h1 h2)

lemma ketTensor_ket {A X : Type*} [DecidableEq A] [DecidableEq X] (a : A) (x : X) :
    ketTensor (WeldedPath.ket a) (WeldedPath.ket x) = WeldedPath.ket (a, x) := by
  ext q
  simp only [ketTensor, WeldedPath.ket, WithLp.ofLp_toLp, PiLp.single_apply]
  by_cases h1 : q.1 = a <;> by_cases h2 : q.2 = x <;> simp [h1, h2, Prod.ext_iff]

lemma bits_round (d k : ℕ) (hk : k < 2 ^ d) : bitsToNat (natToBits d k) = k := by
  rw [← bitsEquivFin_apply]
  unfold natToBits
  rw [Equiv.apply_symm_apply]
  exact Nat.mod_eq_of_lt hk

lemma xor_self {d : ℕ} (a : Qubits d) : a + a = 0 := by
  funext i; simp only [Pi.add_apply, Pi.zero_apply]; cases a i <;> rfl

lemma bits_zero (d : ℕ) : bitsToNat (0 : Qubits d) = 0 := by
  unfold bitsToNat; simp

lemma eAlpha_spec (G : WeldedInstance n) (v : ℕ) (α : Fin 3) (e : Edge)
    (h : G.eAlpha v α = some e) : e ∈ G.edges ∧ G.color e = α ∧ e.Incident n v := by
  unfold eAlpha at h
  split_ifs at h with h'
  cases h
  exact Classical.choose_spec h'

lemma bEdge_mem (l : ℕ) (G : WeldedInstance n) (e : Edge) (b : EdgeClass)
    (h : G.bEdge l e = some b) : b ∈ BEdge n l := by
  cases e with
  | tree v =>
    simp only [bEdge] at h
    split_ifs at h with hc
    cases h
    unfold BEdge
    rw [Finset.mem_union]; left
    rw [Finset.mem_image]
    exact ⟨(col n v, G.color (.tree v)),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hc, Finset.mem_univ _⟩, rfl⟩
  | weld u w =>
    simp only [bEdge] at h
    cases h
    unfold BEdge
    rw [Finset.mem_union]; right
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩

lemma permData_cases (l : ℕ) (G : WeldedInstance n) (v : ℕ) (α : Fin 3) (hv : IsVertex n v)
    (e : Edge) (he : G.eAlpha v α = some e) :
    (G.bEdge l e = none ∧ permData l G v α = none) ∨
    (∃ (b : PClass n l) (hb : e ∈ G.classEdges l b.1), G.bEdge l e = some b.1 ∧
      permData l G v α = some ⟨b, ⟨e, hb⟩, decide (v = e.tail)⟩) := by
  obtain ⟨hmem, _, hinc⟩ := eAlpha_spec G v α e he
  unfold permData
  rw [if_neg (not_not.mpr hv)]
  simp only [he]
  split_ifs with h
  · right
    obtain ⟨hb1, hb2, _⟩ := Classical.choose_spec h.2
    exact ⟨⟨Classical.choose h.2, hb1⟩, Finset.mem_filter.2 ⟨h.1, hb2⟩, hb2, rfl⟩
  · left
    refine ⟨?_, rfl⟩
    by_contra hb
    obtain ⟨b0, hb0⟩ := Option.ne_none_iff_exists'.mp hb
    exact h ⟨hmem, b0, bEdge_mem l G e b0 hb0, hb0, hinc⟩

noncomputable def Eedge (l : ℕ) (G : WeldedInstance n)
    (σ : Equiv.Perm (Label n) × Equiv.Perm G.edges) (v : ℕ) (α : Fin 3) : Qubits (2 * n + 1) :=
  match permData l G v α with
  | some ⟨b, e, isTail⟩ =>
    if hg : (if isTail then σ.2 ⟨e.1, (Finset.mem_filter.1 e.2).1⟩
        else σ.2.symm ⟨e.1, (Finset.mem_filter.1 e.2).1⟩).1 ∈ G.classEdges l b.1 then
      encEdge n (classSize l G b) (edgeIdx l G b ⟨_, hg⟩)
    else 0
  | none => 0

lemma stepEdge (l : ℕ) (G : WeldedInstance n) (σ : Equiv.Perm (Label n) × Equiv.Perm G.edges)
    (q : QReg n) (z1 z2 : Qubits (2 * n + 1)) :
    oStepEdge l G σ (WeldedPath.ket (q, (z1, z2))) =
      if bitsToNat q.1.1 ≠ 0 ∧ bitsToNat z1 = 0 then WeldedPath.ket (q, (z1, z2))
      else WeldedPath.ket (q, (z1, z2 + Eedge l G σ (bitsToNat z1) q.1.2)) := by
  rw [oStepEdge, basisMap_ket]
  by_cases hc : bitsToNat q.1.1 ≠ 0 ∧ bitsToNat z1 = 0
  · rw [if_pos hc]
    simp only [hc, ne_eq, not_false_eq_true, and_self, if_true]
  · rw [if_neg hc]
    congr 1
    simp only [hc, if_false]
    unfold Eedge
    rcases h : permData l G (bitsToNat z1) q.1.2 with _ | ⟨b, e, isTail⟩
    · simp
    · simp only
      split_ifs <;> simp

lemma stepInv (l : ℕ) (G : WeldedInstance n) (σ : Equiv.Perm (Label n) × Equiv.Perm G.edges)
    (xb : Qubits (2 * n + 1)) (α : Fin 3) (yb z1 z2 : Qubits (2 * n + 1)) :
    oStepInv l G σ (WeldedPath.ket (((xb, α), yb), (z1, z2))) =
      if h : bitsToNat xb < labelBound n + 1 then
        WeldedPath.ket (((xb, α), yb),
          (z1 + natToBits (2 * n + 1) (σ.1.symm ⟨bitsToNat xb, h⟩).1, z2))
      else WeldedPath.ket (((xb, α), yb), (z1, z2)) := by
  rw [oStepInv, basisMap_ket]
  split_ifs <;> rfl

noncomputable def Yinc (l : ℕ) (G : WeldedInstance n)
    (σ : Equiv.Perm (Label n) × Equiv.Perm G.edges) (x v : ℕ) (α : Fin 3) (f : ℕ) :
    Qubits (2 * n + 1) :=
  match wOf l G v α f with
  | none => 0
  | some w =>
    if w = v then natToBits (2 * n + 1) x
    else if w = 0 then 0
    else if h : w < labelBound n + 1 then natToBits (2 * n + 1) (σ.1 ⟨w, h⟩).1
    else 0

lemma stepFor (l : ℕ) (G : WeldedInstance n) (σ : Equiv.Perm (Label n) × Equiv.Perm G.edges)
    (xb : Qubits (2 * n + 1)) (α : Fin 3) (yb z1 z2 : Qubits (2 * n + 1)) :
    oStepFor l G σ (WeldedPath.ket (((xb, α), yb), (z1, z2))) =
      if bitsToNat xb ≠ 0 ∧ bitsToNat z1 = 0 then WeldedPath.ket (((xb, α), yb), (z1, z2))
      else WeldedPath.ket (((xb, α),
        yb + Yinc l G σ (bitsToNat xb) (bitsToNat z1) α (bitsToNat z2)), (z1, z2)) := by
  rw [oStepFor, basisMap_ket]
  by_cases hc : bitsToNat xb ≠ 0 ∧ bitsToNat z1 = 0
  · rw [if_pos hc]
    simp only [hc, ne_eq, not_false_eq_true, and_self, if_true]
  · rw [if_neg hc]
    congr 1
    simp only [hc, if_false]
    unfold Yinc
    rcases h : wOf l G (bitsToNat z1) α (bitsToNat z2) with _ | w
    · simp
    · simp only
      split_ifs <;> simp

lemma bits_encEdge (s : ℕ) (j : Fin s) (h : s < 2 ^ (2 * n + 1)) :
    bitsToNat (encEdge n s j) = j.1 + 1 := by
  unfold encEdge
  exact bits_round _ _ (by have := j.2; omega)

lemma natToBits_zero (d : ℕ) : natToBits d 0 = 0 := by
  unfold natToBits
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  rw [bitsEquivFin_apply, bits_zero]
  simp

lemma wOf_eq (l : ℕ) (G : WeldedInstance n) (σ : Equiv.Perm (Label n) × Equiv.Perm G.edges)
    (hσ : G.IsEdgePerm l σ.2) (hcs : ∀ b : PClass n l, classSize l G b < 2 ^ (2 * n + 1))
    (v : ℕ) (α : Fin 3) :
    wOf l G v α (bitsToNat (Eedge l G σ v α)) = some (G.Nb l σ.2 v α) := by
  by_cases hv : IsVertex n v
  · rcases he : G.eAlpha v α with _ | e
    · simp [wOf, Nb, hv, he]
    · obtain ⟨hmem, _, hinc⟩ := eAlpha_spec G v α e he
      rcases permData_cases l G v α hv e he with ⟨hb, hp⟩ | ⟨b, hb, hbe, hp⟩
      · have hE : Eedge l G σ v α = 0 := by unfold Eedge; rw [hp]
        rw [hE, bits_zero]
        simp only [wOf, Nb, hv, not_true_eq_false, if_false, he, hp, hb, dif_pos hmem, if_true]
        split_ifs <;> rfl
      · have hg : (if decide (v = e.tail) then σ.2 ⟨e, hmem⟩ else σ.2.symm ⟨e, hmem⟩).1 ∈
            G.classEdges l b.1 := by
          unfold classEdges
          rw [Finset.mem_filter]
          refine ⟨Subtype.coe_prop _, ?_⟩
          rw [← hbe]
          split_ifs
          · exact (hσ ⟨e, hmem⟩).1
          · have := (hσ (σ.2.symm ⟨e, hmem⟩)).1
            rw [Equiv.apply_symm_apply] at this
            exact this.symm
        have hE : Eedge l G σ v α = encEdge n (classSize l G b) (edgeIdx l G b ⟨_, hg⟩) := by
          unfold Eedge
          rw [hp]
          simp only
          rw [dif_pos hg]
        rw [hE, bits_encEdge _ _ (hcs b)]
        have hj := (edgeIdx l G b ⟨_, hg⟩).2
        simp only [wOf, Nb, hv, not_true_eq_false, if_false, he, hp, dif_pos hmem]
        rw [dif_pos (by omega)]
        have hidx : ((edgeIdx l G b).symm ⟨(edgeIdx l G b ⟨_, hg⟩).1 + 1 - 1, by omega⟩) =
            ⟨_, hg⟩ := by
          rw [Equiv.symm_apply_eq]
          apply Fin.ext
          simp
        rw [hidx]
        have hbn : G.bEdge l e ≠ none := by rw [hbe]; simp
        rw [if_neg hbn]
        by_cases ht : v = e.tail
        · simp [ht]
        · have hh : v = e.head n := by
            rcases hinc with h | h
            · exact absurd h ht
            · exact h
          have hd : decide (v = e.tail) = false := decide_eq_false ht
          simp [hd, ht]
          exact fun h => absurd hh h
  · simp [wOf, Nb, hv]

lemma parent_lt (w x : ℕ) (h : parent n w = some x) : x < w := by
  unfold parent at h
  split_ifs at h with h1 h2
  · cases h
    have : w ≠ 0 := by
      rintro rfl
      have := h1.2.1
      simp [col] at this
    omega
  · cases h
    have hge : 2 ^ (n + 1) ≤ w := by
      by_contra hlt
      push_neg at hlt
      have hc := h2.2.1
      have hc2 := h2.2.2
      unfold col at hc hc2
      by_cases hw : w < 2 ^ (n + 1) - 1
      · rw [if_pos hw] at hc
        have : Nat.log 2 (w + 1) < n + 1 := Nat.log_lt_of_lt_pow (by omega) (by omega)
        omega
      · rw [if_neg hw] at hc2
        have hw' : w = 2 ^ (n + 1) - 1 := by omega
        rw [hw'] at hc2
        have e1 : 2 ^ (n + 1) - 1 - (2 ^ (n + 1) - 1) + 1 = 1 := by omega
        rw [e1, Nat.log_one_right] at hc2
        omega
    have hQ1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    generalize 2 ^ (n + 1) = Q at hge hQ1 ⊢
    have : (w - Q) / 2 ≤ w - Q := Nat.div_le_self _ _
    omega

lemma edge_endpoints (G : WeldedInstance n) (hW : G.IsWeld) (e : Edge) (he : e ∈ G.edges) :
    e.tail < numV n ∧ e.head n < numV n := by
  unfold WeldedInstance.edges at he
  rw [Finset.mem_union] at he
  rcases he with he | he
  · unfold treeEdges at he
    rw [Finset.mem_image] at he
    obtain ⟨w, hw, rfl⟩ := he
    rw [Finset.mem_filter, Finset.mem_range] at hw
    obtain ⟨hw1, hw2⟩ := hw
    refine ⟨hw1, ?_⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hw2
    show (parent n w).getD w < numV n
    rw [hx]
    simp only [Option.getD_some]
    have := parent_lt w x hx
    omega
  · unfold weldEdges at he
    rw [Finset.mem_image] at he
    obtain ⟨q, hq, rfl⟩ := he
    obtain ⟨h1, _, h3, _⟩ := hW.1 q hq
    exact ⟨h1, h3⟩

lemma pow_facts (n : ℕ) : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring

lemma Nb_lt (l : ℕ) (G : WeldedInstance n) (hW : G.IsWeld) (π : Equiv.Perm G.edges) (v : ℕ)
    (α : Fin 3) (B : ℕ) (hv : v < B) (hB : numV n ≤ B) : G.Nb l π v α < B := by
  unfold Nb
  by_cases h1 : IsVertex n v
  · rw [if_neg (not_not.mpr h1)]
    split
    · exact hv
    · rename_i e he'
      split_ifs with h2 h3 h4 h5 h6 h7
      · exact lt_of_lt_of_le (edge_endpoints G hW e h2).2 hB
      · exact lt_of_lt_of_le (edge_endpoints G hW e h2).1 hB
      · exact hv
      · exact lt_of_lt_of_le (edge_endpoints G hW _ (π ⟨e, h2⟩).2).2 hB
      · exact lt_of_lt_of_le (edge_endpoints G hW _ (π.symm ⟨e, h2⟩).2).1 hB
      · exact hv
      · exact hv
  · rw [if_pos h1]; exact hv

lemma weld_card (G : WeldedInstance n) (hW : G.IsWeld) : G.weld.card ≤ 2 * 2 ^ n := by
  have e4 := pow_facts n
  have e5 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have hsub : G.weld ⊆ (Finset.Ico (2 ^ n - 1) (2 ^ (n + 1) - 1)).biUnion
      (fun u => G.weld.filter (fun p => p.1 = u ∨ p.2 = u)) := by
    intro p hp
    obtain ⟨h1, h2, _, _⟩ := hW.1 p hp
    rw [Finset.mem_biUnion]
    refine ⟨p.1, ?_, Finset.mem_filter.mpr ⟨hp, Or.inl rfl⟩⟩
    unfold IsVertex numV at h1
    unfold col at h2
    by_cases hw : p.1 < 2 ^ (n + 1) - 1
    · rw [if_pos hw] at h2
      have := Nat.pow_log_le_self 2 (show p.1 + 1 ≠ 0 by omega)
      rw [h2] at this
      rw [Finset.mem_Ico]; omega
    · rw [if_neg hw] at h2
      exfalso
      have hL : n + 1 ≤ Nat.log 2 (p.1 - (2 ^ (n + 1) - 1) + 1) := by omega
      have h3 : 2 ^ (n + 1) ≤ p.1 - (2 ^ (n + 1) - 1) + 1 := Nat.pow_le_of_le_log (by omega) hL
      omega
  calc G.weld.card ≤ ∑ u ∈ Finset.Ico (2 ^ n - 1) (2 ^ (n + 1) - 1),
        (G.weld.filter (fun p => p.1 = u ∨ p.2 = u)).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ = ∑ u ∈ Finset.Ico (2 ^ n - 1) (2 ^ (n + 1) - 1), 2 := by
        apply Finset.sum_congr rfl
        intro u hu
        apply hW.2.1
        rw [Finset.mem_Ico] at hu
        have h2n := Nat.one_le_two_pow (n := n)
        refine ⟨?_, Or.inl ?_⟩
        · unfold IsVertex numV; omega
        · unfold col
          rw [if_pos (by omega)]
          exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
    _ = 2 * 2 ^ n := by
        rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
        have h2n := Nat.one_le_two_pow (n := n)
        have : 2 ^ (n + 1) - 1 - (2 ^ n - 1) = 2 ^ n := by omega
        rw [this]; ring

lemma classSize_lt (l : ℕ) (G : WeldedInstance n) (hW : G.IsWeld) (hn : 2 ≤ n)
    (b : PClass n l) : classSize l G b < 2 ^ (2 * n + 1) := by
  have h1 : classSize l G b ≤ G.edges.card := Finset.card_le_card (Finset.filter_subset _ _)
  have h2 : G.edges.card ≤ (treeEdges n).card + G.weldEdges.card := Finset.card_union_le _ _
  have h3 : (treeEdges n).card ≤ numV n :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
  have h4 : G.weldEdges.card ≤ G.weld.card := Finset.card_image_le
  have h5 := weld_card G hW
  have h6 : 2 ^ (n + 2) ≤ 2 ^ (2 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
  have e1 : 2 ^ (2 * n + 1) = 2 * 2 ^ (2 * n) := by ring
  have e2 : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
  have h7 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  unfold numV at h3
  omega

lemma two_le_n (G : WeldedInstance n) (hW : G.IsWeld) (hn : Even n) : 2 ≤ n := by
  by_contra h
  have h0 : n = 0 := by obtain ⟨k, hk⟩ := hn; omega
  subst h0
  have hleaf : IsLeaf 0 0 := ⟨by unfold IsVertex numV; norm_num, Or.inl (by simp [col])⟩
  have hc := hW.2.1 0 hleaf
  have hsub : G.weld.filter (fun p => p.1 = 0 ∨ p.2 = 0) ⊆ {(0, 1)} := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨h1, h2, h3, h4⟩ := hW.1 p hp.1
    obtain ⟨a, c⟩ := p
    simp only at h1 h2 h3 h4
    unfold IsVertex numV at h1 h3
    norm_num at h1 h3
    have ha : a = 0 := by
      interval_cases a
      · rfl
      · simp [col] at h2
    have hc' : c = 1 := by
      interval_cases c
      · simp [col] at h4
      · rfl
    rw [Finset.mem_singleton, ha, hc']
  have := Finset.card_le_card hsub
  rw [hc, Finset.card_singleton] at this
  omega

end WTH311

open WTH311 in
/-- **Proposition 3.11** (Miloschewsky–Podder, arXiv:2609.20651v1, Proposition 3.11, p. 22). Running the oracle
`O^{wt}_∘` with the intermediate register `|0, 0⟩_Z` returns it to `|0, 0⟩_Z` and behaves like `O(wt)`.

**Formalization Note.** For every `σ = (σ_label, σ_edg)` in the support of the paper's distribution
(`σ_label(0) = 0`, `σ_edg` color-preserving; published `prodSupport`) and every query basis state
`|l, α, a⟩`: `O^{wt}_∘ (|l, α, a⟩ |0, 0⟩_Z) = (O^{(wt)}_σ |l, α, a⟩) |0, 0⟩_Z`, with the conventions of p. 22.
`n` even, any valid welded tree, `l = n/2`. -/
theorem solution (n : ℕ) (hn : Even n) (G : WeldedInstance n) (hG : G.IsValid)
    (σ : Equiv.Perm (Label n) × Equiv.Perm G.edges) (hσ : σ ∈ G.prodSupport (n / 2))
    (p : QReg n) :
    oCirc (n / 2) G σ (WeldedPath.ket (p, ((0 : Qubits (2 * n + 1)), (0 : Qubits (2 * n + 1))))) =
      ketTensor (act (xorOracle (G.oracleFn (n / 2) σ)) (WeldedPath.ket p))
        (WeldedPath.ket ((0 : Qubits (2 * n + 1)), (0 : Qubits (2 * n + 1)))) := by
  have hσ' := hσ
  simp only [prodSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hσ'
  obtain ⟨hσ0, hσE⟩ := hσ'
  have hW := hG.1
  have hn2 := two_le_n G hW hn
  have hcs := classSize_lt (n / 2) G hW hn2
  have hM : numV n ≤ labelBound n + 1 := by
    unfold numV labelBound
    have : 2 ^ (n + 2) ≤ 2 ^ (2 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : 1 ≤ 2 ^ (2 * n) := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (n + 2) := Nat.one_le_two_pow
    omega
  have hM2 : labelBound n + 1 ≤ 2 ^ (2 * n + 1) := by
    unfold labelBound
    have : 1 ≤ 2 ^ (2 * n) := Nat.one_le_two_pow
    have e : 2 ^ (2 * n + 1) = 2 * 2 ^ (2 * n) := by ring
    omega
  obtain ⟨⟨xb, α⟩, yb⟩ := p
  rw [act_xor_ket, ketTensor_ket]
  simp only [oCirc, ContinuousLinearMap.comp_apply]
  rw [WTH311.stepInv]
  by_cases hx : bitsToNat xb < labelBound n + 1
  · rw [dif_pos hx]
    set u := σ.1.symm ⟨bitsToNat xb, hx⟩ with hu
    have hu1 : u.1 < labelBound n + 1 := u.2
    have hv : bitsToNat ((0 : Qubits (2 * n + 1)) + natToBits (2 * n + 1) u.1) = u.1 := by
      rw [zero_add, bits_round _ _ (by omega)]
    have hcond : ¬ (bitsToNat xb ≠ 0 ∧
        bitsToNat ((0 : Qubits (2 * n + 1)) + natToBits (2 * n + 1) u.1) = 0) := by
      rw [hv]
      rintro ⟨hx0, hu0⟩
      apply hx0
      have h0 : u = 0 := Fin.ext hu0
      have h2 : (⟨bitsToNat xb, hx⟩ : Label n) = σ.1 u := by rw [hu, Equiv.apply_symm_apply]
      rw [h0, hσ0] at h2
      exact congrArg Fin.val h2
    rw [WTH311.stepEdge]
    simp only
    rw [if_neg hcond, WTH311.stepFor, if_neg hcond, WTH311.stepEdge]
    simp only
    rw [if_neg hcond, WTH311.stepInv, dif_pos hx, hv]
    have hval : Yinc (n / 2) G σ (bitsToNat xb) u.1 α
        (bitsToNat ((0 : Qubits (2 * n + 1)) + Eedge (n / 2) G σ u.1 α)) =
        G.oracleFn (n / 2) σ (xb, α) := by
      rw [zero_add]
      unfold Yinc
      rw [wOf_eq (n / 2) G σ hσE hcs u.1 α]
      have hwlt : G.Nb (n / 2) σ.2 u.1 α < labelBound n + 1 := Nb_lt _ G hW _ _ _ _ hu1 hM
      simp only
      unfold oracleFn F
      rw [dif_pos hx]
      simp only
      rw [← hu]
      simp only [dif_pos hwlt]
      by_cases h1 : G.Nb (n / 2) σ.2 u.1 α = u.1
      · rw [if_pos h1]
        have : (⟨G.Nb (n / 2) σ.2 u.1 α, hwlt⟩ : Label n) = u := Fin.ext h1
        rw [this, hu, Equiv.apply_symm_apply]
      · rw [if_neg h1]
        by_cases h2 : G.Nb (n / 2) σ.2 u.1 α = 0
        · rw [if_pos h2]
          have : (⟨G.Nb (n / 2) σ.2 u.1 α, hwlt⟩ : Label n) = 0 := Fin.ext h2
          rw [this, hσ0]
          exact (WTH311.natToBits_zero _).symm
        · rw [if_neg h2]
    rw [hval]
    simp only [zero_add, ← hu, WTH311.xor_self]
  · rw [dif_neg hx, WTH311.stepEdge]
    have hcond : bitsToNat xb ≠ 0 ∧ bitsToNat (0 : Qubits (2 * n + 1)) = 0 :=
      ⟨by omega, bits_zero _⟩
    simp only
    rw [if_pos hcond, WTH311.stepFor, if_pos hcond, WTH311.stepEdge]
    simp only
    rw [if_pos hcond, WTH311.stepInv, dif_neg hx]
    have : G.oracleFn (n / 2) σ (xb, α) = 0 := by
      unfold oracleFn; rw [dif_neg hx]
    rw [this, add_zero]
