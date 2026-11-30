-- Prove2me | Definitions.hex_79.hex_52.Def_CCT_SPC_U8
-- name    : CCT_SPC_U8
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:53:54.41253+00:00
-- url     : https://prove2.me/theorems/7952ee4f-97d3-5e4f-a886-ca7ea54a7b7b
-- title:
--   Schedule-and-packing word program, support unit 8
-- statement:
--   Support unit 8 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `SPT1`, `SPT2`, `SPT3`, `SPT4`, `SPT5`, `SPT6` and others.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 (the schedule: scales, probes, conditioning tests, batches) and Section 4.1 (packing joint oracle calls); verified word-program implementation.

import Definitions.hex_cd.hex_37.Def_CCT_SPC_U2

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI.SPT

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

theorem spt_rank_succ (S : Finset ℕ) (x : ℕ) :
    rankI S (x + 1) = rankI S x + if x ∈ S then 1 else 0 := by
  unfold rankI; rw [List.range_succ, List.filter_append]; split_ifs with h <;> simp [h]

theorem spt_rank_mono (S : Finset ℕ) {x y : ℕ} (h : x ≤ y) : rankI S x ≤ rankI S y := by
  induction y, h using Nat.le_induction with
  | base => exact le_rfl
  | succ y _ ih => rw [spt_rank_succ]; omega

theorem spt_rank_lt (S : Finset ℕ) {x y : ℕ} (hx : x ∈ S) (h : x < y) : rankI S x < rankI S y := by
  have := spt_rank_mono S (show x + 1 ≤ y by omega)
  rw [spt_rank_succ, if_pos hx] at this; omega

theorem spt_rank_le (S : Finset ℕ) (x : ℕ) : rankI S x ≤ x := by
  unfold rankI; exact (List.length_filter_le _ _).trans (by simp)

theorem spt_listOf_len (n : ℕ) (S : Finset ℕ) : (listOf n S).length = rankI S n := rfl

theorem spt_listOf_succ (n : ℕ) (S : Finset ℕ) :
    listOf (n + 1) S = listOf n S ++ if n ∈ S then [n] else [] := by
  unfold listOf; rw [List.range_succ, List.filter_append]; split_ifs with h <;> simp [h]

theorem spt_mem_listOf (n : ℕ) (S : Finset ℕ) (x : ℕ) : x ∈ listOf n S ↔ x < n ∧ x ∈ S := by
  simp [listOf]

section
variable (Gp : IntegerInput) (r : ℕ) (S : Finset ℕ) (Jl : List ℕ)

theorem spt_bRoot_k : (bRoot Gp r S Jl).k = rankI (regionS Gp.n r S) Gp.n + 1 := rfl
theorem spt_bRoot_rt : (bRoot Gp r S Jl).rt = rankI (regionS Gp.n r S) Gp.n := rfl
theorem spt_bRoot_arcs : (bRoot Gp r S Jl).arcs =
    (Gp.arcs.filter (fun e => decide (e.head ∈ regionS Gp.n r S ∧ e.head < Gp.n))).map (fun e =>
      (⟨if e.tail ∈ regionS Gp.n r S ∧ e.tail < Gp.n then rankI (regionS Gp.n r S) e.tail
        else rankI (regionS Gp.n r S) Gp.n, rankI (regionS Gp.n r S) e.head, e.capacity⟩ :
          IntegerArc)) := rfl

theorem spt_gNode_ph (x : ℕ) (hx : x < Gp.n) : (gNode Gp r).ph x = x := by
  simp [gNode, INode.ph, List.getD_eq_getElem?_getD, hx]

theorem spt_bRoot_phi (hr : r < Gp.n) :
    (bRoot Gp r S Jl).phi = listOf Gp.n (regionS Gp.n r S) ++ [r] := by
  show ((List.range Gp.n).filter (· ∈ regionS Gp.n r S)).map (gNode Gp r).ph ++
    [(gNode Gp r).ph r] = _
  rw [spt_gNode_ph Gp r r hr]
  congr 1
  conv_rhs => rw [← List.map_id (listOf Gp.n (regionS Gp.n r S))]
  apply List.map_congr_left
  intro x hx
  exact spt_gNode_ph Gp r x (List.mem_range.1 (List.mem_filter.1 hx).1)

theorem spt_bRoot_J (J : Finset ℕ) (hJ : J ⊆ regionS Gp.n r S) :
    (bRoot Gp r S (listOf Gp.n J)).J = (listOf Gp.n J).map (rankI (regionS Gp.n r S)) := by
  show ((listOf Gp.n J).filter (fun t => decide (t ∈ regionS Gp.n r S ∧ t < Gp.n))).map _ = _
  congr 1
  apply List.filter_eq_self.2
  intro x hx
  rw [spt_mem_listOf] at hx
  simp [hJ hx.2, hx.1]

theorem spt_bRoot_J_nil : (bRoot Gp r S []).J = [] := rfl

theorem spt_bRoot_ph_lt (hr : r < Gp.n) (x : ℕ) (hx : x < rankI (regionS Gp.n r S) Gp.n) :
    (bRoot Gp r S Jl).ph x = (listOf Gp.n (regionS Gp.n r S)).getD x 0 := by
  unfold INode.ph; rw [spt_bRoot_phi Gp r S Jl hr]
  rw [List.getD_append _ _ _ _ (by rw [spt_listOf_len]; exact hx)]

theorem spt_bRoot_ph_rt (hr : r < Gp.n) :
    (bRoot Gp r S Jl).ph (rankI (regionS Gp.n r S) Gp.n) = r := by
  unfold INode.ph; rw [spt_bRoot_phi Gp r S Jl hr]
  rw [List.getD_append_right _ _ _ _ (by rw [spt_listOf_len])]
  simp [spt_listOf_len]

theorem spt_listOf_get_lt (n : ℕ) (R : Finset ℕ) (x : ℕ) (hx : x < (listOf n R).length) :
    (listOf n R).getD x 0 < n ∧ (listOf n R).getD x 0 ∈ R := by
  rw [List.getD_eq_getElem _ _ hx]
  have := List.getElem_mem hx
  exact (spt_mem_listOf n R _).1 this

end

def tri (e : IntegerArc) : List ℤ := [(e.tail : ℤ), (e.head : ℤ), (e.capacity : ℤ)]

theorem spt_tri_len (l : List IntegerArc) : (l.flatMap tri).length = 3 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, tri, ih]; ring

theorem spt_tri_get (l : List IntegerArc) (i j : ℕ) (hi : i < l.length) (hj : j < 3) :
    (l.flatMap tri).getD (3 * i + j) 0 = (tri (l.getD i default)).getD j 0 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.flatMap_cons]
    rcases i with _ | i
    · rw [List.getD_append _ _ _ _ (by simp [tri]; omega)]; simp
    · rw [List.getD_append_right _ _ _ _ (by simp [tri]; omega)]
      have : 3 * (i + 1) + j - (tri a).length = 3 * i + j := by simp [tri]; omega
      rw [this, ih i (by simpa using hi)]; simp

def blk (nd : INode) : List ℤ :=
  [(nd.k : ℤ), (nd.arcs.length : ℤ), (nd.rt : ℤ), 0] ++ nd.arcs.flatMap tri ++
    [(nd.J.length : ℤ)] ++ nd.J.map (fun x : ℕ => (x : ℤ)) ++ nd.phi.map (fun x : ℕ => (x : ℤ))

def qblk (Q : IntegerQuery) : List ℤ :=
  [(Q.graph.n : ℤ), (Q.graph.arcs.length : ℤ), (Q.source : ℤ), (Q.sink : ℤ)] ++
    Q.graph.arcs.flatMap tri

def Wrote (B A : ISt) (p : ℕ) (L : List ℤ) : Prop :=
  ∀ a, B.e a = if p ≤ a ∧ a < p + L.length then L.getD (a - p) 0 else A.e a

theorem spt_wrote_nil (A : ISt) (p : ℕ) : Wrote A A p [] := by
  intro a; simp

theorem spt_wrote_push {B A : ISt} {p : ℕ} {L : List ℤ} (h : Wrote B A p L) (z : ℤ) :
    Wrote (B.sete (p + L.length) z) A p (L ++ [z]) := by
  intro a
  simp only [ISt.sete_e, List.length_append, List.length_singleton]
  by_cases ha : a = p + L.length
  · subst ha
    rw [if_pos rfl, if_pos (by omega), List.getD_append_right _ _ _ _ (by omega)]
    simp
  · rw [if_neg ha, h a]
    by_cases h1 : p ≤ a ∧ a < p + L.length
    · rw [if_pos h1, if_pos (by omega), List.getD_append _ _ _ _ (by omega)]
    · rw [if_neg h1, if_neg (by omega)]

theorem spt_wrote_get {B A : ISt} {p : ℕ} {L : List ℤ} (h : Wrote B A p L) (i : ℕ)
    (hi : i < L.length) : B.e (p + i) = L.getD i 0 := by
  rw [h, if_pos (by omega)]; congr 1; omega

theorem spt_wrote_out {B A : ISt} {p : ℕ} {L : List ℤ} (h : Wrote B A p L) (a : ℕ)
    (ha : a < p ∨ p + L.length ≤ a) : B.e a = A.e a := by
  rw [h, if_neg (by omega)]

theorem spt_gA {l l' : List ℤ} {i : ℕ} (h : i < l.length) : (l ++ l').getD i 0 = l.getD i 0 :=
  List.getD_append _ _ _ _ h

theorem spt_gB {l l' : List ℤ} {i : ℕ} (h : l.length ≤ i) :
    (l ++ l').getD i 0 = l'.getD (i - l.length) 0 :=
  List.getD_append_right _ _ _ _ h

theorem spt_gmap (l : List ℕ) (i : ℕ) (h : i < l.length) :
    (l.map (fun x : ℕ => (x : ℤ))).getD i 0 = (l.getD i 0 : ℤ) := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]

theorem spt_nodeAt {B A : ISt} {p : ℕ} {nd : INode} (h : Wrote B A p (blk nd))
    (hph : nd.phi.length = nd.k) : NodeAtI B p nd := by
  have hm3 := spt_tri_len nd.arcs
  have L1 : ([(nd.k : ℤ), (nd.arcs.length : ℤ), (nd.rt : ℤ), 0] : List ℤ).length = 4 := rfl
  have L2 : ([(nd.J.length : ℤ)] : List ℤ).length = 1 := rfl
  have L3 : (nd.J.map (fun x : ℕ => (x : ℤ))).length = nd.J.length := List.length_map _
  have L4 : (nd.phi.map (fun x : ℕ => (x : ℤ))).length = nd.k := by rw [List.length_map, hph]
  have hlen : (blk nd).length = nodeSz nd := by
    unfold blk nodeSz; simp only [List.length_append, L1, L2, L3, L4, hm3]; ring
  have g : ∀ i, i < nodeSz nd → B.e (p + i) = (blk nd).getD i 0 := fun i hi =>
    spt_wrote_get h i (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := g 0 (by unfold nodeSz; omega); rw [add_zero] at this; rw [this]; rfl
  · have := g 1 (by unfold nodeSz; omega); rw [this]; rfl
  · have := g 2 (by unfold nodeSz; omega); rw [this]; rfl
  · have := g (4 + 3 * nd.arcs.length) (by unfold nodeSz; omega)
    rw [show p + (4 + 3 * nd.arcs.length) = p + 4 + 3 * nd.arcs.length by ring] at this
    rw [this]; unfold blk
    rw [spt_gA (by simp only [List.length_append, L1, L2, hm3]; omega),
      spt_gA (by simp only [List.length_append, L1, L2, hm3]; omega),
      spt_gB (by simp only [List.length_append, L1, hm3]; omega)]
    simp only [List.length_append, L1, hm3, Nat.sub_self, List.getD_cons_zero]
  · intro i hi
    have key : ∀ j, j < 3 → B.e (p + 4 + 3 * i + j) = (tri (nd.arcs.getD i default)).getD j 0 := by
      intro j hj
      have := g (4 + (3 * i + j)) (by unfold nodeSz; omega)
      rw [show p + (4 + (3 * i + j)) = p + 4 + 3 * i + j by ring] at this
      rw [this]; unfold blk
      rw [spt_gA (by simp only [List.length_append, L1, L2, hm3]; omega),
        spt_gA (by simp only [List.length_append, L1, L2, hm3]; omega),
        spt_gA (by simp only [List.length_append, L1, hm3]; omega),
        spt_gB (by simp only [L1]; omega), L1,
        show 4 + (3 * i + j) - 4 = 3 * i + j by omega]
      exact spt_tri_get _ i j hi hj
    refine ⟨?_, ?_, ?_⟩
    · have := key 0 (by norm_num); rw [add_zero] at this; rw [this]; rfl
    · have := key 1 (by norm_num); rw [show p + 4 + 3 * i + 1 = p + 5 + 3 * i by ring] at this
      rw [this]; rfl
    · have := key 2 (by norm_num); rw [show p + 4 + 3 * i + 2 = p + 6 + 3 * i by ring] at this
      rw [this]; rfl
  · intro j hj
    have := g (5 + 3 * nd.arcs.length + j) (by unfold nodeSz; omega)
    rw [show p + (5 + 3 * nd.arcs.length + j) = p + 5 + 3 * nd.arcs.length + j by ring] at this
    rw [this]; unfold blk
    rw [spt_gA (by simp only [List.length_append, L1, L2, L3, hm3]; omega),
      spt_gB (by simp only [List.length_append, L1, L2, hm3]; omega)]
    simp only [List.length_append, L1, L2, hm3]
    rw [show 5 + 3 * nd.arcs.length + j - (4 + 3 * nd.arcs.length + 1) = j by omega,
      spt_gmap _ _ hj]
  · intro x hx
    have := g (5 + 3 * nd.arcs.length + nd.J.length + x) (by unfold nodeSz; omega)
    rw [show p + (5 + 3 * nd.arcs.length + nd.J.length + x) =
      p + 5 + 3 * nd.arcs.length + nd.J.length + x by ring] at this
    rw [this]; unfold blk
    rw [spt_gB (by simp only [List.length_append, L1, L2, L3, hm3]; omega)]
    simp only [List.length_append, L1, L2, L3, hm3]
    rw [show 5 + 3 * nd.arcs.length + nd.J.length + x - (4 + 3 * nd.arcs.length + 1 + nd.J.length)
      = x by omega, spt_gmap _ _ (by omega)]
    rfl

theorem spt_readEI (e : ℕ → ℤ) (q : ℕ) (Q : IntegerQuery)
    (h : ∀ i < (qblk Q).length, e (q + i) = (qblk Q).getD i 0) : readEI e q = Q := by
  have hm3 := spt_tri_len Q.graph.arcs
  have L1 : ([(Q.graph.n : ℤ), (Q.graph.arcs.length : ℤ), (Q.source : ℤ), (Q.sink : ℤ)] :
    List ℤ).length = 4 := rfl
  have hl : (qblk Q).length = 4 + 3 * Q.graph.arcs.length := by
    unfold qblk; simp only [List.length_append, L1, hm3]
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  rw [add_zero] at h0
  simp only [qblk, List.cons_append, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3
  have harc : ∀ i j, i < Q.graph.arcs.length → j < 3 →
      e (q + 4 + 3 * i + j) = (tri (Q.graph.arcs.getD i default)).getD j 0 := by
    intro i j hi hj
    have := h (4 + (3 * i + j)) (by omega)
    rw [show q + (4 + (3 * i + j)) = q + 4 + 3 * i + j by ring] at this
    rw [this, qblk, spt_gB (by simp only [L1]; omega), L1, show 4 + (3 * i + j) - 4 = 3 * i + j by omega]
    exact spt_tri_get _ i j hi hj
  obtain ⟨⟨n, arcs⟩, s, t⟩ := Q
  unfold readEI
  rw [h0, h2, h3, h1]
  change (⟨⟨((n : ℕ) : ℤ).toNat, _⟩, ((s : ℕ) : ℤ).toNat, ((t : ℕ) : ℤ).toNat⟩ : IntegerQuery) = _
  simp only [Int.toNat_natCast, IntegerQuery.mk.injEq, IntegerInput.mk.injEq, true_and, and_true]
  apply List.ext_getElem (by simp)
  intro i h1' h2'
  rw [List.getElem_map, List.getElem_range]
  have a0 := harc i 0 h2' (by norm_num)
  have a1 := harc i 1 h2' (by norm_num)
  have a2 := harc i 2 h2' (by norm_num)
  rw [show q + 4 + 3 * i + 1 = q + 5 + 3 * i by ring] at a1
  rw [show q + 4 + 3 * i + 2 = q + 6 + 3 * i by ring] at a2
  rw [add_zero] at a0
  rw [a0, a1, a2, List.getD_eq_getElem _ _ h2']
  simp only [tri, List.getD_cons_zero, List.getD_cons_succ, Int.toNat_natCast]

theorem spt_ceilLog (n l : ℕ) (hn : 1 ≤ n) (h1 : n ≤ 2 ^ l) (h2 : l = 0 ∨ 2 ^ (l - 1) < n) :
    ceilLog₂ n = l := by
  unfold ceilLog₂
  rw [Nat.log2_eq_log_two]
  rcases h2 with h2 | h2
  · subst h2
    have : n = 1 := by simp at h1; omega
    subst this; simp
  · have hl : 1 ≤ l := by
      rcases Nat.eq_zero_or_pos l with h | h
      · subst h; simp at h2; omega
      · exact h
    by_cases he : n = 2 ^ l
    · subst he; rw [Nat.log_pow (by norm_num)]; simp
    · have hlt : n < 2 ^ l := lt_of_le_of_ne h1 he
      have hlog : Nat.log 2 n = l - 1 := by
        apply Nat.log_eq_of_pow_le_of_lt_pow h2.le
        rw [show l - 1 + 1 = l by omega]; exact hlt
      rw [hlog, if_neg (by omega)]; omega

theorem spt_amass_le (Gp : IntegerInput) (r v : ℕ) : amass Gp r v ≤ Gp.n + 2 := by
  unfold amass normalizedMass
  split_ifs
  · omega
  · have hc : Gp.network.vertices.card = Gp.n := by simp [IntegerInput.network]
    have hs : Gp.network.size = Gp.n + Gp.arcs.length := by
      simp [Network.size, IntegerInput.network]
    have hi : indegree Gp.network v ≤ Gp.arcs.length := by
      unfold indegree
      exact (List.length_filter_le _ _).trans (by simp [IntegerInput.network])
    rw [hc, hs]
    have : (Gp.n * indegree Gp.network v + (Gp.n + Gp.arcs.length) - 1) /
        (Gp.n + Gp.arcs.length) ≤ Gp.n + 1 := by
      apply Nat.div_le_of_le_mul
      have : Gp.n * indegree Gp.network v ≤ Gp.n * (Gp.n + Gp.arcs.length) :=
        Nat.mul_le_mul_left _ (by omega)
      calc Gp.n * indegree Gp.network v + (Gp.n + Gp.arcs.length) - 1
          ≤ Gp.n * (Gp.n + Gp.arcs.length) + (Gp.n + Gp.arcs.length) := by omega
        _ = (Gp.n + Gp.arcs.length) * (Gp.n + 1) := by ring
    omega

theorem spt_L_le (T L : ℕ) (h : L ≤ 2 ^ (Nat.clog 2 T)) : L ≤ 2 * T + 1 := by
  by_cases hT : T ≤ 1
  · rw [Nat.clog_of_right_le_one hT] at h; simp at h; omega
  · have hp := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (by omega : 1 < T)
    have hpos : 0 < Nat.clog 2 T := Nat.clog_pos (by norm_num) (by omega)
    obtain ⟨c, hc⟩ : ∃ c, Nat.clog 2 T = c + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    rw [hc, pow_succ] at h
    rw [hc, Nat.pred_succ] at hp
    omega

theorem spt_cap_sum_le (l : List IntegerArc) (P : IntegerArc → Bool) (g : IntegerArc → IntegerArc)
    (hg : ∀ e, (g e).capacity = e.capacity) :
    (((l.filter P).map g).map IntegerArc.capacity).sum ≤ (l.map IntegerArc.capacity).sum := by
  rw [List.map_map]
  have : (IntegerArc.capacity ∘ g) = IntegerArc.capacity := funext hg
  rw [this]
  exact (List.filter_sublist.map _).sum_le_sum (fun _ _ => Nat.zero_le _)

end ChenCapacityTerminals.Exact.SPI.SPT


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI.SPT

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

def aFL : Fin NA := 28

def rSetup : HS := seqs [.setc 0 1, .mov 1 gN, .mov 2 gR, .setc 12 0, .aget 3 aG 12, .mov 4 gFP,
  .setc 20 0, .setc 21 0, .setc 22 0]
def rB1 : HS := seqs [.aget 12 aA 10, .sub 13 0 12, .aset aFL 10 13]
def rFix : HS := seqs [.setc 12 0, .aset aFL 2 12]
def rB2 : HS := seqs [.aget 12 aFL 10, .aset aRK 10 20, .add 20 20 12, .aget 13 aJ 10, .add 21 21 13]
def rB3 : HS := seqs [.aget 12 aPH 10, .aget 13 aFL 12, .add 22 22 13]
def rHdr : HS := seqs [.mov 23 4, .add 12 20 0, .eset 23 12, .add 23 23 0, .eset 23 22,
  .add 23 23 0, .eset 23 20, .add 23 23 0, .setc 12 0, .eset 23 12, .add 23 23 0]
def rW4 : HS := seqs [.aget 14 aPT 10, .aget 15 aFL 14, .aget 16 aRK 14, .sub 16 16 20,
  .mul 16 16 15, .add 16 16 20, .eset 23 16, .add 23 23 0, .aget 17 aRK 12, .eset 23 17,
  .add 23 23 0, .aget 18 aPC 10, .eset 23 18, .add 23 23 0]
def rB4 : HS := seqs [.aget 12 aPH 10, .aget 13 aFL 12, .setc 19 0, .sub 19 19 13, .ite 19 rW4 .skip]
def rMid : HS := seqs [.eset 23 21, .add 23 23 0]
def rB5 : HS := seqs [.aget 12 aJ 10, .setc 19 0, .sub 19 19 12,
  .ite 19 (seqs [.aget 13 aRK 10, .eset 23 13, .add 23 23 0]) .skip]
def rB6 : HS := seqs [.aget 12 aFL 10, .setc 19 0, .sub 19 19 12,
  .ite 19 (seqs [.eset 23 10, .add 23 23 0]) .skip]
def rEnd : HS := seqs [.eset 23 2, .add 23 23 0, .setc 12 6, .aset aG 12 4, .mov gFP 23]

def rootProg : HS := seqs [rSetup, hfor 10 11 1 0 rB1, rFix, hfor 10 11 1 0 rB2,
  hfor 10 11 3 0 rB3, rHdr, hfor 10 11 3 0 rB4, rMid, hfor 10 11 1 0 rB5, hfor 10 11 1 0 rB6, rEnd]

theorem spt_rcosts : wcostI rB1 = 61 ∧ wcostI rB2 = 92 ∧ wcostI rB3 = 61 ∧
    wcostI rB4 ≤ 400 ∧ wcostI rB5 ≤ 100 ∧ wcostI rB6 ≤ 100 ∧ wcostI rSetup ≤ 60 ∧
    wcostI rFix ≤ 40 ∧ wcostI rHdr ≤ 40 ∧ wcostI rMid ≤ 5 ∧ wcostI rEnd ≤ 60 := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def VFr (ch : ℕ → Prop) (A B : ISt) : Prop := ∀ x : Fin NV, ¬ ch x.val → B.v x = A.v x

theorem VFr.refl (ch : ℕ → Prop) (A : ISt) : VFr ch A A := fun _ _ => rfl

theorem VFr.setv {ch : ℕ → Prop} {A B : ISt} (h : VFr ch A B) (y : Fin NV) (w : ℤ)
    (hy : ch y.val) : VFr ch A (B.setv y w) := by
  intro x hx; rw [ISt.setv_v, if_neg (by rintro rfl; exact hx hy)]; exact h x hx

theorem VFr.seta {ch : ℕ → Prop} {A B : ISt} (h : VFr ch A B) (t : Fin NA) (k : ℕ) (w : ℤ) :
    VFr ch A (B.seta t k w) := h

theorem VFr.sete {ch : ℕ → Prop} {A B : ISt} (h : VFr ch A B) (k : ℕ) (w : ℤ) :
    VFr ch A (B.sete k w) := h

theorem VFr.trans {ch1 ch2 ch : ℕ → Prop} {A B C : ISt} (h1 : VFr ch1 A B) (h2 : VFr ch2 B C)
    (h : ∀ i, ch1 i ∨ ch2 i → ch i) : VFr ch A C := by
  intro x hx
  rw [h2 x (fun h' => hx (h _ (Or.inr h'))), h1 x (fun h' => hx (h _ (Or.inl h')))]

def AFr (ch : Fin NA → Prop) (A B : ISt) : Prop := ∀ t : Fin NA, ¬ ch t → ∀ j, B.a t j = A.a t j

theorem AFr.refl (ch : Fin NA → Prop) (A : ISt) : AFr ch A A := fun _ _ _ => rfl

theorem AFr.seta {ch : Fin NA → Prop} {A B : ISt} (h : AFr ch A B) (t : Fin NA) (k : ℕ) (w : ℤ)
    (ht : ch t) : AFr ch A (B.seta t k w) := by
  intro s hs j; rw [ISt.seta_a, if_neg (by rintro ⟨rfl, -⟩; exact hs ht)]; exact h s hs j

theorem AFr.setv {ch : Fin NA → Prop} {A B : ISt} (h : AFr ch A B) (x : Fin NV) (w : ℤ) :
    AFr ch A (B.setv x w) := h

theorem AFr.sete {ch : Fin NA → Prop} {A B : ISt} (h : AFr ch A B) (k : ℕ) (w : ℤ) :
    AFr ch A (B.sete k w) := h

theorem AFr.trans {ch1 ch2 ch : Fin NA → Prop} {A B C : ISt} (h1 : AFr ch1 A B) (h2 : AFr ch2 B C)
    (h : ∀ i, ch1 i ∨ ch2 i → ch i) : AFr ch A C := by
  intro x hx j
  rw [h2 x (fun h' => hx (h _ (Or.inr h'))), h1 x (fun h' => hx (h _ (Or.inl h')))]

@[simp] theorem spt_wrote_setv (B A : ISt) (p : ℕ) (L : List ℤ) (x : Fin NV) (w : ℤ) :
    Wrote (B.setv x w) A p L ↔ Wrote B A p L := Iff.rfl

@[simp] theorem spt_wrote_seta (B A : ISt) (p : ℕ) (L : List ℤ) (t : Fin NA) (k : ℕ) (w : ℤ) :
    Wrote (B.seta t k w) A p L ↔ Wrote B A p L := Iff.rfl

theorem spt_aFL_ne : aFL ≠ aA ∧ aFL ≠ aRK ∧ aFL ≠ aJ ∧ aFL ≠ aPT ∧ aFL ≠ aPH ∧ aFL ≠ aPC ∧
    aFL ≠ aMA ∧ aFL ≠ aG := by decide

theorem spt_aRK_ne : aRK ≠ aA ∧ aRK ≠ aJ ∧ aRK ≠ aPT ∧ aRK ≠ aPH ∧ aRK ≠ aPC ∧
    aRK ≠ aMA ∧ aRK ≠ aG := by decide

section loops
variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spt_wp_eq (hW : 1 ≤ W) (s : HS) (B B' : ISt) (c : ℕ) (hc : wcostI s ≤ c)
    (h : wpI W s (fun X => X = B') B) (P : List IntegerQuery → ISt → Prop) (hP : P [] B') :
    XR W O s B c P :=
  XR.mono (spi_wp_ok hW s _ B h) hc (fun tr X hX => by obtain ⟨rfl, rfl⟩ := hX; exact hP)

abbrev ch1 : ℕ → Prop := fun i => 10 ≤ i ∧ i ≤ 19

theorem spt_L1 (hW : 1 ≤ W) (B0 : ISt) (n : ℕ) (hN : (n : ℤ) ≤ 2 ^ (W - 1))
    (hwin : ∀ k < n, Win W k) (h0 : B0.v 0 = 1) (h1 : B0.v 1 = n) :
    XR W O (hfor 10 11 1 0 rB1) B0 (∑ k ∈ Finset.range n, (61 + 7) + 10) (fun tr B =>
      tr = [] ∧ VFr ch1 B0 B ∧ AFr (· = aFL) B0 B ∧ B.e = B0.e ∧
      ∀ v < n, B.a aFL v = 1 - B0.a aA v) := by
  refine spi_hfor hW 10 11 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) rB1 n hN
    (fun _ => 61) (fun k tr B => tr = [] ∧ VFr ch1 B0 B ∧ AFr (· = aFL) B0 B ∧
      B.e = B0.e ∧ ∀ v < k, B.a aFL v = 1 - B0.a aA v) B0 h1 h0 ?_ ?_ ?_
  · rintro k tr B w ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨h1, h2.setv _ _ (by decide), h3, h4, h5⟩, ⟨h1, h2.setv _ _ (by decide), h3, h4, h5⟩⟩
  · exact ⟨rfl, VFr.refl _ _, AFr.refl _ _, rfl, fun v hv => by omega⟩
  · rintro k hk tr B ⟨rfl, hF, hA, hE, hL⟩ hi hc ho
    refine spt_wp_eq hW rB1 B
      (((B.setv 12 (B.a aA k)).setv 13 (1 - B.a aA k)).seta aFL k (1 - B.a aA k)) _ le_rfl ?_ _ ?_
    · simp (config := {decide := true}) only [rB1, seqs, wpI, ISt.setv_v, ISt.setv_a, hi, ho,
        Int.toNat_natCast, if_true, if_false]
      exact ⟨by omega, hwin k hk, by omega, hwin k hk, trivial⟩
    · refine ⟨⟨rfl, ((hF.setv _ _ (by decide)).setv _ _ (by decide)).seta _ _ _,
        ((hA.setv _ _).setv _ _).seta _ _ _ rfl, by simp [hE], fun v hv => ?_⟩,
        by simp [hi], by simp [hc], by simp [ho]⟩
      simp only [ISt.seta_a, ISt.setv_a, true_and]
      split_ifs with hvk
      · subst hvk; rw [hA aA (by decide)]
      · exact hL v (by omega)

abbrev ch2 : ℕ → Prop := fun i => 10 ≤ i ∧ i ≤ 21

theorem spt_L2 (hW : 1 ≤ W) (B0 : ISt) (n : ℕ) (R J : Finset ℕ) (hN : (n : ℤ) ≤ 2 ^ (W - 1))
    (hwin : ∀ k < n, Win W k) (h0 : B0.v 0 = 1) (h1 : B0.v 1 = n) (h20 : B0.v 20 = 0)
    (h21 : B0.v 21 = 0) (hFL : ∀ v < n, B0.a aFL v = if v ∈ R then 1 else 0)
    (hJ : ∀ v < n, B0.a aJ v = if v ∈ J then 1 else 0) :
    XR W O (hfor 10 11 1 0 rB2) B0 (∑ k ∈ Finset.range n, (92 + 7) + 10) (fun tr B =>
      tr = [] ∧ VFr ch2 B0 B ∧ AFr (· = aRK) B0 B ∧ B.e = B0.e ∧
      (∀ v < n, B.a aRK v = rankI R v) ∧ B.v 20 = rankI R n ∧ B.v 21 = rankI J n) := by
  refine spi_hfor hW 10 11 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) rB2 n hN
    (fun _ => 92) (fun k tr B => tr = [] ∧ VFr ch2 B0 B ∧ AFr (· = aRK) B0 B ∧ B.e = B0.e ∧
      (∀ v < k, B.a aRK v = rankI R v) ∧ B.v 20 = rankI R k ∧ B.v 21 = rankI J k) B0 h1 h0 ?_ ?_ ?_
  · rintro k tr B w ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨⟨h1, h2.setv _ _ (by decide), h3, h4, h5, by simpa using h6, by simpa using h7⟩,
      ⟨h1, h2.setv _ _ (by decide), h3, h4, h5, by simpa using h6, by simpa using h7⟩⟩
  · exact ⟨rfl, VFr.refl _ _, AFr.refl _ _, rfl, fun v hv => by omega, by simp [h20, rankI],
      by simp [h21, rankI]⟩
  · rintro k hk tr B ⟨rfl, hF, hA, hE, hL, h20', h21'⟩ hi hc ho
    have hf : B.a aFL k = if k ∈ R then 1 else 0 := by rw [hA aFL (by decide), hFL k hk]
    have hj : B.a aJ k = if k ∈ J then 1 else 0 := by rw [hA aJ (by decide), hJ k hk]
    refine spt_wp_eq hW rB2 B
      (((((B.setv 12 (B.a aFL k)).seta aRK k (B.v 20)).setv 20 (B.v 20 + B.a aFL k)).setv 13
        (B.a aJ k)).setv 21 (B.v 21 + B.a aJ k)) _ le_rfl ?_ _ ?_
    · simp (config := {decide := true}) only [rB2, seqs, wpI, ISt.setv_v, ISt.setv_a, ISt.seta_a,
        ISt.seta_v, hi, Int.toNat_natCast, if_true, if_false, false_and]
      exact ⟨by omega, hwin k hk, by omega, hwin k hk, by omega, hwin k hk, trivial⟩
    · refine ⟨⟨rfl, ((((hF.setv _ _ (by decide)).seta _ _ _).setv _ _ (by decide)).setv _ _
        (by decide)).setv _ _ (by decide), (hA.setv _ _).seta _ _ _ rfl, by simp [hE],
        fun v hv => ?_, ?_, ?_⟩, by simp [hi], by simp [hc], by simp [ho]⟩
      · simp only [ISt.setv_a, ISt.seta_a, true_and]
        split_ifs with hvk
        · subst hvk; exact h20'
        · exact hL v (by omega)
      · simp (config := {decide := true}) only [ISt.setv_v, if_true, if_false, h20', hf,
          spt_rank_succ]
        split_ifs <;> simp
      · simp (config := {decide := true}) only [ISt.setv_v, if_true, if_false, h21', hj,
          spt_rank_succ]
        split_ifs <;> simp

abbrev ch3 : ℕ → Prop := fun i => 10 ≤ i ∧ i ≤ 19 ∨ i = 22

theorem spt_take_succ {α : Type} (l : List α) (k : ℕ) (hk : k < l.length) (d : α) :
    l.take (k + 1) = l.take k ++ [l.getD k d] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.getD_eq_getElem _ _ hk]; rfl

theorem spt_L3 (hW : 1 ≤ W) (B0 : ISt) (n : ℕ) (R : Finset ℕ) (as : List IntegerArc)
    (hN : (as.length : ℤ) ≤ 2 ^ (W - 1)) (hwin : ∀ k, k < n ∨ k < as.length → Win W k)
    (h0 : B0.v 0 = 1) (h3 : B0.v 3 = as.length) (h22 : B0.v 22 = 0)
    (hFL : ∀ v < n, B0.a aFL v = if v ∈ R then 1 else 0)
    (hPH : ∀ j < as.length, B0.a aPH j = (as.getD j default).head)
    (hhd : ∀ e ∈ as, e.head < n) :
    XR W O (hfor 10 11 3 0 rB3) B0 (∑ k ∈ Finset.range as.length, (61 + 7) + 10) (fun tr B =>
      tr = [] ∧ VFr ch3 B0 B ∧ B.a = B0.a ∧ B.e = B0.e ∧
      B.v 22 = (as.filter (fun e => decide (e.head ∈ R ∧ e.head < n))).length) := by
  refine (spi_hfor hW 10 11 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) rB3
    as.length hN (fun _ => 61) (fun k tr B => tr = [] ∧ VFr ch3 B0 B ∧ B.a = B0.a ∧ B.e = B0.e ∧
      B.v 22 = ((as.take k).filter (fun e => decide (e.head ∈ R ∧ e.head < n))).length)
      B0 h3 h0 ?_ ?_ ?_).mono le_rfl ?_
  · rintro k tr B w ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨h1, h2.setv _ _ (by decide), h3, h4, by simpa using h5⟩,
      ⟨h1, h2.setv _ _ (by decide), h3, h4, by simpa using h5⟩⟩
  · exact ⟨rfl, VFr.refl _ _, rfl, rfl, by simp [h22]⟩
  · rintro k hk tr B ⟨rfl, hF, hA, hE, h22'⟩ hi hc ho
    have hh : (as.getD k default).head < n := hhd _ (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk)
    have hph : B.a aPH k = (as.getD k default).head := by rw [hA, hPH k hk]
    have hf : B.a aFL (as.getD k default).head = if (as.getD k default).head ∈ R then 1 else 0 := by
      rw [hA, hFL _ hh]
    refine spt_wp_eq hW rB3 B
      (((B.setv 12 (B.a aPH k)).setv 13 (B.a aFL (as.getD k default).head)).setv 22
        (B.v 22 + B.a aFL (as.getD k default).head)) _ le_rfl ?_ _ ?_
    · simp (config := {decide := true}) only [rB3, seqs, wpI, ISt.setv_v, ISt.setv_a, hi, hph,
        Int.toNat_natCast, if_true, if_false]
      exact ⟨by omega, hwin k (Or.inr hk), by omega, hwin _ (Or.inl hh), trivial⟩
    · refine ⟨⟨rfl, ((hF.setv _ _ (by decide)).setv _ _ (by decide)).setv _ _ (by decide),
        by simp [hA], by simp [hE], ?_⟩, by simp [hi], by simp [hc], by simp [ho]⟩
      simp (config := {decide := true}) only [ISt.setv_v, if_true, if_false, h22', hf,
        spt_take_succ as k hk default, List.filter_append, List.length_append]
      generalize as.getD k default = e at hh ⊢
      by_cases hm : e.head ∈ R <;> simp [hm, hh]
  · rintro tr B ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, by rw [h5, List.take_of_length_le le_rfl]⟩

end loops

end ChenCapacityTerminals.Exact.SPI.SPT


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI.SPT

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

theorem spt_cast_add1 (a : ℕ) : (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) := by push_cast; ring

theorem spt_sete_setv (B : ISt) (x : Fin NV) (w : ℤ) (a : ℕ) (z : ℤ) :
    (B.setv x w).sete a z = (B.sete a z).setv x w := rfl

theorem spt_wrote_push1 {B A : ISt} {p : ℕ} {L : List ℤ} (h : Wrote B A p L) (a : ℕ)
    (ha : a = p + L.length) (x : ℤ) : Wrote (B.sete a x) A p (L ++ [x]) := by
  subst ha; exact spt_wrote_push h x

theorem spt_wrote_push3 {B A : ISt} {p : ℕ} {L : List ℤ} (h : Wrote B A p L) (a : ℕ)
    (ha : a = p + L.length) (x y z : ℤ) :
    Wrote (((B.sete a x).sete (a + 1) y).sete (a + 1 + 1) z) A p (L ++ [x, y, z]) := by
  have h1 := spt_wrote_push1 h a ha x
  have h2 := spt_wrote_push1 h1 (a + 1) (by simp [ha]; omega) y
  have h3 := spt_wrote_push1 h2 (a + 1 + 1) (by simp [ha]; omega) z
  simpa using h3

def arcP (R : Finset ℕ) (n : ℕ) : IntegerArc → Bool := fun e => decide (e.head ∈ R ∧ e.head < n)

def arcG (R : Finset ℕ) (n nB : ℕ) : IntegerArc → IntegerArc := fun e =>
  ⟨if e.tail ∈ R ∧ e.tail < n then rankI R e.tail else nB, rankI R e.head, e.capacity⟩

theorem spt_bRoot_arcs' (Gp : IntegerInput) (r : ℕ) (S : Finset ℕ) (Jl : List ℕ) :
    (bRoot Gp r S Jl).arcs = (Gp.arcs.filter (arcP (regionS Gp.n r S) Gp.n)).map
      (arcG (regionS Gp.n r S) Gp.n (rankI (regionS Gp.n r S) Gp.n)) := rfl

section loops
variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spt_wp_post (hW : 1 ≤ W) (s : HS) (B : ISt) (c : ℕ) (hc : wcostI s ≤ c)
    (P : List IntegerQuery → ISt → Prop) (h : wpI W s (P []) B) : XR W O s B c P :=
  XR.mono (spi_wp_ok hW s _ B h) hc (fun tr X hX => by obtain ⟨rfl, h⟩ := hX; exact h)

abbrev ch4 : ℕ → Prop := fun i => 10 ≤ i ∧ i ≤ 19 ∨ i = 23

theorem spt_L4 (hW : 1 ≤ W) (B0 Ab : ISt) (n p nB : ℕ) (R : Finset ℕ) (as : List IntegerArc)
    (L0 : List ℤ) (hN : (as.length : ℤ) ≤ 2 ^ (W - 1)) (hwin : ∀ k, k < n ∨ k < as.length → Win W k)
    (haddr : ∀ a, a < p + L0.length + 3 * as.length → (a : ℤ) < 2 ^ (W - 1))
    (h0 : B0.v 0 = 1) (h3 : B0.v 3 = as.length) (h20 : B0.v 20 = nB)
    (h23 : B0.v 23 = ((p + L0.length : ℕ) : ℤ))
    (hFL : ∀ v < n, B0.a aFL v = if v ∈ R then 1 else 0) (hRK : ∀ v < n, B0.a aRK v = rankI R v)
    (hPT : ∀ j < as.length, B0.a aPT j = (as.getD j default).tail)
    (hPH : ∀ j < as.length, B0.a aPH j = (as.getD j default).head)
    (hPC : ∀ j < as.length, B0.a aPC j = (as.getD j default).capacity)
    (hend : ∀ e ∈ as, e.tail < n ∧ e.head < n) (hWr : Wrote B0 Ab p L0) :
    XR W O (hfor 10 11 3 0 rB4) B0 (∑ k ∈ Finset.range as.length, (400 + 7) + 10) (fun tr B =>
      tr = [] ∧ VFr ch4 B0 B ∧ B.a = B0.a ∧
      Wrote B Ab p (L0 ++ ((as.filter (arcP R n)).map (arcG R n nB)).flatMap tri) ∧
      B.v 23 = ((p + L0.length + 3 * ((as.filter (arcP R n)).map (arcG R n nB)).length : ℕ) : ℤ)) := by
  refine (spi_hfor hW 10 11 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) rB4
    as.length hN (fun _ => 400) (fun k tr B => tr = [] ∧ VFr ch4 B0 B ∧ B.a = B0.a ∧
      Wrote B Ab p (L0 ++ (((as.take k).filter (arcP R n)).map (arcG R n nB)).flatMap tri) ∧
      B.v 23 = ((p + L0.length + 3 * (((as.take k).filter (arcP R n)).map (arcG R n nB)).length : ℕ)
        : ℤ)) B0 h3 h0 ?_ ?_ ?_).mono le_rfl ?_
  · rintro k tr B w ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨h1, h2.setv _ _ (by decide), h3, h4, by simpa using h5⟩,
      ⟨h1, h2.setv _ _ (by decide), h3, h4, by simpa using h5⟩⟩
  · exact ⟨rfl, VFr.refl _ _, rfl, by simpa using hWr, by simpa using h23⟩
  · rintro k hk tr B ⟨rfl, hF, hA, hE, h23'⟩ hi hc ho
    have hmem : as.getD k default ∈ as := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    have hlen : (((as.take k).filter (arcP R n)).map (arcG R n nB)).length ≤ k := by
      simp only [List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    have h20' : B.v 20 = nB := by rw [hF 20 (by decide), h20]
    have htk := spt_take_succ as k hk default
    generalize hed : as.getD k default = e at hmem htk
    obtain ⟨ht, hh⟩ := hend e hmem
    have hph : B.a aPH k = e.head := by rw [hA, hPH k hk, hed]
    have hpt : B.a aPT k = e.tail := by rw [hA, hPT k hk, hed]
    have hpc : B.a aPC k = e.capacity := by rw [hA, hPC k hk, hed]
    have hrt : B.a aRK e.tail = rankI R e.tail := by rw [hA, hRK _ ht]
    have hrh : B.a aRK e.head = rankI R e.head := by rw [hA, hRK _ hh]
    have hft : B.a aFL e.tail = if e.tail ∈ R then 1 else 0 := by rw [hA, hFL _ ht]
    refine spt_wp_post hW rB4 B 400 (by decide) _ ?_
    by_cases hm : e.head ∈ R
    · have hfh : B.a aFL e.head = 1 := by rw [hA, hFL _ hh, if_pos hm]
      have hP : arcP R n e = true := by simp [arcP, hm, hh]
      simp (config := {decide := true}) only [rB4, rW4, seqs, wpI, ISt.setv_v, ISt.setv_a,
        ISt.sete_v, ISt.sete_a, hi, hph, hpt, hpc, hfh, ho, h23', Int.toNat_natCast, if_true,
        if_false, spt_cast_add1, spt_sete_setv, spt_wrote_setv, hrt, hrh, hft, htk,
        List.filter_append, List.filter_cons, hP, List.filter_nil, List.map_append, List.map_cons,
        List.map_nil, List.flatMap_append, List.length_append, List.length_cons, List.length_nil,
        List.append_nil, hc, h20', true_and, and_true, true_implies, false_implies, implies_true,
        List.flatMap_cons, List.flatMap_nil, Nat.cast_inj]
      refine ⟨by omega, hwin k (Or.inr hk), by omega, hwin _ (Or.inl hh), spi_InR_neg_one,
        by omega, hwin k (Or.inr hk), by omega, hwin _ (Or.inl ht), by omega, hwin _ (Or.inl ht),
        by omega, haddr _ (by omega), by omega, hwin _ (Or.inl hh), by omega, haddr _ (by omega),
        by omega, hwin k (Or.inr hk), by omega, haddr _ (by omega), ?_, hA, ?_, ?_⟩
      · repeat (first | exact hF | refine VFr.setv ?_ _ _ (by decide) | refine VFr.sete ?_ _ _)
      · have := spt_wrote_push3 hE (p + L0.length + 3 * (((as.take k).filter (arcP R n)).map
          (arcG R n nB)).length) (by simp only [List.length_append, spt_tri_len]; ring)
          ((rankI R e.tail - nB) * (if e.tail ∈ R then 1 else 0) + nB) (rankI R e.head) e.capacity
        rw [← List.append_assoc]
        convert this using 2
        simp only [tri, arcG]
        by_cases htr : e.tail ∈ R <;> simp [htr, ht]
      · ring
    · have hfh : B.a aFL e.head = 0 := by rw [hA, hFL _ hh, if_neg hm]
      have hP : arcP R n e = false := by simp [arcP, hm]
      simp (config := {decide := true}) only [rB4, seqs, wpI, ISt.setv_v, ISt.setv_a,
        hi, hph, hfh, Int.toNat_natCast, if_true, if_false, spt_wrote_setv, htk,
        List.filter_append, List.filter_cons, hP, List.filter_nil, List.append_nil, hc, ho, true_and,
        and_true, true_implies, false_implies, implies_true]
      refine ⟨by omega, hwin k (Or.inr hk), by omega, hwin _ (Or.inl hh),
        by simpa using spi_InR_zero, ?_, hA, hE, h23'⟩
      repeat (first | exact hF | refine VFr.setv ?_ _ _ (by decide))
  · rintro tr B ⟨h1, h2, h3, h4, h5⟩
    rw [List.take_of_length_le le_rfl] at h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩

abbrev ch5 : ℕ → Prop := fun i => 10 ≤ i ∧ i ≤ 19 ∨ i = 23

theorem spt_L5 (hW : 1 ≤ W) (B0 Ab : ISt) (n p : ℕ) (R J : Finset ℕ) (L0 : List ℤ)
    (hN : (n : ℤ) ≤ 2 ^ (W - 1)) (hwin : ∀ k < n, Win W k)
    (haddr : ∀ a, a < p + L0.length + n → (a : ℤ) < 2 ^ (W - 1))
    (h0 : B0.v 0 = 1) (h1 : B0.v 1 = n) (h23 : B0.v 23 = ((p + L0.length : ℕ) : ℤ))
    (hJ : ∀ v < n, B0.a aJ v = if v ∈ J then 1 else 0) (hRK : ∀ v < n, B0.a aRK v = rankI R v)
    (hWr : Wrote B0 Ab p L0) :
    XR W O (hfor 10 11 1 0 rB5) B0 (∑ k ∈ Finset.range n, (100 + 7) + 10) (fun tr B =>
      tr = [] ∧ VFr ch5 B0 B ∧ B.a = B0.a ∧
      Wrote B Ab p (L0 ++ (listOf n J).map (fun v : ℕ => ((rankI R v : ℕ) : ℤ))) ∧
      B.v 23 = ((p + L0.length + rankI J n : ℕ) : ℤ)) := by
  refine spi_hfor hW 10 11 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) rB5
    n hN (fun _ => 100) (fun k tr B => tr = [] ∧ VFr ch5 B0 B ∧ B.a = B0.a ∧
      Wrote B Ab p (L0 ++ (listOf k J).map (fun v : ℕ => ((rankI R v : ℕ) : ℤ))) ∧
      B.v 23 = ((p + L0.length + rankI J k : ℕ) : ℤ)) B0 h1 h0 ?_ ?_ ?_
  · rintro k tr B w ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨h1, h2.setv _ _ (by decide), h3, h4, by simpa using h5⟩,
      ⟨h1, h2.setv _ _ (by decide), h3, h4, by simpa using h5⟩⟩
  · exact ⟨rfl, VFr.refl _ _, rfl, by simpa [listOf] using hWr, by simpa [rankI] using h23⟩
  · rintro k hk tr B ⟨rfl, hF, hA, hE, h23'⟩ hi hc ho
    have hle : rankI J k ≤ k := spt_rank_le J k
    have hrk : B.a aRK k = rankI R k := by rw [hA, hRK k hk]
    refine spt_wp_post hW rB5 B 100 (by decide) _ ?_
    by_cases hm : k ∈ J
    · have hj : B.a aJ k = 1 := by rw [hA, hJ k hk, if_pos hm]
      simp (config := {decide := true}) only [rB5, seqs, wpI, ISt.setv_v, ISt.setv_a,
        ISt.sete_v, ISt.sete_a, hi, hj, ho, h23', Int.toNat_natCast, if_true, if_false,
        spt_cast_add1, spt_sete_setv, spt_wrote_setv, hrk, spt_listOf_succ, hm, List.map_append,
        List.map_cons, List.map_nil, spt_rank_succ, hc, true_and, and_true, true_implies,
        false_implies, Nat.cast_inj]
      refine ⟨by omega, hwin k hk, spi_InR_neg_one, by omega, hwin k hk, by omega,
        haddr _ (by omega), ?_, hA, ?_, by ring⟩
      · repeat (first | exact hF | refine VFr.setv ?_ _ _ (by decide) | refine VFr.sete ?_ _ _)
      · have := spt_wrote_push1 hE (p + L0.length + rankI J k)
          (by simp only [List.length_append, List.length_map, spt_listOf_len]; ring) (rankI R k)
        rw [← List.append_assoc]; exact this
    · have hj : B.a aJ k = 0 := by rw [hA, hJ k hk, if_neg hm]
      simp (config := {decide := true}) only [rB5, seqs, wpI, ISt.setv_v, ISt.setv_a,
        hi, hj, Int.toNat_natCast, if_true, if_false, spt_wrote_setv, spt_listOf_succ, hm,
        List.append_nil, spt_rank_succ, add_zero, hc, ho, true_and, and_true, true_implies,
        false_implies]
      refine ⟨by omega, hwin k hk, by simpa using spi_InR_zero, ?_, hA, hE, h23'⟩
      repeat (first | exact hF | refine VFr.setv ?_ _ _ (by decide))

theorem spt_L6 (hW : 1 ≤ W) (B0 Ab : ISt) (n p : ℕ) (R : Finset ℕ) (L0 : List ℤ)
    (hN : (n : ℤ) ≤ 2 ^ (W - 1)) (hwin : ∀ k < n, Win W k)
    (haddr : ∀ a, a < p + L0.length + n → (a : ℤ) < 2 ^ (W - 1))
    (h0 : B0.v 0 = 1) (h1 : B0.v 1 = n) (h23 : B0.v 23 = ((p + L0.length : ℕ) : ℤ))
    (hFL : ∀ v < n, B0.a aFL v = if v ∈ R then 1 else 0) (hWr : Wrote B0 Ab p L0) :
    XR W O (hfor 10 11 1 0 rB6) B0 (∑ k ∈ Finset.range n, (100 + 7) + 10) (fun tr B =>
      tr = [] ∧ VFr ch5 B0 B ∧ B.a = B0.a ∧
      Wrote B Ab p (L0 ++ (listOf n R).map (fun v : ℕ => (v : ℤ))) ∧
      B.v 23 = ((p + L0.length + rankI R n : ℕ) : ℤ)) := by
  refine spi_hfor hW 10 11 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) rB6
    n hN (fun _ => 100) (fun k tr B => tr = [] ∧ VFr ch5 B0 B ∧ B.a = B0.a ∧
      Wrote B Ab p (L0 ++ (listOf k R).map (fun v : ℕ => (v : ℤ))) ∧
      B.v 23 = ((p + L0.length + rankI R k : ℕ) : ℤ)) B0 h1 h0 ?_ ?_ ?_
  · rintro k tr B w ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨h1, h2.setv _ _ (by decide), h3, h4, by simpa using h5⟩,
      ⟨h1, h2.setv _ _ (by decide), h3, h4, by simpa using h5⟩⟩
  · exact ⟨rfl, VFr.refl _ _, rfl, by simpa [listOf] using hWr, by simpa [rankI] using h23⟩
  · rintro k hk tr B ⟨rfl, hF, hA, hE, h23'⟩ hi hc ho
    have hle : rankI R k ≤ k := spt_rank_le R k
    refine spt_wp_post hW rB6 B 100 (by decide) _ ?_
    by_cases hm : k ∈ R
    · have hj : B.a aFL k = 1 := by rw [hA, hFL k hk, if_pos hm]
      simp (config := {decide := true}) only [rB6, seqs, wpI, ISt.setv_v, ISt.setv_a,
        ISt.sete_v, ISt.sete_a, hi, hj, ho, h23', Int.toNat_natCast, if_true, if_false,
        spt_cast_add1, spt_sete_setv, spt_wrote_setv, spt_listOf_succ, hm, List.map_append,
        List.map_cons, List.map_nil, spt_rank_succ, hc, true_and, and_true, true_implies,
        false_implies, Nat.cast_inj]
      refine ⟨by omega, hwin k hk, spi_InR_neg_one, by omega, haddr _ (by omega), ?_, hA, ?_,
        by ring⟩
      · repeat (first | exact hF | refine VFr.setv ?_ _ _ (by decide) | refine VFr.sete ?_ _ _)
      · have := spt_wrote_push1 hE (p + L0.length + rankI R k)
          (by simp only [List.length_append, List.length_map, spt_listOf_len]; ring) (k : ℤ)
        rw [← List.append_assoc]; exact this
    · have hj : B.a aFL k = 0 := by rw [hA, hFL k hk, if_neg hm]
      simp (config := {decide := true}) only [rB6, seqs, wpI, ISt.setv_v, ISt.setv_a,
        hi, hj, Int.toNat_natCast, if_true, if_false, spt_wrote_setv, spt_listOf_succ, hm,
        List.append_nil, spt_rank_succ, add_zero, hc, ho, true_and, and_true, true_implies,
        false_implies]
      refine ⟨by omega, hwin k hk, by simpa using spi_InR_zero, ?_, hA, hE, h23'⟩
      repeat (first | exact hF | refine VFr.setv ?_ _ _ (by decide))

end loops

end ChenCapacityTerminals.Exact.SPI.SPT


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI.SPT

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

theorem spt_valb {W : ℕ} {G : IntegerInput} {FP : ℕ} (h : ValB W G FP) :
    1 ≤ W ∧ (∀ k, k ≤ FP → Win W k) ∧ (∀ a, a ≤ FP → (a : ℤ) < 2 ^ (W - 1)) ∧
      2 ^ 20 * (FP + 1) ≤ 2 ^ (W - 1) := by
  unfold ValB at h
  generalize hK : (2 : ℕ) ^ 20 = K at h
  have hK1 : 132 ≤ K := by rw [← hK]; norm_num
  have hX : 1 ≤ (G.n + G.arcs.length + tcap G + 2) ^ 6 := Nat.one_le_pow _ _ (by omega)
  have h1 : K * (FP + 1) ≤ 2 ^ (W - 1) := by
    have : K * (FP + 1) * 1 ≤ K * (FP + 1) * (G.n + G.arcs.length + tcap G + 2) ^ 6 :=
      Nat.mul_le_mul_left _ hX
    omega
  have hKF : K ≤ K * (FP + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hKF2 : 132 + 32 * FP ≤ K * (FP + 1) := by nlinarith
  have hW : 1 ≤ W := by
    by_contra hc
    have : W - 1 = 0 := by omega
    rw [this] at h1; simp at h1; omega
  refine ⟨hW, fun k hk => ?_, fun a ha => ?_, h1⟩
  · unfold Win; omega
  · have : a < 2 ^ (W - 1) := by omega
    exact_mod_cast this

theorem spt_toNat6 : Int.toNat 6 = 6 := rfl

section steps
variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spt_setup (hW : 1 ≤ W) (A : ISt) (n r m : ℕ) (hn : A.v gN = n) (hr : A.v gR = r)
    (hm : A.a aG 0 = m) (hwin0 : Win W 0) :
    XR W O rSetup A (wcostI rSetup) (fun tr X => tr = [] ∧ X.v 0 = 1 ∧ X.v 1 = n ∧ X.v 2 = r ∧
      X.v 3 = m ∧ X.v 4 = A.v gFP ∧ X.v 20 = 0 ∧ X.v 21 = 0 ∧ X.v 22 = 0 ∧
      VFr (· < 24) A X ∧ X.a = A.a ∧ X.e = A.e) := by
  refine spi_wp_ok hW rSetup _ A ?_
  simp (config := {decide := true}) only [rSetup, seqs, wpI, ISt.setv_v, ISt.setv_a, ISt.setv_e,
    gN, gR, gFP, if_true, if_false, Int.toNat_zero, true_and, and_true]
  refine ⟨hwin0, by simpa [gN] using hn, by simpa [gR] using hr, by simpa using hm, ?_⟩
  repeat (first | exact VFr.refl _ _ | refine VFr.setv ?_ _ _ (by decide))

theorem spt_fix (hW : 1 ≤ W) (B : ISt) (r : ℕ) (hr : B.v 2 = r) (hwin : Win W r) :
    XR W O rFix B (wcostI rFix) (fun tr X => tr = [] ∧
      X = (B.setv 12 0).seta aFL r 0) := by
  refine spi_wp_ok hW rFix _ B ?_
  simp (config := {decide := true}) only [rFix, seqs, wpI, ISt.setv_v, hr, if_true, if_false,
    Int.toNat_natCast]
  exact ⟨by omega, hwin, trivial⟩

theorem spt_hdr (hW : 1 ≤ W) (B Ab : ISt) (p nB mm : ℕ) (hp : B.v 4 = p) (h0 : B.v 0 = 1)
    (h20 : B.v 20 = nB) (h22 : B.v 22 = mm) (hE : B.e = Ab.e)
    (haddr : ((p + 3 : ℕ) : ℤ) < 2 ^ (W - 1)) :
    XR W O rHdr B (wcostI rHdr) (fun tr X => tr = [] ∧ VFr (fun i => i = 12 ∨ i = 23) B X ∧
      X.a = B.a ∧ Wrote X Ab p [((nB + 1 : ℕ) : ℤ), (mm : ℤ), (nB : ℤ), 0] ∧
      X.v 23 = ((p + 4 : ℕ) : ℤ)) := by
  refine spi_wp_ok hW rHdr _ B ?_
  simp (config := {decide := true}) only [rHdr, seqs, wpI, ISt.setv_v, ISt.setv_a, ISt.sete_v,
    ISt.sete_a, hp, h0, h20, h22, if_true, if_false, Int.toNat_natCast, spt_cast_add1,
    spt_sete_setv, spt_wrote_setv, true_and, and_true]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
  · repeat (first | exact VFr.refl _ _ | refine VFr.setv ?_ _ _ (by decide) |
      refine VFr.sete ?_ _ _)
  · have h0' : Wrote B Ab p [] := by intro a; simp [hE]
    have := spt_wrote_push1 (spt_wrote_push3 h0' p (by simp) ((nB + 1 : ℕ) : ℤ) mm nB)
      (p + 1 + 1 + 1) (by simp) 0
    simpa using this

theorem spt_mid (hW : 1 ≤ W) (B Ab : ISt) (p : ℕ) (L : List ℤ) (h0 : B.v 0 = 1)
    (h23 : B.v 23 = ((p + L.length : ℕ) : ℤ)) (hWr : Wrote B Ab p L)
    (haddr : ((p + L.length : ℕ) : ℤ) < 2 ^ (W - 1)) :
    XR W O rMid B (wcostI rMid) (fun tr X => tr = [] ∧ VFr (· = 23) B X ∧ X.a = B.a ∧
      Wrote X Ab p (L ++ [B.v 21]) ∧ X.v 23 = ((p + L.length + 1 : ℕ) : ℤ)) := by
  refine spi_wp_ok hW rMid _ B ?_
  simp (config := {decide := true}) only [rMid, seqs, wpI, ISt.setv_v, ISt.setv_a, ISt.sete_v,
    ISt.sete_a, h0, h23, if_true, if_false, Int.toNat_natCast, spt_cast_add1,
    spt_sete_setv, spt_wrote_setv, true_and, and_true]
  exact ⟨by omega, haddr, ((VFr.refl _ _).sete _ _).setv _ _ rfl, spt_wrote_push1 hWr _ rfl _⟩

theorem spt_end (hW : 1 ≤ W) (B Ab : ISt) (p : ℕ) (L : List ℤ) (h0 : B.v 0 = 1)
    (h23 : B.v 23 = ((p + L.length : ℕ) : ℤ)) (hWr : Wrote B Ab p L)
    (haddr : ((p + L.length : ℕ) : ℤ) < 2 ^ (W - 1)) (hwin : Win W 6) :
    XR W O rEnd B (wcostI rEnd) (fun tr X => tr = [] ∧
      VFr (fun i => i = 12 ∨ i = 23 ∨ i = 56) B X ∧
      (∀ t j, X.a t j = if t = aG ∧ j = 6 then B.v 4 else B.a t j) ∧
      Wrote X Ab p (L ++ [B.v 2]) ∧ X.v gFP = ((p + L.length + 1 : ℕ) : ℤ)) := by
  refine spi_wp_ok hW rEnd _ B ?_
  simp (config := {decide := true}) only [rEnd, seqs, wpI, ISt.setv_v, ISt.setv_a, ISt.sete_v,
    ISt.sete_a, ISt.seta_v, ISt.seta_e, h0, h23, if_true, if_false, Int.toNat_natCast,
    spt_cast_add1, spt_sete_setv, spt_wrote_setv, spt_wrote_seta, true_and, and_true, gFP, spt_toNat6]
  refine ⟨by omega, haddr, hwin, ?_, ?_, spt_wrote_push1 hWr _ rfl _⟩
  · repeat (first | exact VFr.refl _ _ | refine VFr.setv ?_ _ _ (by decide) |
      refine VFr.sete ?_ _ _ | refine VFr.seta ?_ _ _ _)
  · intro t j; simp only [ISt.seta_a, ISt.setv_a, ISt.sete_a]

end steps

end ChenCapacityTerminals.Exact.SPI.SPT


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI.SPT

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

theorem VFr.mono {ch ch' : ℕ → Prop} {A B : ISt} (h : VFr ch A B) (hc : ∀ i, ch i → ch' i) :
    VFr ch' A B := fun x hx => h x (fun h' => hx (hc _ h'))

theorem spt_blk_root (Gp : IntegerInput) (r : ℕ) (S J : Finset ℕ) (hr : r < Gp.n)
    (hJR : J ⊆ regionS Gp.n r S) :
    blk (bRoot Gp r S (listOf Gp.n J)) =
      [((rankI (regionS Gp.n r S) Gp.n + 1 : ℕ) : ℤ),
        (((Gp.arcs.filter (arcP (regionS Gp.n r S) Gp.n)).map (arcG (regionS Gp.n r S) Gp.n
          (rankI (regionS Gp.n r S) Gp.n))).length : ℤ),
        ((rankI (regionS Gp.n r S) Gp.n : ℕ) : ℤ), 0] ++
      ((Gp.arcs.filter (arcP (regionS Gp.n r S) Gp.n)).map (arcG (regionS Gp.n r S) Gp.n
          (rankI (regionS Gp.n r S) Gp.n))).flatMap tri ++
      [((rankI J Gp.n : ℕ) : ℤ)] ++
      (listOf Gp.n J).map (fun v : ℕ => ((rankI (regionS Gp.n r S) v : ℕ) : ℤ)) ++
      (listOf Gp.n (regionS Gp.n r S)).map (fun v : ℕ => (v : ℤ)) ++ [(r : ℤ)] := by
  unfold blk
  rw [spt_bRoot_arcs', spt_bRoot_J Gp r S J hJR, spt_bRoot_phi Gp r S _ hr, spt_bRoot_k,
    spt_bRoot_rt]
  simp only [List.length_map, spt_listOf_len, List.map_map, List.map_append, List.map_cons,
    List.map_nil, List.append_assoc]
  rfl

theorem spt_root_phi_len (Gp : IntegerInput) (r : ℕ) (S : Finset ℕ) (Jl : List ℕ) (hr : r < Gp.n) :
    (bRoot Gp r S Jl).phi.length = (bRoot Gp r S Jl).k := by
  rw [spt_bRoot_phi Gp r S Jl hr, spt_bRoot_k]; simp [spt_listOf_len]

theorem spt_blk_len (nd : INode) (hph : nd.phi.length = nd.k) : (blk nd).length = nodeSz nd := by
  unfold blk nodeSz
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, spt_tri_len, hph]
  ring

theorem spt_mem_region (n r : ℕ) (S : Finset ℕ) (v : ℕ) :
    v ∈ regionS n r S ↔ v < n ∧ v ≠ r ∧ v ∉ S := by
  simp [regionS]

def rootCost (n m : ℕ) : ℕ := wcostI rSetup + ((∑ k ∈ Finset.range n, (61 + 7) + 10) +
  (wcostI rFix + ((∑ k ∈ Finset.range n, (92 + 7) + 10) + ((∑ k ∈ Finset.range m, (61 + 7) + 10) +
  (wcostI rHdr + ((∑ k ∈ Finset.range m, (400 + 7) + 10) + (wcostI rMid +
  ((∑ k ∈ Finset.range n, (100 + 7) + 10) + ((∑ k ∈ Finset.range n, (100 + 7) + 10) +
  (wcostI rEnd + 0))))))))))

theorem spt_rootCost (n m : ℕ) : rootCost n m ≤ 1000 * (n + m + 1) := by
  obtain ⟨-, -, -, -, -, -, h1, h2, h3, h4, h5⟩ := spt_rcosts
  unfold rootCost
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  omega

set_option maxHeartbeats 1000000 in
theorem spt_root_main : RootSpec rootProg := by
  refine ⟨1000, ?_⟩
  intro W O G r S J A hG hr hreach hGp hFr hS hJ hJR hV
  obtain ⟨hW, hwin, haddr, -⟩ := spt_valb hV
  have hmsz : msz (prepG G r) = G.n + (prepG G r).arcs.length := rfl
  have hpv : A.v gFP = ((fpOf A : ℕ) : ℤ) := (Int.toNat_of_nonneg hFr.1).symm
  have hend : ∀ e ∈ (prepG G r).arcs, e.tail < G.n ∧ e.head < G.n := fun e he =>
    ⟨(SPP.spp_prep_props G hG r e he).1, (SPP.spp_prep_props G hG r e he).2.1⟩
  have hN : (G.n : ℤ) ≤ 2 ^ (W - 1) := (haddr G.n (by rw [hmsz]; nlinarith)).le
  have hM : ((prepG G r).arcs.length : ℤ) ≤ 2 ^ (W - 1) :=
    (haddr _ (by rw [hmsz]; nlinarith)).le
  have hwn : ∀ k < G.n, Win W k := fun k hk => hwin k (by rw [hmsz]; nlinarith)
  have hwnm : ∀ k, k < G.n ∨ k < (prepG G r).arcs.length → Win W k := fun k hk =>
    hwin k (by rw [hmsz]; rcases hk with hk | hk <;> nlinarith)
  have hAd : ∀ a, a ≤ fpOf A + 6 * (G.n + (prepG G r).arcs.length) + 6 → (a : ℤ) < 2 ^ (W - 1) :=
    fun a ha => haddr a (by rw [hmsz]; nlinarith)
  have hRm := spt_mem_region G.n r S

  have hk0 : ∀ j < (prepG G r).arcs.length, A.a aPT j = ((prepG G r).arcs.getD j default).tail :=
    fun j hj => (hGp.harc j hj).1
  have hk1 : ∀ j < (prepG G r).arcs.length, A.a aPH j = ((prepG G r).arcs.getD j default).head :=
    fun j hj => (hGp.harc j hj).2.1
  have hk2 : ∀ j < (prepG G r).arcs.length, A.a aPC j =
      ((prepG G r).arcs.getD j default).capacity := fun j hj => (hGp.harc j hj).2.2
  refine XR.mono (c := rootCost G.n (prepG G r).arcs.length) ?_
    (by have := spt_rootCost G.n (prepG G r).arcs.length; rw [hmsz]; omega) (fun _ _ h => h)
  · unfold rootProg rootCost
    refine XR.seqs_cons0 (spt_setup hW A G.n r (prepG G r).arcs.length hGp.hn hGp.hr hGp.hm
      (hwin 0 (by omega))) (fun A1 hA1 => ?_)
    obtain ⟨h1_0, h1_1, h1_2, h1_3, h1_4, h1_20, h1_21, h1_22, h1F, h1A, h1E⟩ := hA1
    refine XR.seqs_cons0 (spt_L1 hW A1 G.n hN hwn h1_0 h1_1) (fun A2 hA2 => ?_)
    obtain ⟨h2F, h2A, h2E, h2FL⟩ := hA2
    refine XR.seqs_cons0 (spt_fix hW A2 r (by rw [h2F 2 (by decide), h1_2]) (hwn r hr))
      (fun A3 hA3 => ?_)
    subst hA3
    have h3F : VFr (· = 12) A2 ((A2.setv 12 0).seta aFL r 0) :=
      ((VFr.refl (fun i => i = 12) A2).setv 12 0 rfl).seta _ _ _
    have h3A : AFr (· = aFL) A2 ((A2.setv 12 0).seta aFL r 0) :=
      (AFr.refl _ _).setv _ _ |>.seta _ _ _ rfl
    set A3 := (A2.setv 12 0).seta aFL r 0 with hA3d
    have hFL3 : ∀ v < G.n, A3.a aFL v = if v ∈ regionS G.n r S then 1 else 0 := by
      intro v hv
      rw [hA3d, ISt.seta_a, ISt.setv_a]
      by_cases hvr : v = r
      · subst hvr; simp [hRm]
      · rw [if_neg (by rintro ⟨-, h⟩; exact hvr h), h2FL v hv, h1A, hS v hv]
        by_cases hvS : v ∈ S <;> simp [hvS, hRm, hv, hvr]
    have hJ3 : ∀ v < G.n, A3.a aJ v = if v ∈ J then 1 else 0 := by
      intro v hv
      rw [h3A aJ (by decide), h2A aJ (by decide), h1A, hJ v hv]
    have r3 : ∀ x : Fin NV, x.val < 10 ∨ 21 < x.val → x.val ≠ 12 → A3.v x = A1.v x := by
      intro x hx hx12
      rw [h3F x hx12, h2F x (by simp only [ch1]; omega)]
    refine XR.seqs_cons0 (spt_L2 hW A3 G.n (regionS G.n r S) J hN hwn
      (by rw [r3 0 (by decide) (by decide), h1_0]) (by rw [r3 1 (by decide) (by decide), h1_1])
      (by rw [h3F 20 (by decide), h2F 20 (by decide), h1_20])
      (by rw [h3F 21 (by decide), h2F 21 (by decide), h1_21]) hFL3 hJ3) (fun A4 hA4 => ?_)
    obtain ⟨h4F, h4A, h4E, h4RK, h4_20, h4_21⟩ := hA4
    have r4 : ∀ x : Fin NV, x.val < 10 ∨ 22 ≤ x.val → A4.v x = A1.v x := by
      intro x hx
      rw [h4F x (by simp only [ch2]; omega), r3 x (by omega) (by omega)]
    have hFL4 : ∀ v < G.n, A4.a aFL v = if v ∈ regionS G.n r S then 1 else 0 := fun v hv => by
      rw [h4A aFL (by decide), hFL3 v hv]
    have hAr4 : ∀ t : Fin NA, t ≠ aFL → t ≠ aRK → ∀ j, A4.a t j = A.a t j := by
      intro t h1 h2 j
      rw [h4A t h2, h3A t h1, h2A t h1, h1A]
    refine XR.seqs_cons0 (spt_L3 hW A4 G.n (regionS G.n r S) (prepG G r).arcs hM hwnm
      (by rw [r4 0 (by decide), h1_0]) (by rw [r4 3 (by decide), h1_3])
      (by rw [r4 22 (by decide), h1_22]) hFL4
      (fun j hj => by rw [hAr4 aPH (by decide) (by decide), hk1 j hj])
      (fun e he => (hend e he).2)) (fun A5 hA5 => ?_)
    obtain ⟨h5F, h5A, h5E, h5_22⟩ := hA5
    have hrJ := spt_rank_le J G.n
    have hrR := spt_rank_le (regionS G.n r S) G.n
    have hOA : (((prepG G r).arcs.filter (arcP (regionS G.n r S) G.n)).map (arcG (regionS G.n r S)
        G.n (rankI (regionS G.n r S) G.n))).length ≤ (prepG G r).arcs.length := by
      rw [List.length_map]; exact List.length_filter_le _ _
    have r5 : ∀ x : Fin NV, x.val < 10 ∨ 22 < x.val → A5.v x = A1.v x := by
      intro x hx
      rw [h5F x (by simp only [ch3]; omega), r4 x (by omega)]
    have h5_20 : A5.v 20 = rankI (regionS G.n r S) G.n := by rw [h5F 20 (by decide), h4_20]
    have h5_21 : A5.v 21 = rankI J G.n := by rw [h5F 21 (by decide), h4_21]
    have h5_4 : A5.v 4 = ((fpOf A : ℕ) : ℤ) := by rw [r5 4 (by decide), h1_4, hpv]
    have h5E' : A5.e = A.e := by rw [h5E, h4E]; exact h2E.trans h1E
    set R := regionS G.n r S with hRd
    set nB := rankI R G.n with hnB
    set OA := ((prepG G r).arcs.filter (arcP R G.n)).map (arcG R G.n nB) with hOAd
    set hdr : List ℤ := [((nB + 1 : ℕ) : ℤ), (OA.length : ℤ), (nB : ℤ), 0] with hhdr
    have hl4 : hdr.length = 4 := rfl
    have hF3 : (OA.flatMap tri).length = 3 * OA.length := spt_tri_len _
    set Jr := (listOf G.n J).map (fun v : ℕ => ((rankI R v : ℕ) : ℤ)) with hJrd
    have hJr : Jr.length = rankI J G.n := by rw [hJrd, List.length_map, spt_listOf_len]
    set Ph := (listOf G.n R).map (fun v : ℕ => (v : ℤ)) with hPhd
    have hPh : Ph.length = nB := by rw [hPhd, List.length_map, spt_listOf_len]
    refine XR.seqs_cons0 (spt_hdr hW A5 A (fpOf A) nB OA.length h5_4
      (by rw [r5 0 (by decide), h1_0]) h5_20
      (by rw [h5_22, hOAd, List.length_map]; rfl) h5E' (hAd _ (by omega))) (fun A6 hA6 => ?_)
    obtain ⟨h6F, h6A, h6W, h6_23⟩ := hA6
    have hA6a : ∀ t, A6.a t = A4.a t := fun t => by rw [h6A, h5A]
    refine XR.seqs_cons0 (spt_L4 hW A6 A G.n (fpOf A) nB R (prepG G r).arcs hdr hM hwnm
      (fun a ha => hAd a (by rw [hl4] at ha; omega))
      (by rw [h6F 0 (by decide), r5 0 (by decide), h1_0])
      (by rw [h6F 3 (by decide), r5 3 (by decide), h1_3])
      (by rw [h6F 20 (by decide), h5_20]) (by rw [h6_23, hl4])
      (fun v hv => by rw [hA6a, hFL4 v hv]) (fun v hv => by rw [hA6a, h4RK v hv])
      (fun j hj => by rw [hA6a, hAr4 aPT (by decide) (by decide), hk0 j hj])
      (fun j hj => by rw [hA6a, hAr4 aPH (by decide) (by decide), hk1 j hj])
      (fun j hj => by rw [hA6a, hAr4 aPC (by decide) (by decide), hk2 j hj]) hend h6W)
      (fun A7 hA7 => ?_)
    obtain ⟨h7F, h7A, h7W, h7_23⟩ := hA7
    rw [← hOAd] at h7_23 h7W
    have h7_21 : A7.v 21 = rankI J G.n := by rw [h7F 21 (by decide), h6F 21 (by decide), h5_21]
    refine XR.seqs_cons0 (spt_mid hW A7 A (fpOf A) (hdr ++ OA.flatMap tri)
      (by rw [h7F 0 (by decide), h6F 0 (by decide), r5 0 (by decide), h1_0])
      (by rw [h7_23, List.length_append, hF3]; congr 1; omega) h7W
      (hAd _ (by simp only [List.length_append, hl4, hF3, hJr, hPh, List.length_singleton, List.length_cons, List.length_nil]; omega))) (fun A8 hA8 => ?_)
    obtain ⟨h8F, h8A, h8W, h8_23⟩ := hA8
    rw [h7_21] at h8W
    have hA8a : ∀ t, A8.a t = A4.a t := fun t => by rw [h8A, h7A, hA6a]
    have r8 : ∀ x : Fin NV, x.val < 10 → A8.v x = A1.v x := by
      intro x hx
      rw [h8F x (by omega), h7F x (by simp only [ch4]; omega), h6F x (by omega), r5 x (by omega)]
    refine XR.seqs_cons0 (spt_L5 hW A8 A G.n (fpOf A) R J
      (hdr ++ OA.flatMap tri ++ [((rankI J G.n : ℕ) : ℤ)]) hN hwn
      (fun a ha => hAd a (by simp only [List.length_append, hl4, hF3, hJr, hPh, List.length_singleton, List.length_cons, List.length_nil] at ha; omega)) (by rw [r8 0 (by decide), h1_0])
      (by rw [r8 1 (by decide), h1_1]) (by rw [h8_23]; simp only [List.length_append, hl4, hF3, hJr, hPh, List.length_singleton, List.length_cons, List.length_nil]; congr 1)
      (fun v hv => by rw [hA8a, hAr4 aJ (by decide) (by decide), hJ v hv])
      (fun v hv => by rw [hA8a, h4RK v hv]) h8W) (fun A9 hA9 => ?_)
    obtain ⟨h9F, h9A, h9W, h9_23⟩ := hA9
    have r9 : ∀ x : Fin NV, x.val < 10 → A9.v x = A1.v x := fun x hx => by
      rw [h9F x (by simp only [ch5]; omega), r8 x hx]
    refine XR.seqs_cons0 (spt_L6 hW A9 A G.n (fpOf A) R
      (hdr ++ OA.flatMap tri ++ [((rankI J G.n : ℕ) : ℤ)] ++ Jr) hN hwn
      (fun a ha => hAd a (by simp only [List.length_append, hl4, hF3, hJr, hPh, List.length_singleton, List.length_cons, List.length_nil] at ha; omega))
      (by rw [r9 0 (by decide), h1_0]) (by rw [r9 1 (by decide), h1_1])
      (by rw [h9_23]; simp only [List.length_append, hl4, hF3, hJr, hPh, List.length_singleton, List.length_cons, List.length_nil]; congr 1; omega)
      (fun v hv => by rw [h9A, hA8a, hFL4 v hv]) h9W) (fun A10 hA10 => ?_)
    obtain ⟨h10F, h10A, h10W, h10_23⟩ := hA10
    have r10 : ∀ x : Fin NV, x.val < 10 → A10.v x = A1.v x := fun x hx => by
      rw [h10F x (by simp only [ch5]; omega), r9 x hx]
    refine XR.seqs_cons0 (spt_end hW A10 A (fpOf A)
      (hdr ++ OA.flatMap tri ++ [((rankI J G.n : ℕ) : ℤ)] ++ Jr ++ Ph)
      (by rw [r10 0 (by decide), h1_0])
      (by rw [h10_23]; simp only [List.length_append, hl4, hF3, hJr, hPh, List.length_singleton, List.length_cons, List.length_nil]; congr 1; omega) h10W
      (hAd _ (by simp only [List.length_append, hl4, hF3, hJr, hPh, List.length_singleton, List.length_cons, List.length_nil]; omega)) (hwin 6 (by omega)))
      (fun A11 hA11 => ?_)
    obtain ⟨h11F, h11A, h11W, h11_FP⟩ := hA11
    rw [r10 2 (by decide), h1_2] at h11W
    have hblk : blk (bRoot (prepG G r) r S (listOf G.n J)) = hdr ++ OA.flatMap tri ++
        [((rankI J G.n : ℕ) : ℤ)] ++ Jr ++ Ph ++ [(r : ℤ)] := spt_blk_root (prepG G r) r S J hr hJR
    have hW11 : Wrote A11 A (fpOf A) (blk (bRoot (prepG G r) r S (listOf G.n J))) := by
      rw [hblk]; exact h11W
    have hph := spt_root_phi_len (prepG G r) r S (listOf G.n J) hr
    have hlen := spt_blk_len _ hph
    have hfp : fpOf A11 = fpOf A + nodeSz (bRoot (prepG G r) r S (listOf G.n J)) := by
      show (A11.v gFP).toNat = _
      rw [h11_FP, Int.toNat_natCast, ← hlen, hblk]
      simp only [List.length_append, List.length_singleton]; omega
    have hArr : ∀ t : Fin NA, t ≠ aFL → t ≠ aRK → t ≠ aG → ∀ j, A11.a t j = A.a t j := by
      intro t h1 h2 h3 j
      rw [h11A, if_neg (fun h => h3 h.1), h10A, h9A, hA8a, hAr4 t h1 h2]
    have hreg : ∀ x : Fin NV, 24 ≤ x.val → x.val ≠ 56 → A11.v x = A.v x := by
      intro x hx hx56
      rw [h11F x (by omega), h10F x (by simp only [ch5]; omega), h9F x (by simp only [ch5]; omega),
        h8F x (by omega), h7F x (by simp only [ch4]; omega), h6F x (by omega),
        r5 x (by omega), h1F x (by omega)]
    have h10_4 : A10.v 4 = A.v gFP := by rw [r10 4 (by decide), h1_4]
    refine XR.skip' ⟨rfl, ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_,
      spt_nodeAt hW11 hph, hfp, ?_, ?_, ?_, hreg _ (by decide) (by decide),
      hreg _ (by decide) (by decide), hreg _ (by decide) (by decide)⟩
    · rintro t (rfl | rfl | rfl | rfl) <;> funext j <;> exact hArr _ (by decide) (by decide)
        (by decide) j
    · intro s hs
      rw [h11A, if_neg (by omega), h10A, h9A, hA8a, hAr4 aG (by decide) (by decide)]
    · exact hreg _ (by decide) (by decide)
    · exact hreg _ (by decide) (by decide)
    · exact hreg _ (by decide) (by decide)
    · exact hreg _ (by decide) (by decide)
    · funext j; exact hArr _ (by decide) (by decide) (by decide) j
    · funext j; exact hArr _ (by decide) (by decide) (by decide) j
    · rw [h11_FP]; positivity
    · intro j hj
      rw [spt_wrote_out hW11 j (Or.inr (by rw [hlen]; unfold fpOf at hj hfp; omega))]
      exact hFr.2 j (by unfold fpOf at hj hfp ⊢; omega)
    · rw [h11A]; simp only [sP0, and_self, if_true]; rw [h10_4, hpv]
    · intro j hj; exact spt_wrote_out hW11 j (Or.inl hj)
    · funext j; exact hArr _ (by decide) (by decide) (by decide) j
    · funext j; exact hArr _ (by decide) (by decide) (by decide) j

end ChenCapacityTerminals.Exact.SPI.SPT


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI.SPT

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

def tSetup : HS := seqs [.setc 0 1, .mov 1 gN, .setc 24 6, .aget 2 aG 24, .eget 3 2, .add 24 2 0,
  .eget 4 24, .add 24 24 0, .eget 5 24, .mov 6 gL, .mov 7 gD, .setc 24 3, .mul 24 24 4, .add 8 2 24,
  .setc 24 5, .add 8 8 24, .setc 9 0, .setc 10 1, .sub 11 10 1]
def tLogB : HS := seqs [.add 10 10 10, .add 9 9 0, .sub 11 10 1]
def tHdr : HS := seqs [.setc 24 3, .add 24 24 9, .mul 24 24 7, .mul 24 24 7, .setc 25 12,
  .mul 12 24 25, .mov 13 gFP, .mov 14 13, .add 24 3 0, .eset 14 24, .add 14 14 0, .add 18 4 3,
  .sub 18 18 0, .eset 14 18, .add 14 14 0, .eset 14 5, .add 14 14 0, .eset 14 3, .add 14 14 0,
  .setc 24 4, .add 15 2 24, .setc 17 0, .sub 16 3 0]
def tB1 : HS := seqs [.eget 24 15, .add 15 15 0, .eget 25 15, .add 15 15 0, .eget 26 15,
  .add 15 15 0, .mul 26 26 12, .eset 14 24, .add 14 14 0, .eset 14 25, .add 14 14 0, .eset 14 26,
  .add 14 14 0]
def tB2 : HS := seqs [.add 24 8 22, .eget 24 24, .aget 24 aMA 24, .mul 24 24 6, .add 17 17 24,
  .eset 14 22, .add 14 14 0, .eset 14 3, .add 14 14 0, .eset 14 24, .add 14 14 0]
def tPre : HS := .mov 19 14
def tPost : HS := seqs [.add 20 19 18, .setc 21 0, .setc 24 4, .add 15 13 24]
def tB3 : HS := seqs [.eget 24 15, .add 15 15 0, .eget 25 15, .add 15 15 0, .eget 26 15,
  .add 15 15 0, .add 24 24 20, .eget 24 24, .add 25 25 20, .eget 25 25, .sub 24 0 24,
  .mul 26 26 24, .mul 26 26 25, .add 21 21 26]
def tEnd : HS := seqs [.sub 24 21 17, .ite 24 (seqs [.setc 25 0, .setc 26 7, .aset aG 26 25])
  (seqs [.setc 26 7, .aset aG 26 0]), .add 24 20 3, .add 24 24 0, .mov gFP 24]

def testProg : HS := seqs [tSetup, .loop 11 tLogB, tHdr, hfor 22 23 4 0 tB1, hfor 22 23 16 0 tB2,
  tPre, .flow 13 19, tPost, hfor 22 23 18 0 tB3, tEnd]

theorem spt_tcosts : wcostI tSetup ≤ 100 ∧ wcostI tLogB = 3 ∧ wcostI tHdr ≤ 100 ∧
    wcostI tB1 ≤ 30 ∧ wcostI tB2 ≤ 60 ∧ wcostI tPre = 2 ∧ wcostI tPost ≤ 20 ∧ wcostI tB3 ≤ 30 ∧
    wcostI tEnd ≤ 60 := by
  refine ⟨?_, rfl, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩ <;> decide

def scl (D : ℕ) (e : IntegerArc) : IntegerArc := ⟨e.tail, e.head, D * e.capacity⟩

noncomputable def snk (Gp : IntegerInput) (r : ℕ) (S : Finset ℕ) (L : ℕ) (x : ℕ) : IntegerArc :=
  ⟨x, rankI (regionS Gp.n r S) Gp.n + 1,
    L * amass Gp r ((listOf Gp.n (regionS Gp.n r S)).getD x 0)⟩

theorem spt_range_filter (k : ℕ) : (List.range (k + 1)).filter (· ≠ k) = List.range k := by
  rw [List.range_succ, List.filter_append]
  have h1 : (List.range k).filter (· ≠ k) = List.range k :=
    List.filter_eq_self.2 (by intro x hx; simp [(List.mem_range.1 hx).ne])
  rw [h1]; simp

section
variable (Gp : IntegerInput) (r : ℕ) (S : Finset ℕ) (d L : ℕ)

theorem spt_testQ_n : (testQ Gp r S d L).graph.n = rankI (regionS Gp.n r S) Gp.n + 2 := rfl
theorem spt_testQ_src : (testQ Gp r S d L).source = rankI (regionS Gp.n r S) Gp.n := rfl
theorem spt_testQ_snk : (testQ Gp r S d L).sink = rankI (regionS Gp.n r S) Gp.n + 1 := rfl

theorem spt_testQ_arcs (hr : r < Gp.n) : (testQ Gp r S d L).graph.arcs =
    (bRoot Gp r S []).arcs.map (scl (testD Gp.n d)) ++
      (List.range (rankI (regionS Gp.n r S) Gp.n)).map (snk Gp r S L) := by
  show (bRoot Gp r S []).arcs.map _ ++ ((List.range (bRoot Gp r S []).k).filter
    (· ≠ (bRoot Gp r S []).rt)).map _ = _
  rw [spt_bRoot_k, spt_bRoot_rt, spt_range_filter]
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [spt_bRoot_ph_lt Gp r S [] hr x (List.mem_range.1 hx)]; rfl

theorem spt_testTotal (hr : r < Gp.n) : testTotal Gp r S L =
    ((List.range (rankI (regionS Gp.n r S) Gp.n)).map (fun x => (snk Gp r S L x).capacity)).sum := by
  show (((List.range (bRoot Gp r S []).k).filter (· ≠ (bRoot Gp r S []).rt)).map _).sum = _
  rw [spt_bRoot_k, spt_bRoot_rt, spt_range_filter]
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [spt_bRoot_ph_lt Gp r S [] hr x (List.mem_range.1 hx)]; rfl

theorem spt_testQ_valid (hr : r < Gp.n) : (testQ Gp r S d L).Valid := by
  refine ⟨⟨by rw [spt_testQ_n]; omega, fun e he => ?_⟩, by rw [spt_testQ_src, spt_testQ_n]; omega,
    by rw [spt_testQ_snk, spt_testQ_n]; omega, by rw [spt_testQ_src, spt_testQ_snk]; omega⟩
  rw [spt_testQ_n]
  rw [spt_testQ_arcs Gp r S d L hr, List.mem_append] at he
  rcases he with he | he
  · rw [spt_bRoot_arcs', List.map_map, List.mem_map] at he
    obtain ⟨a, ha, rfl⟩ := he
    have ha' := (List.mem_filter.1 ha).2
    simp only [arcP, decide_eq_true_eq] at ha'
    have hlt := spt_rank_lt _ ha'.1 ha'.2
    refine ⟨?_, ?_⟩
    · simp only [Function.comp, scl, arcG]; split_ifs with h
      · have := spt_rank_lt _ h.1 h.2; omega
      · omega
    · simp only [Function.comp, scl, arcG]; omega
  · rw [List.mem_map] at he
    obtain ⟨x, hx, rfl⟩ := he
    simp only [snk]; have := List.mem_range.1 hx; omega

end

end ChenCapacityTerminals.Exact.SPI.SPT


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI.SPT

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

section steps
variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spt_tsetup (hW : 1 ≤ W) (A : ISt) (n p k m rt L d : ℕ) (hn : A.v gN = n)
    (hp : A.a aG 6 = p) (hk : A.e p = k) (hm : A.e (p + 1) = m) (hrt : A.e (p + 1 + 1) = rt)
    (hL : A.v gL = L) (hd : A.v gD = d) (hwin6 : Win W 6) (hpa : ((p + 2 : ℕ) : ℤ) < 2 ^ (W - 1)) :
    XR W O tSetup A (wcostI tSetup) (fun tr X => tr = [] ∧ X.v 0 = 1 ∧ X.v 1 = n ∧ X.v 2 = p ∧
      X.v 3 = k ∧ X.v 4 = m ∧ X.v 5 = rt ∧ X.v 6 = L ∧ X.v 7 = d ∧
      X.v 8 = ((p + 3 * m + 5 : ℕ) : ℤ) ∧ X.v 9 = 0 ∧ X.v 10 = 1 ∧ X.v 11 = 1 - n ∧
      VFr (· < 25) A X ∧ X.a = A.a ∧ X.e = A.e) := by
  refine spi_wp_ok hW tSetup _ A ?_
  simp (config := {decide := true}) only [tSetup, seqs, wpI, ISt.setv_v, ISt.setv_a, ISt.setv_e,
    gN, gL, gD, if_true, if_false, spt_toNat6, hp, Int.toNat_natCast, spt_cast_add1, hk, hm, hrt,
    true_and, and_true]
  have hn' : A.v 57 = n := hn
  refine ⟨hwin6, by omega, by omega, by omega, by omega, by omega, by omega,
    hn', hL, hd, by push_cast; ring, by rw [hn'], ?_⟩
  repeat (first | exact VFr.refl _ _ | refine VFr.setv ?_ _ _ (by decide))

abbrev chG : ℕ → Prop := fun i => 9 ≤ i ∧ i ≤ 11

theorem spt_tlog (hW : 1 ≤ W) (B0 : ISt) (n : ℕ) (hn1 : 1 ≤ n) (hnW : 2 * (n : ℤ) < 2 ^ (W - 1))
    (h0 : B0.v 0 = 1) (h1 : B0.v 1 = n) (h9 : B0.v 9 = 0) (h10 : B0.v 10 = 1)
    (h11 : B0.v 11 = 1 - n) :
    XR W O (.loop 11 tLogB) B0 (8 * n + 5) (fun tr X => tr = [] ∧ VFr chG B0 X ∧ X.a = B0.a ∧
      X.e = B0.e ∧ X.v 9 = ceilLog₂ n ∧ ceilLog₂ n ≤ n) := by
  have key := spi_loop_while (O := O) hW 11 tLogB (fun tr B => tr = [] ∧ VFr chG B0 B ∧
      B.a = B0.a ∧ B.e = B0.e ∧ ∃ l : ℕ, B.v 9 = l ∧ B.v 10 = ((2 ^ l : ℕ) : ℤ) ∧
        (l = 0 ∨ 2 ^ (l - 1) < n) ∧ B.v 11 = ((2 ^ l : ℕ) : ℤ) - n)
    (fun B => ((n : ℤ) - B.v 10).toNat) 3 ?_ ?_ [] B0 ⟨rfl, VFr.refl _ _, rfl, rfl, 0,
      by simpa using h9, by simpa using h10, Or.inl rfl, by simpa using h11⟩
  · refine key.mono ?_ ?_
    · simp only [h10]; omega
    · rintro tr X ⟨⟨rfl, hF, hA, hE, l, h9', h10', hl, h11'⟩, hc⟩
      have hle : n ≤ 2 ^ l := by
        have : ¬ (((2 ^ l : ℕ) : ℤ) - n < 0) := by rwa [← h11']
        omega
      have hcl := spt_ceilLog n l hn1 hle hl
      refine ⟨rfl, hF, hA, hE, by rw [h9', hcl], ?_⟩
      rw [hcl]
      rcases hl with hl | hl
      · omega
      · have := Nat.lt_two_pow_self (n := l - 1); omega
  · rintro tr B ⟨-, -, -, -, l, -, -, hl, h11'⟩
    rw [h11']
    have h2l : 2 ^ l < 2 * n := by
      by_cases hl0 : l = 0
      · subst hl0; simp; omega
      · have : 2 ^ l = 2 * 2 ^ (l - 1) := by
          rw [← pow_succ']; congr 1; omega
        rcases hl with hl | hl
        · omega
        · omega
    have : ((2 ^ l : ℕ) : ℤ) < 2 * n := by exact_mod_cast h2l
    have : (0 : ℤ) ≤ ((2 ^ l : ℕ) : ℤ) := by positivity
    constructor <;> omega
  · rintro tr B ⟨rfl, hF, hA, hE, l, h9', h10', hl, h11'⟩ hc
    have hb0 : B.v 0 = 1 := by rw [hF 0 (by decide), h0]
    have hb1 : B.v 1 = n := by rw [hF 1 (by decide), h1]
    refine spt_wp_post hW tLogB B 3 (by decide) _ ?_
    simp (config := {decide := true}) only [tLogB, seqs, wpI, ISt.setv_v, ISt.setv_a, ISt.setv_e,
      if_true, if_false, hb0, hb1, h9', h10', true_and, and_true]
    have hlt : 2 ^ l < n := by
      have : ((2 ^ l : ℕ) : ℤ) - n < 0 := by rwa [← h11']
      omega
    have hp1 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
    refine ⟨⟨?_, hA, hE, l + 1, by push_cast; ring, by rw [pow_succ]; push_cast; ring,
      Or.inr (by simpa using hlt), by rw [pow_succ]; push_cast; ring⟩, ?_⟩
    · repeat (first | exact hF | refine VFr.setv ?_ _ _ (by decide))
    · have : ((2 ^ l : ℕ) : ℤ) < n := by exact_mod_cast hlt
      have : (1 : ℤ) ≤ ((2 ^ l : ℕ) : ℤ) := by exact_mod_cast hp1
      omega

end steps

end ChenCapacityTerminals.Exact.SPI.SPT


end


