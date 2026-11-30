-- Prove2me | Definitions.hex_13.hex_3f.Def_CCT_SPC_U19
-- name    : CCT_SPC_U19
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:54:37.793361+00:00
-- url     : https://prove2.me/theorems/133fca39-0116-44f4-98fa-f924d99c5348
-- title:
--   Schedule-and-packing word program, support unit 19
-- statement:
--   Support unit 19 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `SPB1`, `SPB2`, `SPB3`, `SPB4`, `SPB5`, `SPB6` and others.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 (the schedule: scales, probes, conditioning tests, batches) and Section 4.1 (packing joint oracle calls); verified word-program implementation.

import Definitions.hex_48.hex_cc.Def_CCT_SPB_U0
import Definitions.hex_4c.hex_e2.Def_CCT_XT_U2

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPB

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP ChenCapacityTerminals.Exact.XV

def ac (e : IntegerArc) : Arc := ⟨e.tail, e.head, e.capacity⟩

def toN (nd : INode) : XV.Node := ⟨nd.k, nd.rt, nd.arcs.map ac, nd.J, nd.phi⟩

theorem spb_net_eq (nd : INode) : nd.net.network = (toN nd).net := rfl

theorem spb_ph_eq (nd : INode) (x : ℕ) : nd.ph x = (toN nd).ph x := rfl

theorem spb_rankI (S : Finset ℕ) (x : ℕ) : rankI S x = rank S x := rfl

theorem spb_child_eq (nd : INode) (H : List ℕ) (S : Finset ℕ) :
    toN (nd.child H S) = (toN nd).child H S := by
  simp only [toN, INode.child, XV.Node.child, List.filter_map, List.map_map]
  rfl

structure NB (Gp : IntegerInput) (r : ℕ) (nd : INode) : Prop where
  rtk : nd.rt < nd.k
  arcs : ∀ e ∈ nd.arcs, e.tail < nd.k ∧ e.head < nd.k ∧ e.head ≠ nd.rt ∧ e.capacity ≤ tcap Gp
  plen : nd.phi.length = nd.k
  inj : ∀ x y, x < nd.k → y < nd.k → nd.ph x = nd.ph y → x = y
  root : nd.ph nd.rt = r
  phn : ∀ x < nd.k, nd.ph x < Gp.n
  cutEq : ∀ X ⊆ Finset.range nd.k \ {nd.rt}, cut nd.net.network X = cut Gp.network (X.image nd.ph)
  indeg : ∀ x < nd.k, x ≠ nd.rt → indegree nd.net.network x ≤ indegree Gp.network (nd.ph x)

structure NI (Gp : IntegerInput) (r : ℕ) (R : Finset ℕ) (nd : INode) : Prop where
  base : NB Gp r nd
  reg : ∀ x < nd.k, x ≠ nd.rt → nd.ph x ∈ R
  jnd : nd.J.Nodup
  jk : ∀ t ∈ nd.J, t < nd.k ∧ t ≠ nd.rt
  jne : nd.J ≠ []
  transfer : ∀ t ∈ nd.J, ∀ Y ⊆ R, nd.ph t ∈ Y →
    ∃ X, PairSide nd.net.network nd.rt t X ∧ cut nd.net.network X ≤ cut Gp.network Y

section child
variable (nd : INode) (H : List ℕ) (S : Finset ℕ)

theorem spb_child_k : (nd.child H S).k = (xm_keptL nd.k S).length + 1 := rfl
theorem spb_child_rt : (nd.child H S).rt = (xm_keptL nd.k S).length := rfl
theorem spb_child_J : (nd.child H S).J = (H.filter (fun t => t ∈ S ∧ t < nd.k)).map (rank S) := rfl

theorem spb_child_ph_lt {i : ℕ} (hi : i < (xm_keptL nd.k S).length) :
    (nd.child H S).ph i = nd.ph ((xm_keptL nd.k S).getD i 0) := by
  rw [spb_ph_eq, spb_child_eq]; exact xm_child_ph_lt (toN nd) H S hi

theorem spb_child_ph_rt : (nd.child H S).ph (xm_keptL nd.k S).length = nd.ph nd.rt := by
  rw [spb_ph_eq, spb_child_eq]; exact xm_child_ph_rt (toN nd) H S

theorem spb_child_ph_rank {x : ℕ} (hx : x < nd.k) (hS : x ∈ S) :
    (nd.child H S).ph (rank S x) = nd.ph x := by
  rw [spb_ph_eq, spb_child_eq]; exact xm_child_ph_rank (toN nd) H S hx hS

theorem spb_child_ph_sig {i : ℕ} (hi : i < (xm_keptL nd.k S).length + 1) :
    (nd.child H S).ph i = nd.ph (XV.Node.xmSig (toN nd) S i) := by
  rw [spb_ph_eq, spb_child_eq]; exact xm_child_ph_sig (toN nd) H S hi

theorem spb_child_cut (htail : ∀ e ∈ nd.arcs, e.tail < nd.k)
    (X : Finset ℕ) (hX : ∀ x ∈ X, x < nd.k ∧ x ∈ S) :
    cut (nd.child H S).net.network (X.image (rank S)) = cut nd.net.network X := by
  rw [spb_net_eq, spb_child_eq, spb_net_eq]
  exact xm_child_cut (toN nd) H S (fun e he => by
    simp only [toN, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact htail e' he') X hX

theorem spb_child_indeg {v : ℕ} (hv : v < nd.k) (hvS : v ∈ S) :
    indegree (nd.child H S).net.network (rank S v) = indegree nd.net.network v := by
  rw [spb_net_eq, spb_child_eq, spb_net_eq]; exact xm_child_indeg (toN nd) H S hv hvS

end child

theorem spb_sig_lt (nd : INode) (S : Finset ℕ) {i : ℕ} (hi : i < (xm_keptL nd.k S).length) :
    XV.Node.xmSig (toN nd) S i = (xm_keptL nd.k S).getD i 0 := by
  show (if i < (xm_keptL nd.k S).length then (xm_keptL nd.k S).getD i 0 else nd.rt) = _
  rw [if_pos hi]

theorem spb_sig_ge (nd : INode) (S : Finset ℕ) {i : ℕ} (hi : ¬ i < (xm_keptL nd.k S).length) :
    XV.Node.xmSig (toN nd) S i = nd.rt := by
  show (if i < (xm_keptL nd.k S).length then (xm_keptL nd.k S).getD i 0 else nd.rt) = _
  rw [if_neg hi]

theorem spb_keptL_length_lt {nd : INode} {S : Finset ℕ} (hrk : nd.rt < nd.k) (hrt : nd.rt ∉ S) :
    (xm_keptL nd.k S).length + 1 ≤ nd.k := xm_keptL_length_lt (nd := toN nd) hrk hrt

theorem spb_child_nb {Gp : IntegerInput} {r : ℕ} {nd : INode} (h : NB Gp r nd) (H : List ℕ)
    {S : Finset ℕ} (hrt : nd.rt ∉ S) : NB Gp r (nd.child H S) := by
  set L := (xm_keptL nd.k S).length with hL
  have hsig : ∀ i < L, XV.Node.xmSig (toN nd) S i = (xm_keptL nd.k S).getD i 0 :=
    fun i hi => spb_sig_lt nd S hi
  have hsigk : ∀ i < L + 1, XV.Node.xmSig (toN nd) S i < nd.k := fun i hi => by
    by_cases h' : i < L
    · rw [hsig i h']; exact (xm_keptL_getD h').1
    · rw [spb_sig_ge nd S h']; exact h.rtk
  have hlen := spb_keptL_length_lt (S := S) h.rtk hrt
  refine ⟨by rw [spb_child_rt, spb_child_k]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e' he'
    simp only [INode.child, List.mem_map, List.mem_filter, decide_eq_true_eq] at he'
    obtain ⟨e, ⟨he, hS, hk⟩, rfl⟩ := he'
    obtain ⟨-, -, -, hc⟩ := h.arcs e he
    have hB : (List.filter (fun x => decide (x ∈ S)) (List.range nd.k)).length =
      (xm_keptL nd.k S).length := rfl
    have hR : (nd.child H S).rt = (xm_keptL nd.k S).length := rfl
    refine ⟨?_, ?_, ?_, hc⟩
    · show (if e.tail ∈ S ∧ e.tail < nd.k then rankI S e.tail else _) < _ + 1
      split_ifs with hq
      · have := xm_rank_lt_of_mem hq.2 hq.1; rw [spb_rankI]; omega
      · omega
    · show rankI S e.head < _ + 1
      have := xm_rank_lt_of_mem hk hS; rw [spb_rankI]; omega
    · show rankI S e.head ≠ _
      have := xm_rank_lt_of_mem hk hS; rw [spb_rankI]; omega
  · simp [INode.child]
  · intro x y hx hy hxy
    rw [spb_child_k] at hx hy
    rw [spb_child_ph_sig nd H S hx, spb_child_ph_sig nd H S hy] at hxy
    have he := h.inj _ _ (hsigk x hx) (hsigk y hy) hxy
    by_cases hxL : x < L <;> by_cases hyL : y < L
    · rw [hsig x hxL, hsig y hyL] at he
      rw [← (xm_keptL_getD hxL).2.2, ← (xm_keptL_getD hyL).2.2, he]
    · exfalso
      have : XV.Node.xmSig (toN nd) S y = nd.rt := by exact spb_sig_ge nd S hyL
      rw [this, hsig x hxL] at he
      exact hrt (he ▸ (xm_keptL_getD hxL).2.1)
    · exfalso
      have : XV.Node.xmSig (toN nd) S x = nd.rt := by exact spb_sig_ge nd S hxL
      rw [this, hsig y hyL] at he
      exact hrt (he.symm ▸ (xm_keptL_getD hyL).2.1)
    · omega
  · rw [spb_child_rt, spb_child_ph_rt]; exact h.root
  · intro x hx
    rw [spb_child_k] at hx
    rw [spb_child_ph_sig nd H S hx]; exact h.phn _ (hsigk x hx)
  · intro X' hX'
    rw [spb_child_k, spb_child_rt] at hX'
    have hX'L : ∀ i ∈ X', i < L := fun i hi => by
      have := hX' hi
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at this
      omega
    set X := X'.image (XV.Node.xmSig (toN nd) S) with hXdef
    have hXS : ∀ x ∈ X, x < nd.k ∧ x ∈ S := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      rw [hsig i (hX'L i hi)]
      exact ⟨(xm_keptL_getD (hX'L i hi)).1, (xm_keptL_getD (hX'L i hi)).2.1⟩
    have hXX : X.image (rank S) = X' := by
      rw [hXdef, Finset.image_image]
      rw [Finset.image_congr (g := id) (fun i hi => by
        simp only [Function.comp, id]
        rw [hsig i (hX'L i hi)]; exact (xm_keptL_getD (hX'L i hi)).2.2)]
      exact Finset.image_id
    have hXsub : X ⊆ Finset.range nd.k \ {nd.rt} := by
      intro x hx
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]
      exact ⟨(hXS x hx).1, fun he => hrt (he ▸ (hXS x hx).2)⟩
    have hph : X.image nd.ph = X'.image (nd.child H S).ph := by
      rw [hXdef, Finset.image_image]
      exact Finset.image_congr (fun i hi => (spb_child_ph_sig nd H S
        (show i < L + 1 from (hX'L i hi).trans (Nat.lt_succ_self _))).symm)
    rw [← hXX, spb_child_cut nd H S (fun e he => (h.arcs e he).1) X hXS, h.cutEq X hXsub, hph, hXX]
  · intro v' hv' hv'r
    rw [spb_child_k] at hv'
    rw [spb_child_rt] at hv'r
    have hvL : v' < L := by omega
    obtain ⟨hvk, hvS, hrank⟩ := xm_keptL_getD hvL
    rw [← hrank, spb_child_indeg nd H S hvk hvS, hrank, spb_child_ph_lt nd H S hvL]
    exact h.indeg _ hvk (fun he => hrt (he ▸ hvS))

theorem spb_child_ni {Gp : IntegerInput} {r : ℕ} {R : Finset ℕ} {nd : INode} (h : NB Gp r nd)
    {H : List ℕ} (hH : H.Nodup)
    {S : Finset ℕ} (hrt : nd.rt ∉ S) (hreg : ∀ x < nd.k, x ∈ S → nd.ph x ∈ R)
    (htr : ∀ t ∈ H, t ∈ S → ∀ Y ⊆ R, nd.ph t ∈ Y →
      ∃ X, PairSide nd.net.network nd.rt t X ∧ X ⊆ S ∧ cut nd.net.network X ≤ cut Gp.network Y)
    (hne : (nd.child H S).J ≠ []) :
    NI Gp r R (nd.child H S) := by
  set L := (xm_keptL nd.k S).length with hL
  have hJ' : ∀ t' ∈ (nd.child H S).J, ∃ t ∈ H, t ∈ S ∧ t < nd.k ∧ rank S t = t' := by
    intro t' ht'
    rw [spb_child_J, List.mem_map] at ht'
    obtain ⟨t, ht, rfl⟩ := ht'
    rw [List.mem_filter] at ht
    simp only [decide_eq_true_eq] at ht
    exact ⟨t, ht.1, ht.2.1, ht.2.2, rfl⟩
  refine ⟨spb_child_nb h H hrt, ?_, ?_, ?_, hne, ?_⟩
  · intro x hx hxr
    rw [spb_child_k] at hx
    rw [spb_child_rt] at hxr
    have hxL : x < L := by omega
    rw [spb_child_ph_lt nd H S hxL]
    exact hreg _ (xm_keptL_getD hxL).1 (xm_keptL_getD hxL).2.1
  · rw [spb_child_J]
    refine List.Nodup.map_on ?_ (hH.filter _)
    intro x hx y hy hxy
    rw [List.mem_filter] at hx hy
    simp only [decide_eq_true_eq] at hx hy
    exact xm_rank_inj hx.2.2 hx.2.1 hy.2.2 hy.2.1 hxy
  · intro t' ht'
    obtain ⟨t, -, htS, htk, rfl⟩ := hJ' t' ht'
    have := xm_rank_lt_of_mem htk htS
    rw [spb_child_k, spb_child_rt]; omega
  · intro t' ht' Y hYR hY
    obtain ⟨t, ht, htS, htk, rfl⟩ := hJ' t' ht'
    rw [spb_child_ph_rank nd H S htk htS] at hY
    obtain ⟨X₀, hX₀, hX₀S, hX₀Y⟩ := htr t ht htS Y hYR hY
    have hX₀k : ∀ x ∈ X₀, x < nd.k ∧ x ∈ S := fun x hx =>
      ⟨Finset.mem_range.1 (hX₀.1.1 hx), hX₀S hx⟩
    refine ⟨X₀.image (rank S), ⟨⟨?_, hX₀.1.2.1.image _, ?_⟩, Finset.mem_image_of_mem _ hX₀.2⟩, ?_⟩
    · intro i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
      have := xm_rank_lt_of_mem (hX₀k x hx).1 (hX₀k x hx).2
      show rank S x ∈ Finset.range (nd.child H S).k
      rw [spb_child_k, Finset.mem_range]; omega
    · intro hi
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hi
      have := xm_rank_lt_of_mem (hX₀k x hx).1 (hX₀k x hx).2
      rw [spb_child_rt] at hxe; omega
    · rw [spb_child_cut nd H S (fun e he => (h.arcs e he).1) X₀ hX₀k]
      exact hX₀Y

end ChenCapacityTerminals.Exact.SP.SPB


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPB

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP ChenCapacityTerminals.Exact.XV

theorem spb_icut_cast (k : ℕ) (arcs : List IntegerArc) (htail : ∀ e ∈ arcs, e.tail < k)
    (X : Finset ℕ) : ((icut arcs X : ℕ) : ℝ) = cut (⟨k, arcs⟩ : IntegerInput).network X := by
  unfold icut cut weight IntegerInput.network
  simp only [List.map_map, Nat.cast_list_sum]
  congr 1
  apply List.map_congr_left
  intro e he
  have := htail e he
  simp only [Function.comp, Finset.mem_sdiff, Finset.mem_range]
  by_cases h1 : e.head ∈ X <;> by_cases h2 : e.tail ∈ X <;> simp [h1, h2, this]

theorem spb_leafVal_cast {Gp : IntegerInput} {r : ℕ} {nd : INode} (h : NB Gp r nd) (S : Finset ℕ) :
    ((leafVal nd S : ℕ) : ℝ) = cut nd.net.network S :=
  spb_icut_cast nd.k nd.arcs (fun e he => (h.arcs e he).1) S

theorem spb_exists_opt (G : Network) (s t : ℕ) (hst : s ≠ t) (ht : t ∈ G.vertices) :
    ∃ X, OptimalPair G s t X := by
  classical
  set F := G.vertices.powerset.filter (fun X => X.Nonempty ∧ s ∉ X ∧ t ∈ X)
  have hF : F.Nonempty := ⟨{t}, by
    simp only [F, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
    exact ⟨ht, Finset.singleton_nonempty t, by simpa using hst, Finset.mem_singleton_self t⟩⟩
  obtain ⟨X, hX, hmin⟩ := Finset.exists_min_image F (cut G) hF
  simp only [F, Finset.mem_filter, Finset.mem_powerset] at hX
  refine ⟨X, ⟨⟨hX.1, hX.2.1, hX.2.2.1⟩, hX.2.2.2⟩, fun Y hY => hmin Y ?_⟩
  simp only [F, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hY.1.1, hY.1.2.1, hY.1.2.2, hY.2⟩

theorem spb_gNode_ph {Gp : IntegerInput} {r x : ℕ} (hx : x < Gp.n) : (gNode Gp r).ph x = x := by
  show (List.range Gp.n).getD x 0 = x
  rw [List.getD_eq_getElem _ _ (by simpa using hx), List.getElem_range]

theorem spb_tcap_le (Gp : IntegerInput) (e : IntegerArc) (he : e ∈ Gp.arcs) : e.capacity ≤ tcap Gp :=
  List.le_sum_of_mem (List.mem_map_of_mem he)

theorem spb_gNode_nb {Gp : IntegerInput} {r : ℕ} (hG : GpOK Gp r) : NB Gp r (gNode Gp r) := by
  obtain ⟨hP, hr⟩ := hG
  obtain ⟨hV, -, -, hpos, -, -⟩ := hP
  have hnet : (gNode Gp r).net.network = Gp.network := rfl
  have harc : ∀ e ∈ Gp.arcs, e.tail < Gp.n ∧ e.head < Gp.n ∧ e.head ≠ r := by
    intro e he
    have hm : (⟨e.tail, e.head, e.capacity⟩ : Arc) ∈ Gp.network.arcs :=
      List.mem_map_of_mem (f := fun e : IntegerArc => (⟨e.tail, e.head, e.capacity⟩ : Arc)) he
    obtain ⟨h1, h2, -⟩ := hV _ hm
    obtain ⟨-, h4, -⟩ := hpos _ hm
    exact ⟨Finset.mem_range.1 h1, Finset.mem_range.1 h2, h4⟩
  refine ⟨hr, fun e he => ⟨(harc e he).1, (harc e he).2.1, (harc e he).2.2, spb_tcap_le Gp e he⟩,
    by simp [gNode], fun x y hx hy hxy => ?_, spb_gNode_ph hr, fun x hx => ?_, fun X hX => ?_,
    fun x hx _ => ?_⟩
  · rw [spb_gNode_ph hx, spb_gNode_ph hy] at hxy; exact hxy
  · rw [spb_gNode_ph hx]; exact hx
  · rw [hnet]
    congr 1
    ext y
    simp only [Finset.mem_image]
    constructor
    · intro hy
      refine ⟨y, hy, spb_gNode_ph ?_⟩
      exact Finset.mem_range.1 (Finset.mem_sdiff.1 (hX hy)).1
    · rintro ⟨x, hx, rfl⟩
      rw [spb_gNode_ph (Finset.mem_range.1 (Finset.mem_sdiff.1 (hX hx)).1)]; exact hx
  · rw [hnet, spb_gNode_ph hx]

theorem spb_regionS_sub (n r : ℕ) (A : Finset ℕ) : regionS n r A ⊆ Finset.range n :=
  Finset.filter_subset _ _

theorem spb_mem_regionS {n r : ℕ} {A : Finset ℕ} {v : ℕ} :
    v ∈ regionS n r A ↔ v < n ∧ v ≠ r ∧ v ∉ A := by
  simp [regionS]

theorem spb_listOf_mem {n : ℕ} {S : Finset ℕ} {v : ℕ} : v ∈ listOf n S ↔ v < n ∧ v ∈ S := by
  simp [listOf]

theorem spb_listOf_nodup (n : ℕ) (S : Finset ℕ) : (listOf n S).Nodup := List.nodup_range.filter _

theorem spb_root_ni {Gp : IntegerInput} {r : ℕ} (hG : GpOK Gp r) {A : Finset ℕ} {J : Finset ℕ}
    (hJ : J.Nonempty) (hJR : J ⊆ regionS Gp.n r A) :
    NI Gp r (regionS Gp.n r A) (bRoot Gp r A (listOf Gp.n J)) := by
  have hnb := spb_gNode_nb hG
  have hnet : (gNode Gp r).net.network = Gp.network := rfl
  refine spb_child_ni hnb (spb_listOf_nodup _ _) ?_ (fun x hx hxS => ?_) ?_ ?_
  · intro h; exact (spb_mem_regionS.1 h).2.1 rfl
  · rw [spb_gNode_ph hx]; exact hxS
  · intro t _ htS Y hYR hY
    have htn : t < Gp.n := (spb_mem_regionS.1 htS).1
    rw [spb_gNode_ph htn] at hY
    refine ⟨Y, ⟨⟨hYR.trans (spb_regionS_sub _ _ _), ⟨t, hY⟩, fun hr => ?_⟩, hY⟩, hYR, ?_⟩
    · exact (spb_mem_regionS.1 (hYR hr)).2.1 rfl
    · rw [hnet]
  · obtain ⟨t, ht⟩ := hJ
    have htR := hJR ht
    have htn : t < Gp.n := (spb_mem_regionS.1 htR).1
    intro hnil
    have hmem : rank (regionS Gp.n r A) t ∈ ((gNode Gp r).child (listOf Gp.n J) (regionS Gp.n r A)).J := by
      rw [spb_child_J, List.mem_map]
      refine ⟨t, ?_, rfl⟩
      rw [List.mem_filter]
      exact ⟨spb_listOf_mem.2 ⟨htn, ht⟩, by simp [htR, gNode, htn]⟩
    rw [hnil] at hmem; simp at hmem

theorem spb_nb_valid {Gp : IntegerInput} {r : ℕ} {nd : INode} (h : NB Gp r nd) :
    nd.net.network.Valid := by
  intro e he
  simp only [INode.net, IntegerInput.network, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  obtain ⟨h1, h2, -, -⟩ := h.arcs e' he'
  exact ⟨Finset.mem_range.2 h1, Finset.mem_range.2 h2, Nat.cast_nonneg _⟩

theorem spb_nb_k_le {Gp : IntegerInput} {r : ℕ} {nd : INode} (h : NB Gp r nd) : nd.k ≤ Gp.n := by
  have := Finset.card_le_card_of_injOn nd.ph (s := Finset.range nd.k) (t := Finset.range Gp.n)
    (fun x hx => by simpa using h.phn x (by simpa using hx))
    (fun x hx y hy hxy => h.inj x y (by simpa using hx) (by simpa using hy) hxy)
  simpa using this

theorem spb_nb_arcs_eq {Gp : IntegerInput} {r : ℕ} {nd : INode} (h : NB Gp r nd) :
    nd.arcs.length = ∑ x ∈ Finset.range nd.k \ {nd.rt}, indegree nd.net.network x := by
  have := xm_length_filter_head_mem nd.net.network.arcs (Finset.range nd.k \ {nd.rt})
  unfold indegree
  rw [← this]
  simp only [INode.net, IntegerInput.network, List.filter_map, List.length_map]
  congr 1
  symm
  rw [List.filter_eq_self]
  intro e he
  obtain ⟨-, h2, h3, -⟩ := h.arcs e he
  simp [h2, h3]

theorem spb_nb_image_sub {Gp : IntegerInput} {r : ℕ} {nd : INode} (h : NB Gp r nd) :
    (Finset.range nd.k \ {nd.rt}).image nd.ph ⊆ Finset.range Gp.n \ {r} := by
  intro v hv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hx
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]
  exact ⟨h.phn x hx.1, fun he => hx.2 (h.inj x nd.rt hx.1 h.rtk (he.trans h.root.symm))⟩

theorem spb_nb_injOn {Gp : IntegerInput} {r : ℕ} {nd : INode} (h : NB Gp r nd) :
    Set.InjOn nd.ph (↑(Finset.range nd.k \ {nd.rt}) : Set ℕ) := by
  intro x hx y hy hxy
  simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, Finset.mem_range] at hx hy
  exact h.inj x y hx.1 hy.1 hxy

theorem spb_sum_indeg_le (Gp : IntegerInput) (T : Finset ℕ) :
    ∑ v ∈ T, indegree Gp.network v ≤ Gp.arcs.length := by
  have := xm_length_filter_head_mem Gp.network.arcs T
  unfold indegree; rw [← this]
  simp only [IntegerInput.network]
  exact (List.length_filter_le _ _).trans (by simp)

theorem spb_nb_arcs_le {Gp : IntegerInput} {r : ℕ} {nd : INode} (h : NB Gp r nd) :
    nd.arcs.length ≤ Gp.arcs.length := by
  rw [spb_nb_arcs_eq h]
  calc ∑ x ∈ Finset.range nd.k \ {nd.rt}, indegree nd.net.network x
      ≤ ∑ x ∈ Finset.range nd.k \ {nd.rt}, indegree Gp.network (nd.ph x) := by
        apply Finset.sum_le_sum; intro x hx
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hx
        exact h.indeg x hx.1 hx.2
    _ = ∑ v ∈ (Finset.range nd.k \ {nd.rt}).image nd.ph, indegree Gp.network v :=
        (Finset.sum_image (fun x hx y hy hxy => spb_nb_injOn h hx hy hxy)).symm
    _ ≤ Gp.arcs.length := spb_sum_indeg_le Gp _

theorem spb_amass_ge (Gp : IntegerInput) (r v : ℕ) (hv : v ≠ r) :
    (1 : ℝ) + (Gp.n : ℝ) * indegree Gp.network v / (msz Gp : ℝ) ≤ (amass Gp r v : ℝ) := by
  unfold amass normalizedMass
  rw [if_neg hv]
  have hsz : Gp.network.size = msz Gp := by
    simp [Network.size, IntegerInput.network, msz]
  have hcard : Gp.network.vertices.card = Gp.n := by simp [IntegerInput.network]
  rw [hsz, hcard]
  push_cast
  by_cases hM : msz Gp = 0
  · rw [hM]; simp
  have hMpos : (0 : ℝ) < msz Gp := by exact_mod_cast Nat.pos_of_ne_zero hM
  have key : (Gp.n * indegree Gp.network v : ℝ) ≤ msz Gp * ((Gp.n * indegree Gp.network v + msz Gp - 1) / msz Gp : ℕ) := by
    have h2 : Gp.n * indegree Gp.network v ≤ (Gp.n * indegree Gp.network v + msz Gp - 1) / msz Gp * msz Gp := by
      have h0 := Nat.lt_div_mul_add (a := Gp.n * indegree Gp.network v + msz Gp - 1) (Nat.pos_of_ne_zero hM)
      generalize (Gp.n * indegree Gp.network v + msz Gp - 1) / msz Gp * msz Gp = Q at h0 ⊢
      generalize Gp.n * indegree Gp.network v = a at h0 ⊢
      omega
    have h3 : ((Gp.n * indegree Gp.network v : ℕ) : ℝ) ≤
        (((Gp.n * indegree Gp.network v + msz Gp - 1) / msz Gp * msz Gp : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h3
    linarith
  have : (Gp.n : ℝ) * indegree Gp.network v / msz Gp ≤
      ((Gp.n * indegree Gp.network v + msz Gp - 1) / msz Gp : ℕ) := by
    rw [div_le_iff₀ hMpos]; linarith
  linarith

theorem spb_nb_nsize {Gp : IntegerInput} {r : ℕ} {nd : INode} (h : NB Gp r nd) :
    ((nd.k : ℝ) - 1) + (Gp.n : ℝ) / msz Gp * nd.arcs.length ≤
      (mass (amass Gp r) ((Finset.range nd.k \ {nd.rt}).image nd.ph) : ℝ) := by
  have hT : (Finset.range nd.k \ {nd.rt}).card = nd.k - 1 := by
    rw [Finset.card_sdiff_of_subset (by simpa using h.rtk), Finset.card_range, Finset.card_singleton]
  have hk1 : (1 : ℝ) ≤ nd.k := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (by have := h.rtk; omega))
  have hkc : ((nd.k - 1 : ℕ) : ℝ) = (nd.k : ℝ) - 1 := by
    rw [Nat.cast_sub (by have := h.rtk; omega)]; simp
  unfold mass
  rw [Nat.cast_sum, Finset.sum_image (fun x hx y hy hxy => spb_nb_injOn h hx hy hxy)]
  rw [spb_nb_arcs_eq h, Nat.cast_sum, Finset.mul_sum]
  have hsum : ((nd.k : ℝ) - 1) = ∑ x ∈ Finset.range nd.k \ {nd.rt}, (1 : ℝ) := by
    rw [Finset.sum_const, hT, nsmul_eq_mul, mul_one, hkc]
  rw [hsum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  have hx' := hx
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hx'
  have hne : nd.ph x ≠ r := fun he => hx'.2 (h.inj x nd.rt hx'.1 h.rtk (he.trans h.root.symm))
  have h1 := spb_amass_ge Gp r (nd.ph x) hne
  have h2 : (indegree nd.net.network x : ℝ) ≤ indegree Gp.network (nd.ph x) := by
    exact_mod_cast h.indeg x hx'.1 hx'.2
  have hn0 : (0 : ℝ) ≤ Gp.n / msz Gp := by positivity
  calc (1 : ℝ) + Gp.n / msz Gp * indegree nd.net.network x
      ≤ 1 + Gp.n / msz Gp * indegree Gp.network (nd.ph x) := by nlinarith
    _ = 1 + Gp.n * indegree Gp.network (nd.ph x) / msz Gp := by ring
    _ ≤ _ := h1

end ChenCapacityTerminals.Exact.SP.SPB


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPB

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP ChenCapacityTerminals.Exact.XV

def Small (Gp : IntegerInput) (D : ℕ) (nd : INode) : Prop :=
  ((nd.k : ℝ) - 1) + (Gp.n : ℝ) / msz Gp * nd.arcs.length ≤ 2 * (D : ℝ) * nd.J.length

theorem spb_encQI_net (nd : INode) (H : List ℕ) (U : ℕ) :
    (encQI nd H U).graph.network = (encQ (toN nd) H (U : ℝ)).graph := by
  simp only [encQI, encQ, IntegerInput.network, toN, List.map_append, List.map_map]
  rfl

theorem spb_ni_J_le {Gp : IntegerInput} {r : ℕ} {R : Finset ℕ} {nd : INode} (h : NI Gp r R nd) :
    nd.J.length ≤ nd.k := by
  have h1 : nd.J.toFinset ⊆ Finset.range nd.k := fun t ht =>
    Finset.mem_range.2 (h.jk t (List.mem_toFinset.1 ht)).1
  have := Finset.card_le_card h1
  rw [List.toFinset_card_of_nodup h.jnd, Finset.card_range] at this
  exact this

theorem spb_half_sub (J H : List ℕ) (hH : H = halfL J ∨ H = halfR J) : H.Sublist J := by
  rcases hH with rfl | rfl
  · exact List.take_sublist _ _
  · exact List.drop_sublist _ _

theorem spb_mem_nodeComps {nd : INode} {c : Comp} (hc : c ∈ nodeComps nd) :
    (nd.J.length ≤ 1 ∧ c = .leaf nd (nd.J.headD 0)) ∨
    (2 ≤ nd.J.length ∧ ∃ H, (H = halfL nd.J ∨ H = halfR nd.J) ∧ c = .enc nd H) := by
  unfold nodeComps at hc
  split_ifs at hc with h1
  · left; exact ⟨h1, List.mem_singleton.1 hc⟩
  · right
    refine ⟨by omega, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, rfl⟩

theorem spb_headD_mem {J : List ℕ} (h : J ≠ []) : J.headD 0 ∈ J := by
  cases J with
  | nil => exact absurd rfl h
  | cons a l => simp

theorem spb_comp_query {Gp : IntegerInput} {r : ℕ} {R : Finset ℕ} {nd : INode} (h : NI Gp r R nd)
    (U : ℕ) {c : Comp} (hc : c ∈ nodeComps nd) :
    (c.query U).Valid ∧ (c.query U).graph.n ≤ Gp.n + 1 ∧
    (c.query U).graph.arcs.length ≤ msz Gp ∧
    ∀ e ∈ (c.query U).graph.arcs, e.capacity ≤ U + tcap Gp := by
  have hb := h.base
  have hk := spb_nb_k_le hb
  have har := spb_nb_arcs_le hb
  have hJ := spb_ni_J_le h
  rcases spb_mem_nodeComps hc with ⟨-, rfl⟩ | ⟨-, H, hH, rfl⟩
  · have ht := h.jk _ (spb_headD_mem h.jne)
    refine ⟨⟨⟨by show 2 ≤ nd.k; have := hb.rtk; have := ht.1; have := ht.2; omega, fun e he => ⟨(hb.arcs e he).1, (hb.arcs e he).2.1⟩⟩,
      hb.rtk, ht.1, fun he => ht.2 he.symm⟩, hk.trans (Nat.le_succ _), ?_, ?_⟩
    · show nd.arcs.length ≤ msz Gp
      unfold msz; omega
    · intro e he
      exact (hb.arcs e he).2.2.2.trans (Nat.le_add_left _ _)
  · have hsub := spb_half_sub nd.J H hH
    have hHk : ∀ t ∈ H, t < nd.k := fun t ht => (h.jk t (hsub.subset ht)).1
    have hHl := hsub.length_le
    refine ⟨⟨⟨by show 2 ≤ nd.k + 1; have := hb.rtk; omega, fun e he => ?_⟩, by show nd.rt < nd.k + 1; have := hb.rtk; omega,
      Nat.lt_succ_self _, fun he => by have := hb.rtk; show False; simp only [Comp.query, encQI] at he; omega⟩,
      by show nd.k + 1 ≤ Gp.n + 1; omega, ?_, fun e he => ?_⟩
    · simp only [Comp.query, encQI, List.mem_append, List.mem_map] at he
      rcases he with he | ⟨t, ht, rfl⟩
      · exact ⟨Nat.lt_succ_of_lt (hb.arcs e he).1, Nat.lt_succ_of_lt (hb.arcs e he).2.1⟩
      · exact ⟨Nat.lt_succ_of_lt (hHk t ht), Nat.lt_succ_self _⟩
    · show (nd.arcs ++ H.map _).length ≤ msz Gp
      rw [List.length_append, List.length_map]; unfold msz; omega
    · simp only [Comp.query, encQI, List.mem_append, List.mem_map] at he
      rcases he with he | ⟨t, -, rfl⟩
      · exact (hb.arcs e he).2.2.2.trans (Nat.le_add_left _ _)
      · exact Nat.le_add_right _ _

theorem spb_node_cond {Gp : IntegerInput} {r : ℕ} {A : Finset ℕ} {nd : INode} {L D : ℕ}
    (h : NI Gp r (regionS Gp.n r A) nd) (hL : 1 ≤ L) (hD : 1 ≤ D) (hC : RegionCond Gp r A L D) :
    Conditioned nd.net.network nd.rt (fun v => amass Gp r (nd.ph v)) ((L : ℝ) / D) := by
  intro X hX
  have hX' : X ⊆ Finset.range nd.k \ {nd.rt} := hX
  have hinj : Set.InjOn nd.ph (↑X : Set ℕ) := fun x hx y hy hxy =>
    spb_nb_injOn h.base (hX' hx) (hX' hy) hxy
  have hm : mass (fun v => amass Gp r (nd.ph v)) X = mass (amass Gp r) (X.image nd.ph) := by
    unfold mass; rw [Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)]
  have hR : X.image nd.ph ⊆ regionS Gp.n r A := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    have := hX' hx
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at this
    exact h.reg x this.1 this.2
  have h1 := hC _ hR
  rw [h.base.cutEq X hX', hm]
  push_cast at h1
  have hDp : (0 : ℝ) < D := by exact_mod_cast hD
  rw [div_mul_eq_mul_div, div_le_iff₀ hDp]
  linarith

theorem spb_enc_facts {Gp : IntegerInput} {r : ℕ} {R : Finset ℕ} {nd : INode} (h : NI Gp r R nd)
    {H : List ℕ} (hHs : H.Sublist nd.J) (U : ℕ) (hU : 1 ≤ U) (S : Finset ℕ)
    (hS : OptimalPair (encQI nd H U).graph.network nd.rt nd.k S) :
    S ⊆ Finset.range (nd.k + 1) ∧ nd.rt ∉ S ∧
    (∀ t ∈ H, t ∉ S → ∀ X, PairSide nd.net.network nd.rt t X → (U : ℝ) ≤ cut nd.net.network X) ∧
    (∀ t ∈ H, t ∈ S → ∃ X, OptimalPair nd.net.network nd.rt t X ∧ X ⊆ S) ∧
    (∀ (b : ℕ → ℕ) (η : ℝ), 0 < η → Conditioned nd.net.network nd.rt b η →
      (mass b (S.erase nd.k) : ℝ) ≤ U / η * (H.toFinset ∩ S.erase nd.k).card) := by
  have hHJ : ∀ t ∈ H, t ∈ nd.J := fun t ht => hHs.subset ht
  have hnd : H.Nodup := hHs.nodup h.jnd
  rw [spb_encQI_net] at hS
  have hopt' := xm_encQ_optimal (toN nd) H U hnd S hS
  rw [← spb_net_eq] at hopt'
  have hv : nd.net.network.Valid := spb_nb_valid h.base
  have hrt : nd.rt ∈ nd.net.network.vertices := Finset.mem_range.2 h.base.rtk
  have hJs : H.toFinset ⊆ nd.net.network.vertices \ {nd.rt} := by
    intro t ht
    obtain ⟨h1, h2⟩ := h.jk t (hHJ t (List.mem_toFinset.1 ht))
    rw [Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨Finset.mem_range.2 h1, h2⟩
  have hk : nd.k ∉ nd.net.network.vertices := by simp [INode.net, IntegerInput.network]
  have henc := optimal_augmented_projection nd.net.network nd.rt H.toFinset U nd.k hv hrt hJs hk S hopt'
  have hUp : (0 : ℝ) < U := by exact_mod_cast hU
  obtain ⟨p1, p2, -, -⟩ := enclosure_properties nd.net.network nd.rt H.toFinset U
    (fun _ => 0) hv hJs hUp _ henc
  have hSsub : S ⊆ Finset.range (nd.k + 1) := by
    have := hS.1.1.1
    simpa [encQ, toN] using this
  refine ⟨hSsub, hS.1.1.2.2, fun t ht htS X hX => ?_, fun t ht htS => ?_, fun b η hη hcond => ?_⟩
  · exact p1 t (Finset.mem_sdiff.2 ⟨List.mem_toFinset.2 ht,
      fun h' => htS (Finset.mem_of_mem_erase h')⟩) X hX
  · have htk : t ≠ nd.k := Nat.ne_of_lt (h.jk t (hHJ t ht)).1
    obtain ⟨X, hX, hXB⟩ := p2 t (Finset.mem_inter.2 ⟨List.mem_toFinset.2 ht,
      Finset.mem_erase.2 ⟨htk, htS⟩⟩)
    exact ⟨X, hX, hXB.trans (Finset.erase_subset _ _)⟩
  · obtain ⟨-, -, -, p4⟩ := enclosure_properties nd.net.network nd.rt H.toFinset U
      b hv hJs hUp _ henc
    exact p4 η hη hcond

theorem spb_enc_child {Gp : IntegerInput} {r : ℕ} {A : Finset ℕ} {nd : INode} {L D : ℕ}
    (h : NI Gp r (regionS Gp.n r A) nd) (hL : 1 ≤ L) (hD : 1 ≤ D) (hC : RegionCond Gp r A L D)
    {H : List ℕ} (hHs : H.Sublist nd.J) (S : Finset ℕ)
    (hS : OptimalPair (encQI nd H (2 * L)).graph.network nd.rt nd.k S)
    (hne : (nd.child H S).J ≠ []) :
    NI Gp r (regionS Gp.n r A) (nd.child H S) ∧ Small Gp D (nd.child H S) := by
  obtain ⟨hSk, hrt, -, h4, h5⟩ := spb_enc_facts h hHs (2 * L) (by omega) S hS
  have hb := h.base
  have hHJ : ∀ t ∈ H, t ∈ nd.J := fun t ht => hHs.subset ht
  have hnd : H.Nodup := hHs.nodup h.jnd
  have hni : NI Gp r (regionS Gp.n r A) (nd.child H S) := by
    refine spb_child_ni hb hnd hrt (fun x hx _ => h.reg x hx (fun he => hrt (he ▸ ‹x ∈ S›))) ?_ hne
    intro t ht htS Y hYR hY
    obtain ⟨X, hXo, hXS⟩ := h4 t ht htS
    obtain ⟨X0, hX0, hX0c⟩ := h.transfer t (hHJ t ht) Y hYR hY
    exact ⟨X, hXo.1, hXS, (hXo.2 X0 hX0).trans hX0c⟩
  refine ⟨hni, ?_⟩
  have hcb := spb_nb_nsize hni.base

  set T := S.erase nd.k with hT
  have hTk : T ⊆ Finset.range nd.k \ {nd.rt} := by
    intro x hx
    rw [hT, Finset.mem_erase] at hx
    have := Finset.mem_range.1 (hSk hx.2)
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]
    exact ⟨by omega, fun he => hrt (he ▸ hx.2)⟩
  have himg : ((Finset.range (nd.child H S).k \ {(nd.child H S).rt}).image (nd.child H S).ph) ⊆
      T.image nd.ph := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton, spb_child_k, spb_child_rt] at hi
    have hi' : i < (xm_keptL nd.k S).length := by omega
    obtain ⟨g1, g2, -⟩ := xm_keptL_getD hi'
    rw [spb_child_ph_lt nd H S hi']
    exact Finset.mem_image_of_mem _ (by rw [hT, Finset.mem_erase]; exact ⟨Nat.ne_of_lt g1, g2⟩)
  have hmono : (mass (amass Gp r) ((Finset.range (nd.child H S).k \ {(nd.child H S).rt}).image
      (nd.child H S).ph) : ℝ) ≤ mass (amass Gp r) (T.image nd.ph) := by
    exact_mod_cast Finset.sum_le_sum_of_subset himg
  have hinj : Set.InjOn nd.ph (↑T : Set ℕ) := fun x hx y hy hxy =>
    spb_nb_injOn hb (hTk hx) (hTk hy) hxy
  have hm : mass (amass Gp r) (T.image nd.ph) = mass (fun v => amass Gp r (nd.ph v)) T := by
    unfold mass; rw [Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)]
  have hη : (0 : ℝ) < (L : ℝ) / D := by
    have : (0 : ℝ) < L := by exact_mod_cast hL
    have : (0 : ℝ) < D := by exact_mod_cast hD
    positivity
  have hmass := h5 (fun v => amass Gp r (nd.ph v)) _ hη (spb_node_cond h hL hD hC)
  have hcard : (H.toFinset ∩ T).card = (nd.child H S).J.length := by
    rw [spb_child_J, List.length_map, ← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1
    ext t
    simp only [Finset.mem_inter, List.mem_toFinset, List.mem_filter, hT, Finset.mem_erase,
      decide_eq_true_eq]
    constructor
    · rintro ⟨ht, -, htS⟩; exact ⟨ht, htS, (h.jk t (hHJ t ht)).1⟩
    · rintro ⟨ht, htS, htk⟩; exact ⟨ht, Nat.ne_of_lt htk, htS⟩
  have hU : (((2 * L : ℕ) : ℝ)) / ((L : ℝ) / D) = 2 * D := by
    have : (0 : ℝ) < L := by exact_mod_cast hL
    have : (0 : ℝ) < D := by exact_mod_cast hD
    push_cast; field_simp
  rw [hU, hcard] at hmass
  unfold Small
  rw [hm] at hmono
  linarith

theorem spb_shoreList_toFinset (nd : INode) (S : Finset ℕ) (hS : S ⊆ Finset.range nd.k) :
    (shoreList nd S).toFinset = S.image nd.ph := by
  ext v
  simp only [shoreList, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq, Finset.mem_image]
  constructor
  · rintro ⟨x, ⟨-, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, ⟨Finset.mem_range.1 (hS hx), hx⟩, rfl⟩

theorem spb_leaf_cand {Gp : IntegerInput} {r : ℕ} {R : Finset ℕ} {nd : INode} (h : NI Gp r R nd)
    (t : ℕ) (S : Finset ℕ) (hS : PairSide nd.net.network nd.rt t S) :
    (shoreList nd S).toFinset ⊆ R ∧ (shoreList nd S).toFinset.Nonempty ∧
    (shoreList nd S).length ≤ Gp.n ∧
    ((leafVal nd S : ℕ) : ℝ) = cut Gp.network (shoreList nd S).toFinset := by
  have hSk : S ⊆ Finset.range nd.k := hS.1.1
  have hSk' : S ⊆ Finset.range nd.k \ {nd.rt} := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨hSk hx, fun he => hS.1.2.2 (he ▸ hx)⟩
  rw [spb_shoreList_toFinset nd S hSk]
  refine ⟨fun v hv => ?_, hS.1.2.1.image _, ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    have := hSk' hx
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at this
    exact h.reg x this.1 this.2
  · unfold shoreList
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simpa using spb_nb_k_le h.base)
  · rw [spb_leafVal_cast h.base, h.base.cutEq S hSk']

end ChenCapacityTerminals.Exact.SP.SPB


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPB

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP ChenCapacityTerminals.Exact.XV

theorem spb_joinOffs_length (qs : List IntegerQuery) (off : ℕ) : (joinOffs qs off).length = qs.length := by
  induction qs generalizing off with
  | nil => rfl
  | cons Q qs ih => simp [joinOffs, ih]

theorem spb_joinArcs_length (qs : List IntegerQuery) (off : ℕ) :
    (joinArcs qs off).length = (qs.map fun Q => Q.graph.arcs.length).sum := by
  induction qs generalizing off with
  | nil => rfl
  | cons Q qs ih => simp [joinArcs, ih]

theorem spb_joinArcs_cap (qs : List IntegerQuery) (off : ℕ) (e : IntegerArc) (he : e ∈ joinArcs qs off) :
    ∃ Q ∈ qs, ∃ e' ∈ Q.graph.arcs, e.capacity = e'.capacity := by
  induction qs generalizing off with
  | nil => simp [joinArcs] at he
  | cons Q qs ih =>
    simp only [joinArcs, List.mem_append, List.mem_map] at he
    rcases he with ⟨e', he', rfl⟩ | he
    · exact ⟨Q, List.mem_cons_self .., e', he', rfl⟩
    · obtain ⟨Q', hQ', e', he', hc⟩ := ih _ he
      exact ⟨Q', List.mem_cons_of_mem _ hQ', e', he', hc⟩

theorem spb_mem_zip_of_mem {α β : Type} (cs : List α) (l : List β) (hl : l.length = cs.length)
    (c : α) (hc : c ∈ cs) : ∃ o, (c, o) ∈ cs.zip l := by
  induction cs generalizing l with
  | nil => simp at hc
  | cons a cs ih =>
    cases l with
    | nil => simp at hl
    | cons b l =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨b, by simp⟩
      · obtain ⟨o, ho⟩ := ih l hl hc
        exact ⟨o, by simp [ho]⟩

theorem spb_join_opt (hP : PackProj) {O : IntegerQuery → IntegerAnswer} (hO : LawfulWordOracle O)
    (qs : List IntegerQuery) (hv : ∀ Q ∈ qs, Q.Valid) :
    (joinQ qs).Valid ∧ ∀ p ∈ qs.zip (joinOffs qs 2),
      OptimalPair p.1.graph.network p.1.source p.1.sink (projShore p.1 p.2 (O (joinQ qs)).shore) := by
  have h1 : (1 : ℕ) ∈ (joinQ qs).graph.network.vertices := by
    simp [joinQ, IntegerInput.network, joinN]; omega
  obtain ⟨X0, hX0⟩ := spb_exists_opt (joinQ qs).graph.network 0 1 (by norm_num) h1
  have hval := (hP qs hv X0 hX0).1
  have hc := hO _ hval
  have hX : OptimalPair (joinQ qs).graph.network 0 1 (O (joinQ qs)).shore :=
    flowCutAnswer_optimal _ _ _ _ _ hc.2
  exact ⟨hval, (hP qs hv _ hX).2⟩

def labC : Comp → List ℕ
  | .leaf nd t => [nd.ph t]
  | .enc nd H => H.map nd.ph

def labN (nd : INode) : List ℕ := nd.J.map nd.ph

theorem spb_labC_nodeComps (nd : INode) (hne : nd.J ≠ []) :
    (nodeComps nd).flatMap labC = labN nd := by
  unfold nodeComps labN
  split_ifs with h1
  · cases hJ : nd.J with
    | nil => exact absurd hJ hne
    | cons a l =>
      rw [hJ] at h1
      have : l = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at h1; omega)
      subst this
      simp [labC]
  · simp only [List.flatMap_cons, List.flatMap_nil, labC, List.append_nil, ← List.map_append]
    rw [halfL, halfR, List.take_append_drop]

theorem spb_compRes_lab (U : ℕ) (c : Comp) (S : Finset ℕ) :
    ((compRes U c S).2.flatMap labN).Sublist (labC c) := by
  cases c with
  | leaf nd t => simp [compRes]
  | enc nd H =>
    simp only [compRes]
    split_ifs
    · simp
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, labN, labC]
      rw [spb_child_J, List.map_map]
      have : ((H.filter (fun t => t ∈ S ∧ t < nd.k)).map ((nd.child H S).ph ∘ rank S)) =
          (H.filter (fun t => t ∈ S ∧ t < nd.k)).map nd.ph := by
        apply List.map_congr_left
        intro t ht
        simp only [List.mem_filter, decide_eq_true_eq] at ht
        exact spb_child_ph_rank nd H S ht.2.2 ht.2.1
      rw [this]
      exact List.Sublist.map _ List.filter_sublist

theorem spb_zip_sub (U : ℕ) (f : Comp × ℕ → Finset ℕ) (cs : List Comp) (l : List ℕ)
    (hlen : l.length = cs.length) :
    (((cs.zip l).map (fun p => compRes U p.1 (f p))).map Prod.snd).flatten.flatMap labN
      |>.Sublist (cs.flatMap labC) := by
  induction cs generalizing l with
  | nil => simp
  | cons c cs ih =>
    cases l with
    | nil => simp at hlen
    | cons o l =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zip_cons_cons, List.map_cons, List.flatten_cons, List.flatMap_append,
        List.flatMap_cons]
      exact (spb_compRes_lab U c _).append (ih l hlen)

theorem spb_block (hP : PackProj) {O : IntegerQuery → IntegerAnswer} (hO : LawfulWordOracle O)
    (U : ℕ) (cs : List Comp) (hv : ∀ c ∈ cs, (c.query U).Valid) :
    (blockOut O U cs).trace = [joinQ (cs.map (Comp.query U))] ∧
    (joinQ (cs.map (Comp.query U))).Valid ∧
    (∀ x ∈ (blockOut O U cs).cands, ∃ c ∈ cs, ∃ S, OptimalPair (c.query U).graph.network
      (c.query U).source (c.query U).sink S ∧ x ∈ (compRes U c S).1) ∧
    (∀ nd ∈ (blockOut O U cs).next, ∃ c ∈ cs, ∃ S, OptimalPair (c.query U).graph.network
      (c.query U).source (c.query U).sink S ∧ nd ∈ (compRes U c S).2) ∧
    (∀ c ∈ cs, ∃ S, OptimalPair (c.query U).graph.network (c.query U).source (c.query U).sink S ∧
      (∀ x ∈ (compRes U c S).1, x ∈ (blockOut O U cs).cands) ∧
      (∀ nd ∈ (compRes U c S).2, nd ∈ (blockOut O U cs).next)) ∧
    ((blockOut O U cs).next.flatMap labN).Sublist (cs.flatMap labC) := by
  set qs := cs.map (Comp.query U) with hqs
  have hvq : ∀ Q ∈ qs, Q.Valid := by
    intro Q hQ; obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hQ; exact hv c hc
  obtain ⟨hval, hproj⟩ := spb_join_opt hP hO qs hvq
  set X := (O (joinQ qs)).shore with hX
  have hopt : ∀ p ∈ cs.zip (joinOffs qs 2), OptimalPair (p.1.query U).graph.network
      (p.1.query U).source (p.1.query U).sink (projShore (p.1.query U) p.2 X) := by
    intro p hp
    apply hproj (p.1.query U, p.2)
    rw [hqs, List.zip_map_left]
    exact List.mem_map_of_mem hp
  have hcs : ∀ p ∈ cs.zip (joinOffs qs 2), p.1 ∈ cs := fun p hp => (List.of_mem_zip hp).1
  have hlen : (joinOffs qs 2).length = cs.length := by rw [spb_joinOffs_length, hqs, List.length_map]
  refine ⟨rfl, hval, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [blockOut, List.mem_flatten, List.mem_map] at hx
    obtain ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, hx⟩ := hx
    exact ⟨p.1, hcs p hp, _, hopt p hp, hx⟩
  · intro nd hnd
    simp only [blockOut, List.mem_flatten, List.mem_map] at hnd
    obtain ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, hx⟩ := hnd
    exact ⟨p.1, hcs p hp, _, hopt p hp, hx⟩
  · intro c hc
    obtain ⟨o, ho⟩ := spb_mem_zip_of_mem cs _ hlen c hc
    refine ⟨_, hopt _ ho, fun x hx => ?_, fun nd hnd => ?_⟩
    · simp only [blockOut, List.mem_flatten, List.mem_map]
      exact ⟨_, ⟨_, ⟨(c, o), ho, rfl⟩, rfl⟩, hx⟩
    · simp only [blockOut, List.mem_flatten, List.mem_map]
      exact ⟨_, ⟨_, ⟨(c, o), ho, rfl⟩, rfl⟩, hnd⟩
  · show (((cs.zip (joinOffs qs 2)).map (fun p => compRes U p.1 (projShore (p.1.query U) p.2 X))).map
      Prod.snd).flatten.flatMap labN |>.Sublist (cs.flatMap labC)
    exact spb_zip_sub U (fun p => projShore (p.1.query U) p.2 X) cs _ hlen

end ChenCapacityTerminals.Exact.SP.SPB


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPB

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP ChenCapacityTerminals.Exact.XV

def CandOK (Gp : IntegerInput) (r : ℕ) (A : Finset ℕ) (L : ℕ) (c : ℕ × List ℕ) : Prop :=
  c.2.toFinset ⊆ regionS Gp.n r A ∧ c.2.toFinset.Nonempty ∧ c.2.length ≤ Gp.n ∧
  (c.1 : ℝ) = cut Gp.network c.2.toFinset ∧ c.1 < 2 * L

theorem spb_comp_cands {Gp : IntegerInput} {r : ℕ} {A : Finset ℕ} {L : ℕ} {nd : INode}
    (h : NI Gp r (regionS Gp.n r A) nd) {c : Comp} (hc : c ∈ nodeComps nd) (S : Finset ℕ)
    (hS : OptimalPair (c.query (2 * L)).graph.network (c.query (2 * L)).source
      (c.query (2 * L)).sink S) :
    ∀ x ∈ (compRes (2 * L) c S).1, CandOK Gp r A L x := by
  intro x hx
  rcases spb_mem_nodeComps hc with ⟨-, rfl⟩ | ⟨-, H, -, rfl⟩
  · simp only [compRes] at hx
    split_ifs at hx with hlt
    · rw [List.mem_singleton] at hx
      subst hx
      obtain ⟨a1, a2, a3, a4⟩ := spb_leaf_cand h _ S hS.1
      exact ⟨a1, a2, a3, a4, hlt⟩
    · simp at hx
  · simp [compRes] at hx

theorem spb_half_len (J H : List ℕ) (hH : H = halfL J ∨ H = halfR J) :
    H.length ≤ J.length - J.length / 2 := by
  rcases hH with rfl | rfl
  · simp only [halfL, List.length_take]; omega
  · simp only [halfR, List.length_drop]; omega

theorem spb_comp_next {Gp : IntegerInput} {r : ℕ} {A : Finset ℕ} {L D : ℕ} {nd : INode}
    (h : NI Gp r (regionS Gp.n r A) nd) (hL : 1 ≤ L) (hD : 1 ≤ D) (hC : RegionCond Gp r A L D)
    {c : Comp} (hc : c ∈ nodeComps nd) (S : Finset ℕ)
    (hS : OptimalPair (c.query (2 * L)).graph.network (c.query (2 * L)).source
      (c.query (2 * L)).sink S) :
    ∀ nd' ∈ (compRes (2 * L) c S).2, NI Gp r (regionS Gp.n r A) nd' ∧ Small Gp D nd' ∧
      2 ≤ nd.J.length ∧ nd'.J.length ≤ nd.J.length - nd.J.length / 2 := by
  intro nd' hnd'
  rcases spb_mem_nodeComps hc with ⟨-, rfl⟩ | ⟨h2, H, hH, rfl⟩
  · simp [compRes] at hnd'
  · simp only [compRes] at hnd'
    split_ifs at hnd' with hne
    · simp at hnd'
    · rw [List.mem_singleton] at hnd'
      subst hnd'
      obtain ⟨a1, a2⟩ := spb_enc_child h hL hD hC (spb_half_sub _ _ hH) S hS hne
      refine ⟨a1, a2, h2, ?_⟩
      rw [spb_child_J, List.length_map]
      exact (List.length_filter_le _ _).trans (spb_half_len _ _ hH)

theorem spb_comp_cover {Gp : IntegerInput} {r : ℕ} {A : Finset ℕ} {L : ℕ} {nd : INode}
    (h : NI Gp r (regionS Gp.n r A) nd) (hL : 1 ≤ L) {t : ℕ} (ht : t ∈ nd.J)
    {Y : Finset ℕ} (hYR : Y ⊆ regionS Gp.n r A) (hY : nd.ph t ∈ Y)
    (hcut : cut Gp.network Y < 2 * L) :
    ∃ c ∈ nodeComps nd, ∀ S, OptimalPair (c.query (2 * L)).graph.network
      (c.query (2 * L)).source (c.query (2 * L)).sink S →
      (∃ x ∈ (compRes (2 * L) c S).1, (x.1 : ℝ) ≤ cut Gp.network Y) ∨
      ∃ nd' ∈ (compRes (2 * L) c S).2, ∃ t' ∈ nd'.J, nd'.ph t' = nd.ph t := by
  obtain ⟨X0, hX0, hX0c⟩ := h.transfer t ht Y hYR hY
  by_cases h1 : nd.J.length ≤ 1
  · have hJ : nd.J = [t] := by
      cases hJ : nd.J with
      | nil => rw [hJ] at ht; simp at ht
      | cons a l =>
        rw [hJ] at h1 ht
        have : l = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at h1; omega)
        subst this
        simp only [List.mem_singleton] at ht
        rw [ht]
    have hc : nodeComps nd = [.leaf nd t] := by
      unfold nodeComps; rw [if_pos h1, hJ]; rfl
    refine ⟨.leaf nd t, by rw [hc]; exact List.mem_singleton_self _, fun S hS => Or.inl ?_⟩
    have hv : ((leafVal nd S : ℕ) : ℝ) ≤ cut Gp.network Y := by
      rw [spb_leafVal_cast h.base]
      exact (hS.2 X0 hX0).trans hX0c
    have hlt : leafVal nd S < 2 * L := by
      have : ((leafVal nd S : ℕ) : ℝ) < ((2 * L : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    refine ⟨(leafVal nd S, shoreList nd S), ?_, hv⟩
    simp [compRes, hlt]
  · have hmem : t ∈ halfL nd.J ++ halfR nd.J := by rw [halfL, halfR, List.take_append_drop]; exact ht
    obtain ⟨H, hH, htH⟩ : ∃ H, (H = halfL nd.J ∨ H = halfR nd.J) ∧ t ∈ H := by
      rcases List.mem_append.1 hmem with hm | hm
      · exact ⟨_, Or.inl rfl, hm⟩
      · exact ⟨_, Or.inr rfl, hm⟩
    have hc : Comp.enc nd H ∈ nodeComps nd := by
      unfold nodeComps; rw [if_neg h1]
      rcases hH with rfl | rfl <;> simp
    refine ⟨_, hc, fun S hS => Or.inr ?_⟩
    obtain ⟨-, -, f3, -, -⟩ := spb_enc_facts h (spb_half_sub _ _ hH) (2 * L) (by omega) S hS
    have htS : t ∈ S := by
      by_contra htS
      have := f3 t htH htS X0 hX0
      push_cast at this
      linarith
    have htk := (h.jk t ht).1
    have hJ' : rank S t ∈ (nd.child H S).J := by
      rw [spb_child_J, List.mem_map]
      exact ⟨t, List.mem_filter.2 ⟨htH, by simp [htS, htk]⟩, rfl⟩
    have hne : (nd.child H S).J ≠ [] := List.ne_nil_of_mem hJ'
    refine ⟨nd.child H S, ?_, rank S t, hJ', spb_child_ph_rank nd H S htk htS⟩
    simp [compRes, hne]

end ChenCapacityTerminals.Exact.SP.SPB


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPB

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP ChenCapacityTerminals.Exact.XV

theorem spb_foldr_max_le (l : List ℕ) (B : ℕ) (h : ∀ x ∈ l, x ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

def QOK (Gp : IntegerInput) (L : ℕ) (Q : IntegerQuery) : Prop :=
  Q.Valid ∧ Q.graph.n ≤ 3 * Gp.n + 4 ∧ Q.graph.arcs.length ≤ 3 * msz Gp ∧
  ∀ e ∈ Q.graph.arcs, e.capacity ≤ 2 * L + tcap Gp

section level

variable (hP : PackProj) (hPC : PackCount) {O : IntegerQuery → IntegerAnswer}
  (hO : LawfulWordOracle O) {Gp : IntegerInput} {r : ℕ} {A : Finset ℕ} {L D : ℕ}
  (hG : GpOK Gp r) (hL : 1 ≤ L) (hD : 1 ≤ D) (hRC : RegionCond Gp r A L D)
  (lvl : List INode) (hlvl : ∀ nd ∈ lvl, NI Gp r (regionS Gp.n r A) nd)

include hG in
theorem spb_n_pos : 1 ≤ Gp.n := by have := hG.2; omega

theorem spb_msz_ge (Gp : IntegerInput) : Gp.n ≤ msz Gp := Nat.le_add_right _ _

def blocksOf (U n M : ℕ) (lvl : List INode) : List (List Comp) :=
  pack (fun c => qsz (Comp.query U c)) n M (lvl.flatMap nodeComps)

theorem spb_levelOut_eq (U n M : ℕ) (lvl : List INode) :
    levelOut O U n M lvl = ⟨((blocksOf U n M lvl).map (blockOut O U)).map LvlOut.trace |>.flatten,
      ((blocksOf U n M lvl).map (blockOut O U)).map LvlOut.cands |>.flatten,
      ((blocksOf U n M lvl).map (blockOut O U)).map LvlOut.next |>.flatten⟩ := rfl

include hPC hG in
theorem spb_blocks_flat (U : ℕ) (lvl : List INode) :
    (blocksOf U Gp.n (msz Gp) lvl).flatten = lvl.flatMap nodeComps :=
  (hPC _ _ _ _ (spb_n_pos hG) ((spb_n_pos hG).trans (spb_msz_ge Gp))).1

include hlvl in
theorem spb_comps_ok (U : ℕ) (c : Comp) (hc : c ∈ lvl.flatMap nodeComps) :
    ∃ nd ∈ lvl, NI Gp r (regionS Gp.n r A) nd ∧ c ∈ nodeComps nd := by
  obtain ⟨nd, hnd, hc⟩ := List.mem_flatMap.1 hc
  exact ⟨nd, hnd, hlvl nd hnd, hc⟩

include hPC hG hlvl in
theorem spb_block_comp_ok (U : ℕ) (bl : List Comp) (hbl : bl ∈ blocksOf U Gp.n (msz Gp) lvl)
    (c : Comp) (hc : c ∈ bl) :
    ∃ nd ∈ lvl, NI Gp r (regionS Gp.n r A) nd ∧ c ∈ nodeComps nd := by
  apply spb_comps_ok lvl hlvl U c
  rw [← spb_blocks_flat hPC hG U lvl]
  exact List.mem_flatten.2 ⟨bl, hbl, hc⟩

include hP hPC hO hG hlvl in
theorem spb_level_trace :
    ∀ Q ∈ (levelOut O (2 * L) Gp.n (msz Gp) lvl).trace, QOK Gp L Q := by
  intro Q hQ
  rw [spb_levelOut_eq] at hQ
  simp only [List.mem_flatten, List.mem_map] at hQ
  obtain ⟨_, ⟨_, ⟨bl, hbl, rfl⟩, rfl⟩, hQ⟩ := hQ
  have hok := spb_block_comp_ok hPC hG lvl hlvl (2 * L) bl hbl
  have hv : ∀ c ∈ bl, (c.query (2 * L)).Valid ∧ (c.query (2 * L)).graph.n ≤ Gp.n + 1 ∧
      (c.query (2 * L)).graph.arcs.length ≤ msz Gp ∧
      ∀ e ∈ (c.query (2 * L)).graph.arcs, e.capacity ≤ 2 * L + tcap Gp := by
    intro c hc
    obtain ⟨nd, -, hni, hcn⟩ := hok c hc
    exact spb_comp_query hni (2 * L) hcn
  obtain ⟨htr, hval, -⟩ := spb_block hP hO (2 * L) bl (fun c hc => (hv c hc).1)
  rw [htr, List.mem_singleton] at hQ
  subst hQ
  obtain ⟨-, hblk, -⟩ := hPC (fun c => qsz (Comp.query (2 * L) c)) Gp.n (msz Gp)
    (lvl.flatMap nodeComps) (spb_n_pos hG) ((spb_n_pos hG).trans (spb_msz_ge Gp))
  obtain ⟨-, h1, h2⟩ := hblk bl hbl
  simp only [qsz] at h1 h2
  have hm1 := spb_foldr_max_le (bl.map fun c => (c.query (2 * L)).graph.n) (Gp.n + 1)
    (fun x hx => by obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact (hv c hc).2.1)
  have hm2 := spb_foldr_max_le (bl.map fun c => (c.query (2 * L)).graph.arcs.length) (msz Gp)
    (fun x hx => by obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact (hv c hc).2.2.1)
  refine ⟨hval, ?_, ?_, ?_⟩
  · show joinN (bl.map (Comp.query (2 * L))) ≤ 3 * Gp.n + 4
    unfold joinN
    rw [List.map_map]
    have : ((bl.map ((fun Q : IntegerQuery => Q.graph.n) ∘ Comp.query (2 * L))).sum) =
      (bl.map fun c => (c.query (2 * L)).graph.n).sum := rfl
    omega
  · show (joinArcs (bl.map (Comp.query (2 * L))) 2).length ≤ 3 * msz Gp
    rw [spb_joinArcs_length, List.map_map]
    have : ((bl.map ((fun Q : IntegerQuery => Q.graph.arcs.length) ∘ Comp.query (2 * L))).sum) =
      (bl.map fun c => (c.query (2 * L)).graph.arcs.length).sum := rfl
    omega
  · intro e he
    obtain ⟨Q, hQ, e', he', hce⟩ := spb_joinArcs_cap _ _ e he
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hQ
    rw [hce]; exact (hv c hc).2.2.2 e' he'

include hP hPC hO hG hlvl in
theorem spb_level_cands :
    ∀ x ∈ (levelOut O (2 * L) Gp.n (msz Gp) lvl).cands, CandOK Gp r A L x := by
  intro x hx
  rw [spb_levelOut_eq] at hx
  simp only [List.mem_flatten, List.mem_map] at hx
  obtain ⟨_, ⟨_, ⟨bl, hbl, rfl⟩, rfl⟩, hx⟩ := hx
  have hok := spb_block_comp_ok hPC hG lvl hlvl (2 * L) bl hbl
  obtain ⟨-, -, hc, -⟩ := spb_block hP hO (2 * L) bl (fun c hc => by
    obtain ⟨nd, -, hni, hcn⟩ := hok c hc; exact (spb_comp_query hni (2 * L) hcn).1)
  obtain ⟨c, hcb, S, hS, hxS⟩ := hc x hx
  obtain ⟨nd, -, hni, hcn⟩ := hok c hcb
  exact spb_comp_cands hni hcn S hS x hxS

include hP hPC hO hG hL hD hRC hlvl in
theorem spb_level_next :
    ∀ nd' ∈ (levelOut O (2 * L) Gp.n (msz Gp) lvl).next,
      NI Gp r (regionS Gp.n r A) nd' ∧ Small Gp D nd' ∧
      ∃ nd ∈ lvl, 2 ≤ nd.J.length ∧ nd'.J.length ≤ nd.J.length - nd.J.length / 2 := by
  intro x hx
  rw [spb_levelOut_eq] at hx
  simp only [List.mem_flatten, List.mem_map] at hx
  obtain ⟨_, ⟨_, ⟨bl, hbl, rfl⟩, rfl⟩, hx⟩ := hx
  have hok := spb_block_comp_ok hPC hG lvl hlvl (2 * L) bl hbl
  obtain ⟨-, -, -, hc, -⟩ := spb_block hP hO (2 * L) bl (fun c hc => by
    obtain ⟨nd, -, hni, hcn⟩ := hok c hc; exact (spb_comp_query hni (2 * L) hcn).1)
  obtain ⟨c, hcb, S, hS, hxS⟩ := hc x hx
  obtain ⟨nd, hnd, hni, hcn⟩ := hok c hcb
  obtain ⟨a1, a2, a3, a4⟩ := spb_comp_next hni hL hD hRC hcn S hS x hxS
  exact ⟨a1, a2, nd, hnd, a3, a4⟩

include hP hPC hO hG hlvl in
theorem spb_level_lab :
    ((levelOut O (2 * L) Gp.n (msz Gp) lvl).next.flatMap labN).Sublist (lvl.flatMap labN) := by
  rw [spb_levelOut_eq]
  have hstep : ∀ bl ∈ blocksOf (2 * L) Gp.n (msz Gp) lvl,
      ((blockOut O (2 * L) bl).next.flatMap labN).Sublist (bl.flatMap labC) := by
    intro bl hbl
    have hok := spb_block_comp_ok hPC hG lvl hlvl (2 * L) bl hbl
    exact (spb_block hP hO (2 * L) bl (fun c hc => by
      obtain ⟨nd, -, hni, hcn⟩ := hok c hc; exact (spb_comp_query hni (2 * L) hcn).1)).2.2.2.2.2
  have hgen : ∀ bls : List (List Comp), (∀ bl ∈ bls,
      ((blockOut O (2 * L) bl).next.flatMap labN).Sublist (bl.flatMap labC)) →
      List.Sublist ((((bls.map (blockOut O (2 * L))).map LvlOut.next).flatten).flatMap labN)
        (bls.flatten.flatMap labC) := by
    intro bls hb
    induction bls with
    | nil => simp
    | cons bl bls ih =>
      simp only [List.map_cons, List.flatten_cons, List.flatMap_append]
      exact (hb bl (List.mem_cons_self ..)).append (ih fun b hb' => hb b (List.mem_cons_of_mem _ hb'))
  refine (hgen _ hstep).trans ?_
  rw [spb_blocks_flat hPC hG, List.flatMap_assoc]
  have : lvl.flatMap (fun nd => (nodeComps nd).flatMap labC) = lvl.flatMap labN := by
    apply List.flatMap_congr
    intro nd hnd
    exact spb_labC_nodeComps nd (hlvl nd hnd).jne
  rw [this]

include hP hPC hO hG hL hlvl in
theorem spb_level_cover (nd : INode) (hnd : nd ∈ lvl) (t : ℕ) (ht : t ∈ nd.J)
    (Y : Finset ℕ) (hYR : Y ⊆ regionS Gp.n r A) (hY : nd.ph t ∈ Y)
    (hcut : cut Gp.network Y < 2 * L) :
    (∃ x ∈ (levelOut O (2 * L) Gp.n (msz Gp) lvl).cands, (x.1 : ℝ) ≤ cut Gp.network Y) ∨
    ∃ nd' ∈ (levelOut O (2 * L) Gp.n (msz Gp) lvl).next, ∃ t' ∈ nd'.J, nd'.ph t' = nd.ph t := by
  obtain ⟨c, hc, hcov⟩ := spb_comp_cover (hlvl nd hnd) hL ht hYR hY hcut
  have hcc : c ∈ (blocksOf (2 * L) Gp.n (msz Gp) lvl).flatten := by
    rw [spb_blocks_flat hPC hG]; exact List.mem_flatMap.2 ⟨nd, hnd, hc⟩
  obtain ⟨bl, hbl, hcb⟩ := List.mem_flatten.1 hcc
  have hok := spb_block_comp_ok hPC hG lvl hlvl (2 * L) bl hbl
  obtain ⟨-, -, -, -, hin, -⟩ := spb_block hP hO (2 * L) bl (fun c hc => by
    obtain ⟨nd, -, hni, hcn⟩ := hok c hc; exact (spb_comp_query hni (2 * L) hcn).1)
  obtain ⟨S, hS, hin1, hin2⟩ := hin c hcb
  have hmem : blockOut O (2 * L) bl ∈ (blocksOf (2 * L) Gp.n (msz Gp) lvl).map (blockOut O (2 * L)) :=
    List.mem_map_of_mem hbl
  rw [spb_levelOut_eq]
  rcases hcov S hS with ⟨x, hx, hxv⟩ | ⟨nd', hnd', t', ht', he⟩
  · left
    exact ⟨x, List.mem_flatten.2 ⟨_, List.mem_map_of_mem hmem, hin1 x hx⟩, hxv⟩
  · right
    exact ⟨nd', List.mem_flatten.2 ⟨_, List.mem_map_of_mem hmem, hin2 nd' hnd'⟩, t', ht', he⟩

theorem spb_level_trace_len (U n M : ℕ) (lvl : List INode) :
    (levelOut O U n M lvl).trace.length = (blocksOf U n M lvl).length := by
  rw [spb_levelOut_eq]
  simp only
  induction blocksOf U n M lvl with
  | nil => rfl
  | cons bl bls ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, ih]
    simp [blockOut]
    omega

end level

end ChenCapacityTerminals.Exact.SP.SPB


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPB

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP ChenCapacityTerminals.Exact.XV

theorem spb_batchGo_nil (O : IntegerQuery → IntegerAnswer) (U n M f : ℕ) :
    batchGo O U n M f [] = ([], []) := by
  cases f <;> simp [batchGo]

theorem spb_batchGo_succ (O : IntegerQuery → IntegerAnswer) (U n M f : ℕ) (lvl : List INode)
    (h : lvl ≠ []) :
    batchGo O U n M (f + 1) lvl = ((levelOut O U n M lvl).trace ++
      (batchGo O U n M f (levelOut O U n M lvl).next).1,
      (levelOut O U n M lvl).cands ++ (batchGo O U n M f (levelOut O U n M lvl).next).2) := by
  simp only [batchGo, if_neg h]

section batch

variable (hP : PackProj) (hPC : PackCount) {O : IntegerQuery → IntegerAnswer}
  (hO : LawfulWordOracle O) {Gp : IntegerInput} {r : ℕ} {A : Finset ℕ} {L D : ℕ}
  (hG : GpOK Gp r) (hL : 1 ≤ L) (hD : 1 ≤ D) (hRC : RegionCond Gp r A L D)

include hP hPC hO hG hL hD hRC in
theorem spb_go_valid (f : ℕ) : ∀ lvl : List INode, (∀ nd ∈ lvl, NI Gp r (regionS Gp.n r A) nd) →
    (∀ Q ∈ (batchGo O (2 * L) Gp.n (msz Gp) f lvl).1, QOK Gp L Q) ∧
    (∀ x ∈ (batchGo O (2 * L) Gp.n (msz Gp) f lvl).2, CandOK Gp r A L x) := by
  induction f with
  | zero => intro lvl _; simp [batchGo]
  | succ f ih =>
    intro lvl hlvl
    by_cases hnil : lvl = []
    · subst hnil; rw [spb_batchGo_nil]; simp
    rw [spb_batchGo_succ _ _ _ _ _ _ hnil]
    have hnext := spb_level_next hP hPC hO hG hL hD hRC lvl hlvl
    obtain ⟨ih1, ih2⟩ := ih _ (fun nd hnd => (hnext nd hnd).1)
    refine ⟨fun Q hQ => ?_, fun x hx => ?_⟩
    · rcases List.mem_append.1 hQ with hQ | hQ
      · exact spb_level_trace hP hPC hO hG lvl hlvl Q hQ
      · exact ih1 Q hQ
    · rcases List.mem_append.1 hx with hx | hx
      · exact spb_level_cands hP hPC hO hG lvl hlvl x hx
      · exact ih2 x hx

include hP hPC hO hG hL hD hRC in
theorem spb_go_cover (t0 : ℕ) (Y : Finset ℕ) (hYR : Y ⊆ regionS Gp.n r A) (hY : t0 ∈ Y)
    (hcut : cut Gp.network Y < 2 * L) (f : ℕ) : ∀ lvl : List INode,
    (∀ nd ∈ lvl, NI Gp r (regionS Gp.n r A) nd ∧ nd.J.length ≤ f) →
    (∃ nd ∈ lvl, ∃ t ∈ nd.J, nd.ph t = t0) →
    ∃ x ∈ (batchGo O (2 * L) Gp.n (msz Gp) f lvl).2, (x.1 : ℝ) ≤ cut Gp.network Y := by
  induction f with
  | zero =>
    rintro lvl hlvl ⟨nd, hnd, t, ht, -⟩
    have := (hlvl nd hnd).2
    have : nd.J.length ≠ 0 := by simpa using List.ne_nil_of_mem ht
    omega
  | succ f ih =>
    rintro lvl hlvl ⟨nd, hnd, t, ht, hph⟩
    have hnil : lvl ≠ [] := List.ne_nil_of_mem hnd
    rw [spb_batchGo_succ _ _ _ _ _ _ hnil]
    have hlvl' : ∀ nd ∈ lvl, NI Gp r (regionS Gp.n r A) nd := fun nd hnd => (hlvl nd hnd).1
    rcases spb_level_cover hP hPC hO hG hL lvl hlvl' nd hnd t ht Y hYR (hph ▸ hY) hcut with
      ⟨x, hx, hxv⟩ | ⟨nd', hnd', t', ht', he⟩
    · exact ⟨x, List.mem_append_left _ hx, hxv⟩
    · have hnext := spb_level_next hP hPC hO hG hL hD hRC lvl hlvl'
      obtain ⟨x, hx, hxv⟩ := ih _ (fun m hm => by
        obtain ⟨a1, -, ndp, hndp, a3, a4⟩ := hnext m hm
        refine ⟨a1, ?_⟩
        have := (hlvl ndp hndp).2
        omega) ⟨nd', hnd', t', ht', he.trans hph⟩
      exact ⟨x, List.mem_append_right _ hx, hxv⟩

include hP hPC hO hG hL hD hRC in
theorem spb_levels_ni (f : ℕ) : ∀ lvl : List INode, (∀ nd ∈ lvl, NI Gp r (regionS Gp.n r A) nd) →
    ∀ l ∈ levels O (2 * L) Gp.n (msz Gp) f lvl, ∀ nd ∈ l, NI Gp r (regionS Gp.n r A) nd := by
  induction f with
  | zero => intro lvl _ l hl; simp [levels] at hl
  | succ f ih =>
    intro lvl hlvl l hl
    simp only [levels] at hl
    split_ifs at hl with hnil
    · simp at hl
    · rcases List.mem_cons.1 hl with rfl | hl
      · exact hlvl
      · exact ih _ (fun nd hnd => (spb_level_next hP hPC hO hG hL hD hRC lvl hlvl nd hnd).1) l hl

end batch

theorem spb_root_J_len (Gp : IntegerInput) (r : ℕ) (A : Finset ℕ) (Jl : List ℕ) :
    (bRoot Gp r A Jl).J.length ≤ Jl.length := by
  unfold bRoot
  rw [spb_child_J, List.length_map]
  exact List.length_filter_le _ _

theorem spb_root_lab (Gp : IntegerInput) (r : ℕ) (A : Finset ℕ) (Jl : List ℕ) :
    (labN (bRoot Gp r A Jl)).Sublist Jl := by
  unfold labN bRoot
  rw [spb_child_J, List.map_map]
  have : (Jl.filter (fun t => t ∈ regionS Gp.n r A ∧ t < (gNode Gp r).k)).map
      (((gNode Gp r).child Jl (regionS Gp.n r A)).ph ∘ rank (regionS Gp.n r A)) =
      Jl.filter (fun t => t ∈ regionS Gp.n r A ∧ t < (gNode Gp r).k) := by
    conv_rhs => rw [← List.map_id (Jl.filter _)]
    apply List.map_congr_left
    intro t ht
    simp only [List.mem_filter, decide_eq_true_eq] at ht
    simp only [Function.comp, id]
    rw [spb_child_ph_rank _ _ _ ht.2.2 ht.2.1]
    exact spb_gNode_ph ht.2.2
  rw [this]
  exact List.filter_sublist

end ChenCapacityTerminals.Exact.SP.SPB


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPB

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP ChenCapacityTerminals.Exact.XV

theorem spb_clog_half (c x : ℕ) (hc : 2 ≤ c) (hx : x ≤ c - c / 2) :
    Nat.clog 2 x + 1 ≤ Nat.clog 2 c := by
  have hK := Nat.le_pow_clog (by norm_num : 1 < 2) c
  have hpos := Nat.clog_pos (by norm_num : 1 < 2) (by omega : 1 < c)
  set K := Nat.clog 2 c
  obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  rw [hK'] at hK ⊢
  have : x ≤ 2 ^ K' := by rw [pow_succ] at hK; omega
  have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).2 this
  omega

theorem spb_frac_helper (n M X Y Z : ℝ) (hn : 0 < n) (hM : 0 < M) (h : X + n / M * Y ≤ Z) :
    X / n + Y / M ≤ Z / n := by
  have : Y / M = (n / M * Y) / n := by field_simp
  rw [this, ← add_div]
  exact div_le_div_of_nonneg_right h hn.le

theorem spb_node_weight {Gp : IntegerInput} {r : ℕ} {R : Finset ℕ} {D : ℕ} {nd : INode} (U : ℕ)
    (h : NI Gp r R nd) (hs : Small Gp D nd) (hn : 1 ≤ Gp.n) :
    ((((nodeComps nd).map fun c => (c.query U).graph.n).sum : ℕ) : ℝ) / Gp.n +
      ((((nodeComps nd).map fun c => (c.query U).graph.arcs.length).sum : ℕ) : ℝ) / msz Gp ≤
      (4 * (D : ℝ) + 5) * nd.J.length / Gp.n := by
  have hnr : (0 : ℝ) < Gp.n := by exact_mod_cast hn
  have hMr : (0 : ℝ) < msz Gp := by exact_mod_cast (hn.trans (spb_msz_ge Gp))
  have hnM : (Gp.n : ℝ) / msz Gp ≤ 1 := by
    rw [div_le_one hMr]; exact_mod_cast spb_msz_ge Gp
  have hnM0 : (0 : ℝ) ≤ Gp.n / msz Gp := by positivity
  have hJ1 : (1 : ℝ) ≤ nd.J.length := by
    have : nd.J.length ≠ 0 := fun h0 => h.jne (List.eq_nil_of_length_eq_zero h0)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  unfold Small at hs
  apply spb_frac_helper _ _ _ _ _ hnr hMr
  unfold nodeComps
  split_ifs with h1
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Comp.query,
      leafQI, INode.net]
    nlinarith
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Comp.query,
      encQI, List.length_append, List.length_map]
    have hlen : (halfL nd.J).length + (halfR nd.J).length = nd.J.length := by
      rw [← List.length_append, halfL, halfR, List.take_append_drop]
    have hlenr : ((halfL nd.J).length : ℝ) + (halfR nd.J).length = nd.J.length := by
      exact_mod_cast hlen
    push_cast
    have : (Gp.n : ℝ) / msz Gp * nd.J.length ≤ nd.J.length := by nlinarith
    nlinarith

theorem spb_lvl_weight {Gp : IntegerInput} {r : ℕ} {R : Finset ℕ} {D : ℕ} (U : ℕ) (hn : 1 ≤ Gp.n)
    (lvl : List INode) (hlvl : ∀ nd ∈ lvl, NI Gp r R nd ∧ Small Gp D nd) :
    ((((lvl.flatMap nodeComps).map fun c => (c.query U).graph.n).sum : ℕ) : ℝ) / Gp.n +
      ((((lvl.flatMap nodeComps).map fun c => (c.query U).graph.arcs.length).sum : ℕ) : ℝ) / msz Gp ≤
      (4 * (D : ℝ) + 5) * (lvl.flatMap labN).length / Gp.n := by
  induction lvl with
  | nil => simp
  | cons nd lvl ih =>
    have h1 := spb_node_weight U (hlvl nd (List.mem_cons_self ..)).1 (hlvl nd (List.mem_cons_self ..)).2 hn
    have h2 := ih (fun m hm => hlvl m (List.mem_cons_of_mem _ hm))
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_append,
      Nat.cast_add, labN, List.length_map] at h1 h2 ⊢
    rw [add_div, add_div, mul_add, add_div]
    linarith

theorem spb_len_le_flatten {α : Type} (bls : List (List α)) (h : ∀ bl ∈ bls, bl ≠ []) :
    bls.length ≤ bls.flatten.length := by
  induction bls with
  | nil => simp
  | cons bl bls ih =>
    have h1 := h bl (List.mem_cons_self ..)
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have : bl.length ≠ 0 := fun h0 => h1 (List.eq_nil_of_length_eq_zero h0)
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

section count

variable (hP : PackProj) (hPC : PackCount) {O : IntegerQuery → IntegerAnswer}
  (hO : LawfulWordOracle O) {Gp : IntegerInput} {r : ℕ} {A : Finset ℕ} {L D : ℕ}
  (hG : GpOK Gp r) (hL : 1 ≤ L) (hD : 1 ≤ D) (hRC : RegionCond Gp r A L D)

include hPC hG in
theorem spb_level_count (lvl : List INode)
    (hlvl : ∀ nd ∈ lvl, NI Gp r (regionS Gp.n r A) nd ∧ Small Gp D nd) :
    ((levelOut O (2 * L) Gp.n (msz Gp) lvl).trace.length : ℝ) ≤
      1 + (4 * (D : ℝ) + 5) * (lvl.flatMap labN).length / Gp.n := by
  rw [spb_level_trace_len]
  have hn := spb_n_pos hG
  obtain ⟨-, -, hcnt⟩ := hPC (fun c => qsz (Comp.query (2 * L) c)) Gp.n (msz Gp)
    (lvl.flatMap nodeComps) hn (hn.trans (spb_msz_ge Gp))
  simp only [qsz] at hcnt
  have hw := spb_lvl_weight (2 * L) hn lvl hlvl
  unfold blocksOf
  simp only [qsz]
  linarith

include hP hPC hO hG hL hD hRC in
theorem spb_go_count (Jl : List ℕ) (f : ℕ) : ∀ (lvl : List INode) (m : ℕ),
    (∀ nd ∈ lvl, NI Gp r (regionS Gp.n r A) nd ∧ Small Gp D nd ∧ nd.J.length ≤ m) →
    (lvl.flatMap labN).Sublist Jl →
    ((batchGo O (2 * L) Gp.n (msz Gp) f lvl).1.length : ℝ) ≤
      ((Nat.clog 2 m : ℝ) + 1) * (1 + (4 * (D : ℝ) + 5) * Jl.length / Gp.n) := by
  have hn : (0 : ℝ) < Gp.n := by exact_mod_cast spb_n_pos hG
  have hB : (0 : ℝ) ≤ (4 * (D : ℝ) + 5) * Jl.length / Gp.n := by positivity
  induction f with
  | zero => intro lvl m _ _; simp [batchGo]; positivity
  | succ f ih =>
    intro lvl m hlvl hsub
    by_cases hnil : lvl = []
    · subst hnil; rw [spb_batchGo_nil]; simp; positivity
    rw [spb_batchGo_succ _ _ _ _ _ _ hnil]
    have hlvl' : ∀ nd ∈ lvl, NI Gp r (regionS Gp.n r A) nd := fun nd hnd => (hlvl nd hnd).1
    have hc := spb_level_count hPC (O := O) (L := L) hG lvl (fun nd hnd => ⟨(hlvl nd hnd).1, (hlvl nd hnd).2.1⟩)
    have hlen : ((lvl.flatMap labN).length : ℝ) ≤ Jl.length := by exact_mod_cast hsub.length_le
    have hc' : ((levelOut O (2 * L) Gp.n (msz Gp) lvl).trace.length : ℝ) ≤
        1 + (4 * (D : ℝ) + 5) * Jl.length / Gp.n := by
      refine hc.trans ?_
      have : (4 * (D : ℝ) + 5) * (lvl.flatMap labN).length ≤ (4 * (D : ℝ) + 5) * Jl.length :=
        mul_le_mul_of_nonneg_left hlen (by positivity)
      have := div_le_div_of_nonneg_right this hn.le
      linarith
    have hnext := spb_level_next hP hPC hO hG hL hD hRC lvl hlvl'
    rw [List.length_append, Nat.cast_add]
    have hclog0 : (0 : ℝ) ≤ Nat.clog 2 m := Nat.cast_nonneg _
    by_cases hm : m ≤ 1
    · have hemp : (levelOut O (2 * L) Gp.n (msz Gp) lvl).next = [] := by
        apply List.eq_nil_iff_forall_not_mem.2
        intro nd' hnd'
        obtain ⟨-, -, ndp, hndp, a3, -⟩ := hnext nd' hnd'
        have := (hlvl ndp hndp).2.2
        omega
      rw [hemp, spb_batchGo_nil]
      simp only [List.length_nil, Nat.cast_zero, add_zero]
      nlinarith
    · have hih := ih (levelOut O (2 * L) Gp.n (msz Gp) lvl).next (m - m / 2) (fun nd' hnd' => by
          obtain ⟨a1, a2, ndp, hndp, a3, a4⟩ := hnext nd' hnd'
          have := (hlvl ndp hndp).2.2
          exact ⟨a1, a2, by omega⟩)
        ((spb_level_lab hP hPC hO hG lvl hlvl').trans hsub)
      have hcl := spb_clog_half m (m - m / 2) (by omega) le_rfl
      have hcl' : (Nat.clog 2 (m - m / 2) : ℝ) + 1 ≤ Nat.clog 2 m := by exact_mod_cast hcl
      have := mul_le_mul_of_nonneg_right hcl' (by linarith : (0 : ℝ) ≤ 1 + (4 * (D : ℝ) + 5) * Jl.length / Gp.n)
      nlinarith

end count

end ChenCapacityTerminals.Exact.SP.SPB


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPB

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP ChenCapacityTerminals.Exact.XV

theorem spb_root_single {Gp : IntegerInput} {r : ℕ} {A J : Finset ℕ} (hG : GpOK Gp r)
    (hJ : J.Nonempty) (hJR : J ⊆ regionS Gp.n r A) :
    ∀ nd ∈ [bRoot Gp r A (listOf Gp.n J)], NI Gp r (regionS Gp.n r A) nd := by
  intro nd hnd
  rw [List.mem_singleton] at hnd
  subst hnd
  exact spb_root_ni hG hJ hJR

theorem spb_valid_final (hP : PackProj) (hC : PackCount) : BatchValid := by
  rintro O Gp r A Jl L D ⟨hO, hG, hL, hD, ⟨J, hJ, hJR, rfl⟩, hRC⟩
  obtain ⟨h1, h2⟩ := spb_go_valid hP hC hO hG hL hD hRC ((listOf Gp.n J).length + 1) _
    (spb_root_single hG hJ hJR)
  exact ⟨fun Q hQ => h1 Q hQ, fun c hc => h2 c hc⟩

theorem spb_cover_final (hP : PackProj) (hC : PackCount) : BatchCover := by
  rintro O Gp r A Jl L D ⟨hO, hG, hL, hD, ⟨J, hJ, hJR, rfl⟩, hRC⟩ t ht Y hYR hY hcut
  have hroot := spb_root_ni hG hJ hJR
  obtain ⟨htn, htJ⟩ := spb_listOf_mem.1 ht
  have htR := hJR htJ
  apply spb_go_cover hP hC hO hG hL hD hRC t Y hYR hY hcut _ _
  · intro nd hnd
    rw [List.mem_singleton] at hnd
    subst hnd
    exact ⟨hroot, (spb_root_J_len Gp r A _).trans (Nat.le_succ _)⟩
  · refine ⟨_, List.mem_singleton_self _, rank (regionS Gp.n r A) t, ?_, ?_⟩
    · unfold bRoot
      rw [spb_child_J, List.mem_map]
      exact ⟨t, List.mem_filter.2 ⟨ht, by simp [htR, gNode, htn]⟩, rfl⟩
    · unfold bRoot
      rw [spb_child_ph_rank _ _ _ (show t < (gNode Gp r).k from htn) htR]
      exact spb_gNode_ph htn

theorem spb_nodes_final (hP : PackProj) (hC : PackCount) : BatchNodesWF := by
  rintro O Gp r A Jl L D ⟨hO, hG, hL, hD, ⟨J, hJ, hJR, rfl⟩, hRC⟩ lvl hlvl nd hnd
  have h := spb_levels_ni hP hC hO hG hL hD hRC _ _ (spb_root_single hG hJ hJR) lvl hlvl nd hnd
  have hb := h.base
  refine ⟨h.jne, hb.rtk, spb_nb_k_le hb, (spb_nb_arcs_le hb).trans (Nat.le_add_left _ _), hb.plen,
    fun e he => ⟨(hb.arcs e he).1, (hb.arcs e he).2.1, (hb.arcs e he).2.2.2⟩, h.jk, h.jnd,
    fun x hx => ?_, fun c hc => (spb_comp_query h (2 * L) hc).1⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  have := hb.phn i (hb.plen ▸ hi)
  rwa [INode.ph, List.getD_eq_getElem _ _ hi] at this

theorem spb_count_final (hP : PackProj) (hC : PackCount) : BatchCount := by
  rintro O Gp r A Jl L D ⟨hO, hG, hL, hD, ⟨J, hJ, hJR, rfl⟩, hRC⟩
  set Jl := listOf Gp.n J with hJl
  set root := bRoot Gp r A Jl with hrootdef
  have hroot : NI Gp r (regionS Gp.n r A) root := spb_root_ni hG hJ hJR
  have hsing := spb_root_single hG hJ hJR
  have hn : (0 : ℝ) < Gp.n := by exact_mod_cast spb_n_pos hG
  set c := Jl.length with hc
  set B := (4 * (D : ℝ) + 5) * c / Gp.n with hBdef
  have hB : 0 ≤ B := by positivity
  have hclog0 : (0 : ℝ) ≤ Nat.clog 2 c := Nat.cast_nonneg _
  have hnil : [root] ≠ [] := List.cons_ne_nil _ _
  show ((batchGo O (2 * L) Gp.n (msz Gp) (c + 1) [root]).1.length : ℝ) ≤ _
  rw [spb_batchGo_succ _ _ _ _ _ _ hnil, List.length_append, Nat.cast_add]

  have hlvl0 : ((levelOut O (2 * L) Gp.n (msz Gp) [root]).trace.length : ℝ) ≤ 2 := by
    rw [spb_level_trace_len]
    have hn1 := spb_n_pos hG
    obtain ⟨hflat, hblk, -⟩ := hC (fun c => qsz (Comp.query (2 * L) c)) Gp.n (msz Gp)
      ([root].flatMap nodeComps) hn1 (hn1.trans (spb_msz_ge Gp))
    have h1 := spb_len_le_flatten _ (fun bl hbl => (hblk bl hbl).1)
    rw [hflat] at h1
    have h2 : ([root].flatMap nodeComps).length ≤ 2 := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      unfold nodeComps; split_ifs <;> simp
    have : (blocksOf (2 * L) Gp.n (msz Gp) [root]).length ≤ 2 := h1.trans h2
    exact_mod_cast this
  have hnext := spb_level_next hP hC hO hG hL hD hRC [root] hsing
  have hrootJ : root.J.length ≤ c := spb_root_J_len Gp r A Jl
  have hrest : ((batchGo O (2 * L) Gp.n (msz Gp) c (levelOut O (2 * L) Gp.n (msz Gp) [root]).next).1.length
      : ℝ) ≤ (Nat.clog 2 c : ℝ) * (1 + B) := by
    by_cases hc1 : c ≤ 1
    · have hemp : (levelOut O (2 * L) Gp.n (msz Gp) [root]).next = [] := by
        apply List.eq_nil_iff_forall_not_mem.2
        intro nd' hnd'
        obtain ⟨-, -, ndp, hndp, a3, -⟩ := hnext nd' hnd'
        rw [List.mem_singleton] at hndp; subst hndp
        omega
      rw [hemp, spb_batchGo_nil]
      simp only [List.length_nil, Nat.cast_zero]
      positivity
    · have hih := spb_go_count hP hC hO hG hL hD hRC Jl c _ (c - c / 2) (fun nd' hnd' => by
          obtain ⟨a1, a2, ndp, hndp, a3, a4⟩ := hnext nd' hnd'
          rw [List.mem_singleton] at hndp; subst hndp
          exact ⟨a1, a2, by omega⟩)
        ((spb_level_lab hP hC hO hG [root] hsing).trans (by
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          exact spb_root_lab Gp r A Jl))
      have hcl := spb_clog_half c (c - c / 2) (by omega) le_rfl
      have hcl' : (Nat.clog 2 (c - c / 2) : ℝ) + 1 ≤ Nat.clog 2 c := by exact_mod_cast hcl
      have := mul_le_mul_of_nonneg_right hcl' (by linarith : (0 : ℝ) ≤ 1 + B)
      rw [← hc, ← hBdef] at hih
      linarith
  have hBB : B ≤ (4 * (D : ℝ) + 6) * c / Gp.n := by
    rw [hBdef]
    apply div_le_div_of_nonneg_right _ hn.le
    have : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hBB hclog0
  have hB2 : (0 : ℝ) ≤ (4 * (D : ℝ) + 6) * c / Gp.n := hB.trans hBB
  nlinarith

end ChenCapacityTerminals.Exact.SP.SPB


end


