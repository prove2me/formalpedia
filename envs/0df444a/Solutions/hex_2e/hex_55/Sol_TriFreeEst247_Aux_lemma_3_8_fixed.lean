-- Prove2me | solution 1 for TriFreeEst247.Aux.lemma_3_8_fixed
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:33:16.537686+00:00
-- url     : https://prove2.me/submissions/2d8fc536-fb19-4c16-8dd3-d5478ea1e2f0

import Mathlib
import Definitions.hex_e3.hex_d9.Def_TriFreeEst247_Main_BlockUpdates

open scoped ENNReal

namespace FB

open TriFreeEst247.Main

theorem mem_edges {n : ℕ} (G : Graph n) (e : Sym2 (Fin n)) : e ∈ edges G ↔ e ∈ G.edgeSet := by
  unfold edges; simp

theorem mk_mem_edges {n : ℕ} (G : Graph n) (x y : Fin n) : s(x, y) ∈ edges G ↔ G.Adj x y := by
  rw [mem_edges]; simp

theorem edgeGraph_adj {n : ℕ} (F : EdgeSet n) (x y : Fin n) :
    (edgeGraph F).Adj x y ↔ s(x, y) ∈ F ∧ x ≠ y := by
  unfold edgeGraph; simp [SimpleGraph.fromEdgeSet_adj]

theorem sym2_exists_iff {n : ℕ} (P : Fin n → Fin n → Prop) (hP : ∀ x y, P x y ↔ P y x)
    (x y : Fin n) : (∃ a b, s(x, y) = s(a, b) ∧ P a b) ↔ P x y := by
  constructor
  · rintro ⟨a, b, h, hab⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact (hP _ _).1 hab
  · intro h; exact ⟨x, y, rfl, h⟩

theorem mem_mono {n L : ℕ} (G : Graph n) (c : Fin n → Fin L) (x y : Fin n) :
    s(x, y) ∈ monochromatic G c ↔ G.Adj x y ∧ c x = c y := by
  unfold monochromatic
  rw [Finset.mem_filter, mk_mem_edges,
    sym2_exists_iff (fun a b => c a = c b) (fun a b => eq_comm) x y]

theorem mono_sub {n L : ℕ} (G : Graph n) (c : Fin n → Fin L) : monochromatic G c ⊆ edges G := by
  unfold monochromatic; exact Finset.filter_subset _ _

theorem mem_colored {n L : ℕ} (G : Graph n) (c : Fin n → Fin L) (x y : Fin n) :
    s(x, y) ∈ coloredEdges G c ↔ G.Adj x y ∧ c x ≠ c y := by
  unfold coloredEdges
  rw [Finset.mem_sdiff, mk_mem_edges, mem_mono]; tauto

theorem colored_sub {n L : ℕ} (G : Graph n) (c : Fin n → Fin L) : coloredEdges G c ⊆ edges G := by
  unfold coloredEdges; exact Finset.sdiff_subset

theorem blockIndex_comm {L : ℕ} (a b : Fin L) : blockIndex a b = blockIndex b a := by
  unfold blockIndex; exact add_comm a b

theorem mem_block {n L : ℕ} (G : Graph n) (c : Fin n → Fin L) (i : Fin L) (x y : Fin n) :
    s(x, y) ∈ edgeBlock G c i ↔ (G.Adj x y ∧ c x ≠ c y) ∧ blockIndex (c x) (c y) = i := by
  unfold edgeBlock
  rw [Finset.mem_filter, mem_colored,
    sym2_exists_iff (fun a b => blockIndex (c a) (c b) = i)
      (fun a b => by rw [blockIndex_comm]) x y]

theorem block_sub {n L : ℕ} (G : Graph n) (c : Fin n → Fin L) (i : Fin L) :
    edgeBlock G c i ⊆ coloredEdges G c := by
  unfold edgeBlock; exact Finset.filter_subset _ _

theorem diag_not_mem {n : ℕ} (G : Graph n) (F : EdgeSet n) (hF : F ⊆ edges G) (x : Fin n) :
    s(x, x) ∉ F := by
  intro h
  have := (mk_mem_edges G x x).1 (hF h)
  exact G.irrefl this

theorem class_bound {n L : ℕ} (hL : 1 ≤ L) (c : Fin n → Fin L) (hc : balanced c) (a : Fin L) :
    ((Finset.univ.filter (fun x => c x = a)).card : ℝ) - 1 ≤ (n : ℝ) / L := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  rw [le_div_iff₀ hLpos]
  have hsum : ∑ b : Fin L, (Finset.univ.filter (fun x => c x = b)).card = n := by
    have := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
      (fun x _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  have hle : ∀ b : Fin L, ((Finset.univ.filter (fun x => c x = a)).card : ℝ) - 1 ≤
      (Finset.univ.filter (fun x => c x = b)).card := by
    intro b
    have := hc a b
    have : ((Finset.univ.filter (fun x => c x = a)).card : ℝ) ≤
        (Finset.univ.filter (fun x => c x = b)).card + 1 := by exact_mod_cast this
    linarith
  have := Finset.sum_le_sum (fun b (_ : b ∈ (Finset.univ : Finset (Fin L))) => hle b)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have hn : (n : ℝ) = ∑ b : Fin L, ((Finset.univ.filter (fun x => c x = b)).card : ℝ) := by
    exact_mod_cast hsum.symm
  rw [hn]; linarith

theorem part_i {n L : ℕ} (hL : 1 ≤ L) (G : Graph n) (c : Fin n → Fin L) (hc : balanced c) :
    ((monochromatic G c).card : ℝ) ≤ (n : ℝ) ^ 2 / (2 * (L : ℝ)) := by
  classical
  let M : SimpleGraph (Fin n) :=
    { Adj := fun x y => G.Adj x y ∧ c x = c y
      symm := ⟨fun x y h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun x h => G.irrefl h.1⟩ }
  have hsub : monochromatic G c ⊆ M.edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      rw [mem_mono] at he
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact he
  have h1 : ((monochromatic G c).card : ℝ) ≤ M.edgeFinset.card := by
    exact_mod_cast Finset.card_le_card hsub
  have h2 : (2 * M.edgeFinset.card : ℝ) = ∑ x, (M.degree x : ℝ) := by
    have := M.sum_degrees_eq_twice_card_edges
    exact_mod_cast this.symm
  have h3 : ∀ x, (M.degree x : ℝ) ≤ (n : ℝ) / L := by
    intro x
    have hd : M.degree x ≤ (Finset.univ.filter (fun y => c y = c x)).card - 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have : M.neighborFinset x ⊆ (Finset.univ.filter (fun y => c y = c x)).erase x := by
        intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        rw [Finset.mem_erase, Finset.mem_filter]
        exact ⟨(M.ne_of_adj hy).symm, Finset.mem_univ _, hy.2.symm⟩
      have := Finset.card_le_card this
      rw [Finset.card_erase_of_mem (by simp)] at this
      exact this
    have hpos : 1 ≤ (Finset.univ.filter (fun y => c y = c x)).card :=
      Finset.card_pos.2 ⟨x, by simp⟩
    have : (M.degree x : ℝ) ≤ ((Finset.univ.filter (fun y => c y = c x)).card : ℝ) - 1 := by
      have := Nat.cast_le (α := ℝ) |>.2 hd
      rw [Nat.cast_sub hpos] at this; simpa using this
    linarith [class_bound hL c hc (c x)]
  have h4 : ∑ x, (M.degree x : ℝ) ≤ n * ((n : ℝ) / L) := by
    have := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset (Fin n))) => h3 x)
    simpa using this
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  rw [le_div_iff₀ (by positivity)]
  have : (n : ℝ) * ((n : ℝ) / L) * L = n ^ 2 := by field_simp
  nlinarith

theorem part_ii {n L : ℕ} (hL : 1 ≤ L) (G : Graph n) (c : Fin n → Fin L) (x y z : Fin n)
    (hxy : (edgeGraph (coloredEdges G c)).Adj x y)
    (hyz : (edgeGraph (coloredEdges G c)).Adj y z)
    (hzx : (edgeGraph (coloredEdges G c)).Adj z x) :
    blockIndex (c x) (c y) ≠ blockIndex (c y) (c z) ∧
      blockIndex (c y) (c z) ≠ blockIndex (c z) (c x) ∧
      blockIndex (c z) (c x) ≠ blockIndex (c x) (c y) := by
  have : NeZero L := ⟨by omega⟩
  rw [edgeGraph_adj, mem_colored] at hxy hyz hzx
  unfold blockIndex
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · apply hzx.1.2
    rw [add_comm (c y) (c z)] at h
    exact (add_right_cancel h).symm
  · apply hxy.1.2
    rw [add_comm (c z) (c x)] at h
    exact (add_right_cancel h).symm
  · apply hyz.1.2
    rw [add_comm (c x) (c y)] at h
    exact (add_right_cancel h).symm

theorem triangles_mono {n : ℕ} (F F' : EdgeSet n) (h : F ⊆ F') :
    triangles (edgeGraph F) ≤ triangles (edgeGraph F') := by
  classical
  unfold triangles
  have hle : edgeGraph F ≤ edgeGraph F' := by
    intro x y hxy
    rw [edgeGraph_adj] at hxy ⊢
    exact ⟨h hxy.1, hxy.2⟩
  convert Finset.card_le_card (SimpleGraph.cliqueFinset_mono (n := 3) (h := hle))

theorem part_iii {n L : ℕ} (G : Graph n) (lam : ℝ) (hlam : 0 ≤ lam) (c : Fin n → Fin L)
    (D : EdgeSet n) :
    score G lam (D ∪ monochromatic G c) ≤ score G lam D + edgeDensity (monochromatic G c) := by
  unfold score edgeDensity triangleDensity
  have h1 : ((D ∪ monochromatic G c).card : ℝ) ≤ D.card + (monochromatic G c).card := by
    exact_mod_cast Finset.card_union_le _ _
  have h2 : (triangles (edgeGraph (edges G \ (D ∪ monochromatic G c))) : ℝ) ≤
      triangles (edgeGraph (edges G \ D)) := by
    exact_mod_cast triangles_mono _ _ (Finset.sdiff_subset_sdiff (le_refl _)
      Finset.subset_union_left)
  have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  have hn3 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
  have h1' : ((D ∪ monochromatic G c).card : ℝ) / (n : ℝ) ^ 2 ≤
      (D.card : ℝ) / (n : ℝ) ^ 2 + ((monochromatic G c).card : ℝ) / (n : ℝ) ^ 2 := by
    rw [← add_div]; exact div_le_div_of_nonneg_right h1 hn2
  have h2' : lam * ((triangles (edgeGraph (edges G \ (D ∪ monochromatic G c))) : ℝ) / (n:ℝ)^3) ≤
      lam * ((triangles (edgeGraph (edges G \ D)) : ℝ) / (n : ℝ) ^ 3) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hn3) hlam
  linarith

end FB

namespace FBT

theorem fiber6 {V : Type} [Fintype V] [DecidableEq V] (A : SimpleGraph V) [DecidableRel A.Adj]
    (a b c : V) (hab : A.Adj a b) (hac : A.Adj a c) (hbc : A.Adj b c) :
    ((Finset.univ.filter (fun p : V × V × V => A.Adj p.1 p.2.1 ∧ A.Adj p.2.1 p.2.2 ∧ A.Adj p.2.2 p.1)).filter
      (fun p => ({p.1, p.2.1, p.2.2} : Finset V) = {a, b, c})).card = 6 := by
  have h1 := A.ne_of_adj hab
  have h2 := A.ne_of_adj hac
  have h3 := A.ne_of_adj hbc
  have hE : ((Finset.univ.filter (fun p : V × V × V => A.Adj p.1 p.2.1 ∧ A.Adj p.2.1 p.2.2 ∧ A.Adj p.2.2 p.1)).filter
      (fun p => ({p.1, p.2.1, p.2.2} : Finset V) = {a, b, c})) =
      {(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)} := by
    ext ⟨x, y, z⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hxy, hyz, hzx⟩, hs⟩
      have hx : x ∈ ({a, b, c} : Finset V) := hs ▸ (by simp)
      have hy : y ∈ ({a, b, c} : Finset V) := hs ▸ (by simp)
      have hz : z ∈ ({a, b, c} : Finset V) := hs ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
      have := A.ne_of_adj hxy
      have := A.ne_of_adj hyz
      have := A.ne_of_adj hzx
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl <;> simp_all
    · have hba := hab.symm
      have hca := hac.symm
      have hcb := hbc.symm
      rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
        refine ⟨by simp_all, ?_⟩ <;> ext w <;> simp <;> tauto
  rw [hE]
  have h1' := h1.symm
  have h2' := h2.symm
  have h3' := h3.symm
  simp [Finset.card_insert_of_notMem, h1, h2, h3, h1', h2', h3']

theorem tri6_gen {V : Type} [Fintype V] [DecidableEq V] (A : SimpleGraph V) [DecidableRel A.Adj] :
    6 * (A.cliqueFinset 3).card =
      (Finset.univ.filter (fun p : V × V × V => A.Adj p.1 p.2.1 ∧ A.Adj p.2.1 p.2.2 ∧ A.Adj p.2.2 p.1)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : V × V × V => ({p.1, p.2.1, p.2.2} : Finset V))
    (t := A.cliqueFinset 3)]
  · rw [Finset.sum_const_nat (m := 6), mul_comm]
    intro s hs
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hs
    exact fiber6 A a b c hab hac hbc
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp
    rw [Finset.mem_coe, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
    exact ⟨hp.1, hp.2.2.symm, hp.2.1⟩

end FBT

namespace FB

open TriFreeEst247.Main

noncomputable def ind {n : ℕ} (X : EdgeSet n) (x y : Fin n) : ℝ := by
  classical exact if s(x, y) ∈ X then 1 else 0

theorem ind_of_mem {n : ℕ} {X : EdgeSet n} {x y : Fin n} (h : s(x, y) ∈ X) : ind X x y = 1 := by
  unfold ind; simp [h]

theorem ind_of_not_mem {n : ℕ} {X : EdgeSet n} {x y : Fin n} (h : s(x, y) ∉ X) :
    ind X x y = 0 := by
  unfold ind; simp [h]

theorem ind_comm {n : ℕ} (X : EdgeSet n) (x y : Fin n) : ind X x y = ind X y x := by
  unfold ind; rw [Sym2.eq_swap]

theorem ind_01 {n : ℕ} (X : EdgeSet n) (x y : Fin n) : ind X x y = 0 ∨ ind X x y = 1 := by
  by_cases h : s(x, y) ∈ X
  · exact Or.inr (ind_of_mem h)
  · exact Or.inl (ind_of_not_mem h)

theorem ind_nonneg {n : ℕ} (X : EdgeSet n) (x y : Fin n) : 0 ≤ ind X x y := by
  rcases ind_01 X x y with h | h <;> rw [h] <;> norm_num

theorem ind_le_one {n : ℕ} (X : EdgeSet n) (x y : Fin n) : ind X x y ≤ 1 := by
  rcases ind_01 X x y with h | h <;> rw [h] <;> norm_num

theorem ind_adj {n : ℕ} (G : Graph n) (X : EdgeSet n) (hX : X ⊆ edges G) (x y : Fin n)
    [Decidable ((edgeGraph X).Adj x y)] :
    ind X x y = if (edgeGraph X).Adj x y then 1 else 0 := by
  by_cases h : s(x, y) ∈ X
  · rw [ind_of_mem h, if_pos]
    rw [edgeGraph_adj]
    exact ⟨h, by rintro rfl; exact diag_not_mem G X hX x h⟩
  · rw [ind_of_not_mem h, if_neg]
    rw [edgeGraph_adj]; tauto

theorem card2 {n : ℕ} (G : Graph n) (X : EdgeSet n) (hX : X ⊆ edges G) :
    2 * (X.card : ℝ) = ∑ x, ∑ y, ind X x y := by
  classical
  have hdeg : ∀ x, ∑ y, ind X x y = ((edgeGraph X).degree x : ℝ) := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
      Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [ind_adj G X hX]
  simp_rw [hdeg]
  have h := (edgeGraph X).sum_degrees_eq_twice_card_edges
  have hE : (edgeGraph X).edgeFinset = X := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, edgeGraph_adj]
      constructor
      · exact fun h => h.1
      · intro h; exact ⟨h, by rintro rfl; exact diag_not_mem G X hX x h⟩
  rw [hE] at h
  exact_mod_cast h.symm

theorem tri6 {n : ℕ} (G : Graph n) (X : EdgeSet n) (hX : X ⊆ edges G) :
    6 * (triangles (edgeGraph X) : ℝ) = ∑ x, ∑ y, ∑ z, ind X x y * ind X y z * ind X z x := by
  classical
  have h := FBT.tri6_gen (edgeGraph X)
  have ht : triangles (edgeGraph X) = ((edgeGraph X).cliqueFinset 3).card := by
    unfold triangles; convert rfl
  rw [ht]
  have h' : (6 : ℝ) * ((edgeGraph X).cliqueFinset 3).card =
      ((Finset.univ.filter (fun p : Fin n × Fin n × Fin n => (edgeGraph X).Adj p.1 p.2.1 ∧
        (edgeGraph X).Adj p.2.1 p.2.2 ∧ (edgeGraph X).Adj p.2.2 p.1)).card : ℝ) := by
    exact_mod_cast h
  rw [h', Finset.card_filter]
  push_cast
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ =>
    Finset.sum_congr rfl (fun z _ => ?_)))
  rw [ind_adj G X hX x y, ind_adj G X hX y z, ind_adj G X hX z x]
  by_cases h1 : (edgeGraph X).Adj x y <;> by_cases h2 : (edgeGraph X).Adj y z <;>
    by_cases h3 : (edgeGraph X).Adj z x <;> simp [h1, h2, h3]

theorem score_compl {n : ℕ} (G : Graph n) (lam : ℝ) (X : EdgeSet n) (hX : X ⊆ edges G) :
    score G lam (edges G \ X) = (((edges G).card : ℝ) - X.card) / (n : ℝ) ^ 2 +
      lam * ((triangles (edgeGraph X) : ℝ) / (n : ℝ) ^ 3) := by
  unfold score edgeDensity triangleDensity
  rw [Finset.sdiff_sdiff_eq_self hX, Finset.card_sdiff_of_subset hX,
    Nat.cast_sub (Finset.card_le_card hX)]

theorem sampledDensity_comm {n t : ℕ} (H : EdgeSet n) (u : Fin t → Fin n) (x y : Fin n) :
    sampledDensity H u x y = sampledDensity H u y x := by
  unfold sampledDensity
  congr 1
  refine Finset.sum_congr rfl (fun q _ => ?_)
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; tauto)

theorem mem_update {n L t : ℕ} (G : Graph n) (lam : ℝ) (c : Fin n → Fin L) (i : Fin L)
    (H : EdgeSet n) (u : Fin t → Fin n) (x y : Fin n) :
    s(x, y) ∈ update G lam c i H u ↔ (s(x, y) ∈ H ∧ s(x, y) ∉ edgeBlock G c i) ∨
      (s(x, y) ∈ edgeBlock G c i ∧ lam * sampledDensity H u x y ≤ 1) := by
  unfold update
  rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
    sym2_exists_iff (fun a b => lam * sampledDensity H u a b ≤ 1)
      (fun a b => by rw [sampledDensity_comm]) x y]

theorem two_S {n L : ℕ} (G : Graph n) (c : Fin n → Fin L) (i : Fin L) (X : EdgeSet n)
    (hX : X ⊆ coloredEdges G c) (a b d : Fin n) :
    ind (edgeBlock G c i) a b * ind X a b * (ind (edgeBlock G c i) b d * ind X b d) *
      ind X d a = 0 := by
  by_cases h1 : s(a, b) ∈ edgeBlock G c i
  swap; · rw [ind_of_not_mem h1]; ring
  by_cases h2 : s(b, d) ∈ edgeBlock G c i
  swap; · rw [ind_of_not_mem h2]; ring
  by_cases h3 : s(a, b) ∈ X
  swap; · rw [ind_of_not_mem h3]; ring
  by_cases h4 : s(b, d) ∈ X
  swap; · rw [ind_of_not_mem h4]; ring
  by_cases h5 : s(d, a) ∈ X
  swap; · rw [ind_of_not_mem h5]; ring
  exfalso
  have hadj : ∀ p q : Fin n, s(p, q) ∈ X → (edgeGraph (coloredEdges G c)).Adj p q := by
    intro p q hpq
    have hc := hX hpq
    rw [edgeGraph_adj]
    exact ⟨hc, G.ne_of_adj ((mem_colored G c p q).1 hc).1⟩
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
  have := (part_ii hL G c a b d (hadj _ _ h3) (hadj _ _ h4) (hadj _ _ h5)).1
  rw [(mem_block G c i a b).1 h1 |>.2, (mem_block G c i b d).1 h2 |>.2] at this
  exact this rfl

theorem codeg {n L : ℕ} (G : Graph n) (c : Fin n → Fin L) (i : Fin L) (H : EdgeSet n)
    (hH : H ⊆ coloredEdges G c) (x y : Fin n) (hxy : s(x, y) ∈ edgeBlock G c i) :
    ∑ z, (ind H y z * (1 - ind (edgeBlock G c i) y z)) *
        (ind H z x * (1 - ind (edgeBlock G c i) z x)) =
      ∑ z, ind H y z * ind H z x := by
  refine Finset.sum_congr rfl (fun z _ => ?_)
  by_cases hyz : s(y, z) ∈ H
  swap; · rw [ind_of_not_mem hyz]; ring
  by_cases hzx : s(z, x) ∈ H
  swap; · rw [ind_of_not_mem hzx]; ring
  have hcol : ∀ p q : Fin n, s(p, q) ∈ coloredEdges G c →
      (edgeGraph (coloredEdges G c)).Adj p q := by
    intro p q hc
    rw [edgeGraph_adj]
    exact ⟨hc, G.ne_of_adj ((mem_colored G c p q).1 hc).1⟩
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
  have hp := part_ii hL G c x y z (hcol _ _ (block_sub G c i hxy)) (hcol _ _ (hH hyz))
    (hcol _ _ (hH hzx))
  have hbxy := ((mem_block G c i x y).1 hxy).2
  have n1 : s(y, z) ∉ edgeBlock G c i := by
    intro h; exact hp.1 (hbxy.trans ((mem_block G c i y z).1 h).2.symm)
  have n2 : s(z, x) ∉ edgeBlock G c i := by
    intro h; exact hp.2.2 (((mem_block G c i z x).1 h).2.trans hbxy.symm)
  rw [ind_of_not_mem n1, ind_of_not_mem n2]; ring

theorem cyc {n : ℕ} (f : Fin n → Fin n → Fin n → ℝ) :
    ∑ x, ∑ y, ∑ z, f y z x = ∑ x, ∑ y, ∑ z, f x y z := by
  calc ∑ x, ∑ y, ∑ z, f y z x = ∑ y, ∑ x, ∑ z, f y z x := Finset.sum_comm
    _ = ∑ y, ∑ z, ∑ x, f y z x := Finset.sum_congr rfl (fun y _ => Finset.sum_comm)

theorem split_tri {n L : ℕ} (G : Graph n) (c : Fin n → Fin L) (i : Fin L) (H X : EdgeSet n)
    (hH : H ⊆ coloredEdges G c) (hX : X ⊆ coloredEdges G c)
    (hag : ∀ a b, ind X a b * (1 - ind (edgeBlock G c i) a b) =
      ind H a b * (1 - ind (edgeBlock G c i) a b)) :
    6 * (triangles (edgeGraph X) : ℝ) =
      (∑ x, ∑ y, ∑ z, (ind H x y * (1 - ind (edgeBlock G c i) x y)) *
        (ind H y z * (1 - ind (edgeBlock G c i) y z)) *
        (ind H z x * (1 - ind (edgeBlock G c i) z x))) +
      3 * ∑ x, ∑ y, (ind (edgeBlock G c i) x y * ind X x y) *
        ∑ z, ind H y z * ind H z x := by
  set B := edgeBlock G c i with hB
  set k : Fin n → Fin n → ℝ := fun a b => ind H a b * (1 - ind B a b) with hk
  set s : Fin n → Fin n → ℝ := fun a b => ind B a b * ind X a b with hs
  have hXe : X ⊆ edges G := hX.trans (colored_sub G c)
  rw [tri6 G X hXe]
  have hpt : ∀ x y z, ind X x y * ind X y z * ind X z x =
      k x y * k y z * k z x + s x y * k y z * k z x + s y z * k z x * k x y +
        s z x * k x y * k y z := by
    intro x y z
    have h12 := two_S G c i X hX x y z
    have h13 := two_S G c i X hX z x y
    have h23 := two_S G c i X hX y z x
    simp only [hk, hs, ← hag]
    linear_combination h12 + h13 + h23 - 2 * ind B z x * h12
  simp only [hpt, Finset.sum_add_distrib]
  have c1 : ∑ x, ∑ y, ∑ z, s y z * k z x * k x y = ∑ x, ∑ y, ∑ z, s x y * k y z * k z x :=
    cyc (fun a b d => s a b * k b d * k d a)
  have c2 : ∑ x, ∑ y, ∑ z, s z x * k x y * k y z = ∑ x, ∑ y, ∑ z, s x y * k y z * k z x := by
    rw [← c1]; exact cyc (fun a b d => s b d * k d a * k a b)
  rw [c1, c2]
  have hcd : ∀ x y, ∑ z, s x y * k y z * k z x = s x y * ∑ z, ind H y z * ind H z x := by
    intro x y
    by_cases hxy : s(x, y) ∈ B
    · rw [← codeg G c i H hH x y hxy, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      simp only [hk]; ring
    · simp only [hs, ind_of_not_mem hxy, zero_mul, Finset.sum_const_zero]
  simp only [hcd]
  ring

theorem split_card {n L : ℕ} (G : Graph n) (c : Fin n → Fin L) (i : Fin L) (H X : EdgeSet n)
    (hX : X ⊆ coloredEdges G c)
    (hag : ∀ a b, ind X a b * (1 - ind (edgeBlock G c i) a b) =
      ind H a b * (1 - ind (edgeBlock G c i) a b)) :
    2 * (X.card : ℝ) = (∑ x, ∑ y, ind H x y * (1 - ind (edgeBlock G c i) x y)) +
      ∑ x, ∑ y, ind (edgeBlock G c i) x y * ind X x y := by
  rw [card2 G X (hX.trans (colored_sub G c))]
  simp only [← Finset.sum_add_distrib, ← hag]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  ring

theorem sum_pi_two {R : Type} [Fintype R] (T : ℕ) (i j : Fin T) (g h : R → ℝ) :
    ∑ ω : Fin T → R, g (ω i) * h (ω j) =
      ∏ k : Fin T, ∑ r : R, (if k = i then g r else 1) * (if k = j then h r else 1) := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_ite_eq']; simp
  · rw [Finset.prod_ite_eq']; simp

theorem sum_pi_offdiag {R : Type} [Fintype R] (T : ℕ) (i j : Fin T) (hij : i ≠ j)
    (g : R → ℝ) (hg : ∑ r, g r = 0) :
    ∑ ω : Fin T → R, g (ω i) * g (ω j) = 0 := by
  rw [sum_pi_two]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [hij, hg]

theorem sum_pi_diag {R : Type} [Fintype R] (T : ℕ) (i : Fin T) (g : R → ℝ) :
    ∑ ω : Fin T → R, g (ω i) * g (ω i) =
      (∑ r, g r * g r) * (Fintype.card R : ℝ) ^ (T - 1) := by
  rw [sum_pi_two, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [if_true]
  congr 1
  rw [Finset.prod_congr rfl (g := fun _ => (Fintype.card R : ℝ))]
  · rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
  · intro k hk
    have : k ≠ i := Finset.ne_of_mem_erase hk
    simp [this]

theorem variance {n t : ℕ} (hn : 0 < n) (ht : 0 < t) (Y : Fin n → ℝ)
    (hY : ∀ z, 0 ≤ Y z ∧ Y z ≤ 1) :
    ∑ u : Fin t → Fin n, ((∑ q, Y (u q)) / t - (∑ z, Y z) / n) ^ 2 ≤ (n : ℝ) ^ t / (4 * t) := by
  set μ := (∑ z, Y z) / n with hμ
  set c : ℝ := (n : ℝ) with hc
  have hcpos : 0 < c := by rw [hc]; exact_mod_cast hn
  have hTpos : (0:ℝ) < t := by exact_mod_cast ht
  let g : Fin n → ℝ := fun r => Y r - μ
  have hg0 : ∑ r, g r = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [hμ]; field_simp; ring
  have hsumY : ∑ r, Y r = c * μ := by rw [hμ, hc]; field_simp
  have hV : ∑ r, g r * g r ≤ c / 4 := by
    have h1 : ∀ r, g r * g r ≤ Y r * (1 - 2 * μ) + μ ^ 2 := by
      intro r; simp only [g]; nlinarith [hY r]
    calc ∑ r, g r * g r ≤ ∑ r, (Y r * (1 - 2 * μ) + μ ^ 2) :=
          Finset.sum_le_sum (fun r _ => h1 r)
      _ = c * μ * (1 - 2 * μ) + c * μ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hsumY]
      _ ≤ c / 4 := by nlinarith [sq_nonneg (μ - 1/2)]
  let D : (Fin t → Fin n) → ℝ := fun ω => ∑ i, g (ω i)
  have hD : ∀ ω : Fin t → Fin n, (∑ i, Y (ω i)) / t - μ = D ω / t := by
    intro ω; simp only [D, g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hD2 : ∑ ω : Fin t → Fin n, D ω ^ 2 = (t:ℝ) * (∑ r, g r * g r) * c ^ (t - 1) := by
    have : ∀ ω : Fin t → Fin n, D ω ^ 2 = ∑ i, ∑ j, g (ω i) * g (ω j) := by
      intro ω; simp only [D]; rw [sq, Finset.sum_mul_sum]
    simp only [this]
    rw [Finset.sum_comm]
    have h2 : ∀ i : Fin t, ∑ ω : Fin t → Fin n, ∑ j, g (ω i) * g (ω j) =
        (∑ r, g r * g r) * c ^ (t - 1) := by
      intro i
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sum_pi_diag]
      rw [Finset.sum_eq_zero (fun j hj =>
        sum_pi_offdiag t i j (Ne.symm (Finset.ne_of_mem_erase hj)) g hg0)]
      simp [hc]
    simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp only [hD, div_pow]
  rw [← Finset.sum_div, hD2]
  have hcT : c ^ t = c * c ^ (t - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hcT]
  have hp : 0 < c ^ (t - 1) := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : (t:ℝ) * (∑ r, g r * g r) * c ^ (t - 1) * (4 * t) ≤
      (t:ℝ) * (c / 4) * c ^ (t - 1) * (4 * t) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hp.le
    exact mul_le_mul_of_nonneg_left hV hTpos.le
  nlinarith [key]

theorem pointwise_excess (lam p ph h : ℝ) (hlam : 0 ≤ lam) (hh : 0 ≤ h ∧ h ≤ 1) :
    ((if lam * ph ≤ 1 then (1:ℝ) else 0) - h) * (lam * p - 1) ≤
      |lam * p - 1| * (if |lam * p - 1| ≤ lam * |ph - p| then (1:ℝ) else 0) := by
  split_ifs with h1 h2 h2
  · nlinarith [abs_nonneg (lam * p - 1), le_abs_self (lam * p - 1), neg_abs_le (lam * p - 1)]
  ·
    have : lam * p - 1 ≤ 0 := by
      by_contra hc
      push Not at hc
      apply h2
      rw [abs_of_pos hc]
      have : lam * (p - ph) ≤ lam * |ph - p| := by
        apply mul_le_mul_of_nonneg_left _ hlam
        rw [abs_sub_comm]; exact le_abs_self _
      linarith
    nlinarith
  · nlinarith [abs_nonneg (lam * p - 1), le_abs_self (lam * p - 1), neg_abs_le (lam * p - 1)]
  · have : 0 ≤ lam * p - 1 := by
      by_contra hc
      push Not at hc
      apply h2
      rw [abs_of_neg hc]
      have : lam * (ph - p) ≤ lam * |ph - p| := by
        apply mul_le_mul_of_nonneg_left _ hlam
        exact le_abs_self _
      push Not at h1
      linarith
    nlinarith

theorem pp {n t : ℕ} (hn : 0 < n) (ht : 0 < t) (Y : Fin n → ℝ) (hY : ∀ z, 0 ≤ Y z ∧ Y z ≤ 1)
    (h lam : ℝ) (hh : 0 ≤ h ∧ h ≤ 1) (hlam : 0 ≤ lam) :
    ∑ u : Fin t → Fin n, ((if lam * ((∑ q, Y (u q)) / t) ≤ 1 then (1:ℝ) else 0) - h) *
        (lam * ((∑ z, Y z) / n) - 1) ≤ (n : ℝ) ^ t * (lam / (2 * Real.sqrt t)) := by
  set p := (∑ z, Y z) / n with hp
  set a := |lam * p - 1| with ha
  set ev : (Fin t → Fin n) → ℝ := fun u =>
    if a ≤ lam * |(∑ q, Y (u q)) / t - p| then (1:ℝ) else 0 with hev
  have hev01 : ∀ u, 0 ≤ ev u ∧ ev u ≤ 1 := by
    intro u; simp only [hev]; split_ifs <;> norm_num
  have h1 : ∑ u : Fin t → Fin n, ((if lam * ((∑ q, Y (u q)) / t) ≤ 1 then (1:ℝ) else 0) - h) *
        (lam * p - 1) ≤ ∑ u, a * ev u :=
    Finset.sum_le_sum (fun u _ => pointwise_excess lam p _ h hlam hh)
  set S := ∑ u : Fin t → Fin n, a * ev u with hS
  have hN : (Fintype.card (Fin t → Fin n) : ℝ) = (n : ℝ) ^ t := by simp
  have ha0 : 0 ≤ a := abs_nonneg _
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun u _ => mul_nonneg ha0 (hev01 u).1)
  have hS1 : S ≤ (n : ℝ) ^ t * a := by
    have : S ≤ ∑ _u : Fin t → Fin n, a :=
      Finset.sum_le_sum (fun u _ => by nlinarith [hev01 u])
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hN] at this
    exact this
  have hS2 : a * S ≤ lam ^ 2 * ((n : ℝ) ^ t / (4 * t)) := by
    have hpt : ∀ u : Fin t → Fin n, a * (a * ev u) ≤
        lam ^ 2 * ((∑ q, Y (u q)) / t - p) ^ 2 := by
      intro u
      simp only [hev]
      split_ifs with hc
      · have h0 : 0 ≤ lam * |(∑ q, Y (u q)) / t - p| := by positivity
        have : a ^ 2 ≤ (lam * |(∑ q, Y (u q)) / t - p|) ^ 2 := pow_le_pow_left₀ ha0 hc 2
        have e : (lam * |(∑ q, Y (u q)) / t - p|) ^ 2 = lam ^ 2 * ((∑ q, Y (u q)) / t - p) ^ 2 := by
          rw [mul_pow, sq_abs]
        nlinarith
      · simp only [mul_zero]; positivity
    calc a * S = ∑ u, a * (a * ev u) := by rw [hS, Finset.mul_sum]
      _ ≤ ∑ u : Fin t → Fin n, lam ^ 2 * ((∑ q, Y (u q)) / t - p) ^ 2 :=
          Finset.sum_le_sum (fun u _ => hpt u)
      _ = lam ^ 2 * ∑ u : Fin t → Fin n, ((∑ q, Y (u q)) / t - p) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ lam ^ 2 * ((n : ℝ) ^ t / (4 * t)) :=
          mul_le_mul_of_nonneg_left (variance hn ht Y hY) (sq_nonneg _)
  have hsq : S ^ 2 ≤ ((n : ℝ) ^ t * (lam / (2 * Real.sqrt t))) ^ 2 := by
    have hTpos : (0:ℝ) < t := by exact_mod_cast ht
    have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt hTpos.le
    have hnt : (0:ℝ) < (n:ℝ) ^ t := by positivity
    have e : ((n : ℝ) ^ t * (lam / (2 * Real.sqrt t))) ^ 2 =
        (n : ℝ) ^ t * (lam ^ 2 * ((n : ℝ) ^ t / (4 * t))) := by
      rw [mul_pow, div_pow, mul_pow, hst]; field_simp; ring
    rw [e]
    calc S ^ 2 = S * S := sq S
      _ ≤ ((n : ℝ) ^ t * a) * S := mul_le_mul_of_nonneg_right hS1 hS0
      _ = (n : ℝ) ^ t * (a * S) := by ring
      _ ≤ (n : ℝ) ^ t * (lam ^ 2 * ((n : ℝ) ^ t / (4 * t))) :=
          mul_le_mul_of_nonneg_left hS2 hnt.le
  have hM : 0 ≤ (n : ℝ) ^ t * (lam / (2 * Real.sqrt t)) := by positivity
  calc _ ≤ S := h1
    _ ≤ (n : ℝ) ^ t * (lam / (2 * Real.sqrt t)) := by nlinarith [hsq, hS0, hM]

end FB

namespace FB

open TriFreeEst247.Main

theorem update_sub {n L t : ℕ} (G : Graph n) (lam : ℝ) (c : Fin n → Fin L) (i : Fin L)
    (H : EdgeSet n) (hH : H ⊆ coloredEdges G c) (u : Fin t → Fin n) :
    update G lam c i H u ⊆ coloredEdges G c := by
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    rw [mem_update] at he
    rcases he with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hH h1
    · exact block_sub G c i h1

theorem update_agree {n L t : ℕ} (G : Graph n) (lam : ℝ) (c : Fin n → Fin L) (i : Fin L)
    (H : EdgeSet n) (u : Fin t → Fin n) (a b : Fin n) :
    ind (update G lam c i H u) a b * (1 - ind (edgeBlock G c i) a b) =
      ind H a b * (1 - ind (edgeBlock G c i) a b) := by
  by_cases hb : s(a, b) ∈ edgeBlock G c i
  · rw [ind_of_mem hb]; ring
  · have hiff : s(a, b) ∈ update G lam c i H u ↔ s(a, b) ∈ H := by
      rw [mem_update]; tauto
    by_cases hH' : s(a, b) ∈ H
    · rw [ind_of_mem hH', ind_of_mem (hiff.2 hH')]
    · rw [ind_of_not_mem hH', ind_of_not_mem (fun h => hH' (hiff.1 h))]

theorem update_s {n L t : ℕ} (G : Graph n) (lam : ℝ) (c : Fin n → Fin L) (i : Fin L)
    (H : EdgeSet n) (u : Fin t → Fin n) (a b : Fin n) :
    ind (edgeBlock G c i) a b * ind (update G lam c i H u) a b =
      ind (edgeBlock G c i) a b * (if lam * sampledDensity H u a b ≤ 1 then (1:ℝ) else 0) := by
  by_cases hb : s(a, b) ∈ edgeBlock G c i
  · rw [ind_of_mem hb]
    by_cases hk : lam * sampledDensity H u a b ≤ 1
    · rw [ind_of_mem ((mem_update G lam c i H u a b).2 (Or.inr ⟨hb, hk⟩)), if_pos hk]
    · rw [ind_of_not_mem (by rw [mem_update]; tauto), if_neg hk]
  · rw [ind_of_not_mem hb]; ring

theorem diff_formula {n L t : ℕ} (hn : 0 < n) (G : Graph n) (lam : ℝ) (c : Fin n → Fin L)
    (i : Fin L) (H : EdgeSet n) (hH : H ⊆ coloredEdges G c) (u : Fin t → Fin n) :
    score G lam (edges G \ update G lam c i H u) - score G lam (edges G \ H) =
      ∑ x, ∑ y, ind (edgeBlock G c i) x y / (2 * (n : ℝ) ^ 2) *
        (((if lam * sampledDensity H u x y ≤ 1 then (1:ℝ) else 0) - ind H x y) *
          (lam * ((∑ z, ind H y z * ind H z x) / n) - 1)) := by
  have hHe : H ⊆ edges G := hH.trans (colored_sub G c)
  have hH'c := update_sub G lam c i H hH u
  have hH'e : update G lam c i H u ⊆ edges G := hH'c.trans (colored_sub G c)
  rw [score_compl G lam _ hH'e, score_compl G lam H hHe]
  have t1 := split_tri G c i H _ hH hH'c (update_agree G lam c i H u)
  have t2 := split_tri G c i H H hH hH (fun a b => rfl)
  have k1 := split_card G c i H _ hH'c (update_agree G lam c i H u)
  have k2 := split_card G c i H H hH (fun a b => rfl)
  simp only [update_s] at t1 k1
  set B := edgeBlock G c i
  set KKK := ∑ x, ∑ y, ∑ z, (ind H x y * (1 - ind B x y)) * (ind H y z * (1 - ind B y z)) *
    (ind H z x * (1 - ind B z x))
  set KS := ∑ x, ∑ y, ind H x y * (1 - ind B x y)
  set C1 := ∑ x, ∑ y, (ind B x y * (if lam * sampledDensity H u x y ≤ 1 then (1:ℝ) else 0)) *
    ∑ z, ind H y z * ind H z x with hC1
  set C2 := ∑ x, ∑ y, (ind B x y * ind H x y) * ∑ z, ind H y z * ind H z x with hC2
  set A1 := ∑ x, ∑ y, ind B x y * (if lam * sampledDensity H u x y ≤ 1 then (1:ℝ) else 0)
    with hA1
  set A2 := ∑ x, ∑ y, ind B x y * ind H x y with hA2
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hR : ∑ x, ∑ y, ind B x y / (2 * (n : ℝ) ^ 2) *
        (((if lam * sampledDensity H u x y ≤ 1 then (1:ℝ) else 0) - ind H x y) *
          (lam * ((∑ z, ind H y z * ind H z x) / n) - 1)) =
      lam / (2 * (n : ℝ) ^ 3) * C1 - lam / (2 * (n : ℝ) ^ 3) * C2 -
        1 / (2 * (n : ℝ) ^ 2) * A1 + 1 / (2 * (n : ℝ) ^ 2) * A2 := by
    rw [hC1, hC2, hA1, hA2]
    have hpt : ∀ x y, ind B x y / (2 * (n : ℝ) ^ 2) *
        (((if lam * sampledDensity H u x y ≤ 1 then (1:ℝ) else 0) - ind H x y) *
          (lam * ((∑ z, ind H y z * ind H z x) / n) - 1)) =
        lam / (2 * (n : ℝ) ^ 3) * ((ind B x y * (if lam * sampledDensity H u x y ≤ 1 then (1:ℝ)
          else 0)) * ∑ z, ind H y z * ind H z x) -
        lam / (2 * (n : ℝ) ^ 3) * ((ind B x y * ind H x y) * ∑ z, ind H y z * ind H z x) -
        1 / (2 * (n : ℝ) ^ 2) * (ind B x y * (if lam * sampledDensity H u x y ≤ 1 then (1:ℝ)
          else 0)) +
        1 / (2 * (n : ℝ) ^ 2) * (ind B x y * ind H x y) := by
      intro x y
      field_simp
      ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hR]
  have e1 : (triangles (edgeGraph (update G lam c i H u)) : ℝ) = (KKK + 3 * C1) / 6 := by
    linarith
  have e2 : (triangles (edgeGraph H) : ℝ) = (KKK + 3 * C2) / 6 := by linarith
  have e3 : ((update G lam c i H u).card : ℝ) = (KS + A1) / 2 := by linarith
  have e4 : (H.card : ℝ) = (KS + A2) / 2 := by linarith
  rw [e1, e2, e3, e4]
  field_simp
  ring

theorem sd_eq {n t : ℕ} (H : EdgeSet n) (u : Fin t → Fin n) (x y : Fin n) :
    sampledDensity H u x y = (∑ q, ind H x (u q) * ind H y (u q)) / t := by
  unfold sampledDensity
  congr 1
  refine Finset.sum_congr rfl (fun q _ => ?_)
  by_cases h1 : s(x, u q) ∈ H <;> by_cases h2 : s(y, u q) ∈ H <;>
    simp [h1, h2, ind_of_mem, ind_of_not_mem]

theorem pair_bound {n t : ℕ} (hn : 0 < n) (ht : 0 < t) (H : EdgeSet n) (lam : ℝ)
    (hlam : 0 ≤ lam) (x y : Fin n) :
    ∑ u : Fin t → Fin n, ((if lam * sampledDensity H u x y ≤ 1 then (1:ℝ) else 0) - ind H x y) *
        (lam * ((∑ z, ind H y z * ind H z x) / n) - 1) ≤
      (n : ℝ) ^ t * (lam / (2 * Real.sqrt t)) := by
  have hY : ∀ z, 0 ≤ ind H x z * ind H y z ∧ ind H x z * ind H y z ≤ 1 := by
    intro z
    refine ⟨mul_nonneg (ind_nonneg _ _ _) (ind_nonneg _ _ _), ?_⟩
    have := ind_le_one H x z; have := ind_le_one H y z
    have := ind_nonneg H x z; have := ind_nonneg H y z
    nlinarith
  have h := pp hn ht (fun z => ind H x z * ind H y z) hY (ind H x y) lam
    ⟨ind_nonneg _ _ _, ind_le_one _ _ _⟩ hlam
  have hcd : ∑ z, ind H y z * ind H z x = ∑ z, ind H x z * ind H y z := by
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [ind_comm H z x]; ring
  simp only [sd_eq, hcd]
  exact h

theorem main38 {n L t : ℕ} (hn : 0 < n) (ht : 0 < t) (G : Graph n) (lam : ℝ) (hlam : 0 ≤ lam)
    (c : Fin n → Fin L) (i : Fin L) (H : EdgeSet n) (hH : H ⊆ coloredEdges G c) :
    (∑ u : Fin t → Fin n,
        (score G lam (edges G \ update G lam c i H u) - score G lam (edges G \ H))) /
      (Fintype.card (Fin t → Fin n) : ℝ) ≤
      lam * ((edgeBlock G c i).card : ℝ) / (2 * (n : ℝ) ^ 2 * Real.sqrt t) := by
  simp only [diff_formula hn G lam c i H hH]
  have hcard : (Fintype.card (Fin t → Fin n) : ℝ) = (n : ℝ) ^ t := by simp
  rw [hcard]
  set M := (n : ℝ) ^ t * (lam / (2 * Real.sqrt t)) with hM
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hnt : (0 : ℝ) < (n : ℝ) ^ t := by positivity
  have hsw : ∑ u : Fin t → Fin n, ∑ x, ∑ y, ind (edgeBlock G c i) x y / (2 * (n : ℝ) ^ 2) *
        (((if lam * sampledDensity H u x y ≤ 1 then (1:ℝ) else 0) - ind H x y) *
          (lam * ((∑ z, ind H y z * ind H z x) / n) - 1)) =
      ∑ x, ∑ y, ind (edgeBlock G c i) x y / (2 * (n : ℝ) ^ 2) *
        ∑ u : Fin t → Fin n, ((if lam * sampledDensity H u x y ≤ 1 then (1:ℝ) else 0) -
          ind H x y) * (lam * ((∑ z, ind H y z * ind H z x) / n) - 1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.mul_sum]
  rw [hsw]
  have hle : ∑ x, ∑ y, ind (edgeBlock G c i) x y / (2 * (n : ℝ) ^ 2) *
        ∑ u : Fin t → Fin n, ((if lam * sampledDensity H u x y ≤ 1 then (1:ℝ) else 0) -
          ind H x y) * (lam * ((∑ z, ind H y z * ind H z x) / n) - 1) ≤
      ∑ x, ∑ y, ind (edgeBlock G c i) x y / (2 * (n : ℝ) ^ 2) * M := by
    refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => ?_))
    apply mul_le_mul_of_nonneg_left (pair_bound hn ht H lam hlam x y)
    exact div_nonneg (ind_nonneg _ _ _) (by positivity)
  have hB := card2 G (edgeBlock G c i) ((block_sub G c i).trans (colored_sub G c))
  have hsum : ∑ x, ∑ y, ind (edgeBlock G c i) x y / (2 * (n : ℝ) ^ 2) * M =
      2 * ((edgeBlock G c i).card : ℝ) / (2 * (n : ℝ) ^ 2) * M := by
    rw [hB]
    simp only [← Finset.sum_mul, ← Finset.sum_div]
  rw [hsum] at hle
  rw [div_le_iff₀ hnt]
  calc _ ≤ 2 * ((edgeBlock G c i).card : ℝ) / (2 * (n : ℝ) ^ 2) * M := hle
    _ = _ := by
      rw [hM]
      have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 (by exact_mod_cast ht)
      field_simp

end FB

open TriFreeEst247.Main in
theorem solution {n : ℕ} (hn : 3 ≤ n) (G : Graph n) (lam η : ℝ)
    (hlam : 0 ≤ lam) (hη : 0 < η ∧ η < 1 / 10)
    (c : Fin n → Fin (colorCount η)) (i : Fin (colorCount η))
    (H : EdgeSet n) (hH : H ⊆ coloredEdges G c) :
    (∑ u : Fin (sampleCount lam η) → Fin n,
        (score G lam (edges G \ update G lam c i H u) - score G lam (edges G \ H))) /
      (Fintype.card (Fin (sampleCount lam η) → Fin n) : ℝ) ≤
      lam * ((edgeBlock G c i).card : ℝ) /
        (2 * (n : ℝ)^2 * Real.sqrt (sampleCount lam η : ℝ)) := by
  have ht : 0 < sampleCount lam η := by
    unfold sampleCount
    apply Nat.ceil_pos.2
    have : 0 < (1 + lam) ^ 2 := by positivity
    have : 0 < η ^ 2 := by nlinarith [hη.1]
    positivity
  exact FB.main38 (by omega) ht G lam hlam c i H hH
