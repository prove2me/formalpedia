-- Prove2me | solution 1 for TwoChoicesSuffice.KOut.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T03:56:47.044059+00:00
-- url     : https://prove2.me/submissions/afcfc316-48d4-43b1-861a-7c4317701da6

import Mathlib
import Definitions.hex_64.hex_d3.Def_TwoChoicesSuffice_KOut_Sampling
import Definitions.hex_4d.hex_63.Def_TwoChoicesSuffice_KOut_Potentials

open scoped Classical

namespace TwoChoicesSuffice.KOut

namespace L2Proof

open SimpleGraph

variable {V : Type*} [Fintype V]

theorem le_sup_verts (w : V → ℕ) (J : SimpleGraph V) (v : V) :
    w v ≤ (compVerts J (J.connectedComponentMk v)).sup w :=
  Finset.le_sup (by simp [compVerts])

theorem sup_le_sum {ι : Type*} (F : Finset ι) (s : ι → ℕ) : F.sup s ≤ ∑ i ∈ F, s i :=
  Finset.sup_le fun _i hi => Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi

theorem two_le_sum {ι : Type*} [DecidableEq ι] (F : Finset ι) (s : ι → ℕ) {a b : ι}
    (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b) : s a + s b ≤ ∑ i ∈ F, s i := by
  rw [← Finset.add_sum_erase F s ha]
  have hb' : b ∈ F.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have := Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) hb'
  omega

theorem max_add_min_le {ι : Type*} [DecidableEq ι] (F : Finset ι) (s : ι → ℕ) {a b : ι}
    (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b) :
    F.sup s + min (s a) (s b) ≤ ∑ i ∈ F, s i := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image F s ⟨a, ha⟩
  have hsup : F.sup s = s m := le_antisymm (Finset.sup_le hmax) (Finset.le_sup hm)
  rw [hsup]
  by_cases hma : m = a
  · subst hma
    have := two_le_sum F s hm hb hab
    omega
  · have := two_le_sum F s hm ha hma
    omega

/-- Adding an edge between two different components lowers the component potential by at
least the smaller endpoint weight. -/
theorem merge (w : V → ℕ) (J J' : SimpleGraph V) (hle : J ≤ J') (u v : V)
    (hadj : J'.Adj u v) (hnr : ¬ J.Reachable u v) :
    compPotential w J' + min (w u) (w v) ≤ compPotential w J := by
  let φ : J.ConnectedComponent → J'.ConnectedComponent :=
    ConnectedComponent.map (Hom.ofLE hle)
  have hφ : ∀ x, φ (J.connectedComponentMk x) = J'.connectedComponentMk x := fun x => rfl
  let s : J.ConnectedComponent → ℕ := fun c => (compVerts J c).sup w
  have key : ∀ c' : J'.ConnectedComponent,
      (compVerts J' c').sup w ≤ (Finset.univ.filter (fun c => φ c = c')).sup s := by
    intro c'
    apply Finset.sup_le
    intro x hx
    simp only [compVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    calc w x ≤ s (J.connectedComponentMk x) := le_sup_verts w J x
      _ ≤ _ := Finset.le_sup (by simp [hφ, hx])
  have total : compPotential w J
      = ∑ c' : J'.ConnectedComponent, ∑ c ∈ Finset.univ.filter (fun c => φ c = c'), s c :=
    (Finset.sum_fiberwise Finset.univ φ s).symm
  set c0 := J'.connectedComponentMk u
  have hu0 : φ (J.connectedComponentMk u) = c0 := hφ u
  have hv0 : φ (J.connectedComponentMk v) = c0 := by
    rw [hφ v]
    exact (ConnectedComponent.sound hadj.reachable).symm
  have hne : J.connectedComponentMk u ≠ J.connectedComponentMk v :=
    fun h => hnr (ConnectedComponent.exact h)
  rw [total]
  unfold compPotential
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0)]
  have h1 := max_add_min_le (Finset.univ.filter (fun c => φ c = c0)) s
    (a := J.connectedComponentMk u) (b := J.connectedComponentMk v)
    (by simp [hu0]) (by simp [hv0]) hne
  have h2 : ∑ c' ∈ Finset.univ.erase c0, (compVerts J' c').sup w
      ≤ ∑ c' ∈ Finset.univ.erase c0, ∑ c ∈ Finset.univ.filter (fun c => φ c = c'), s c :=
    Finset.sum_le_sum fun c' _ => (key c').trans (sup_le_sum _ _)
  have h3 := key c0
  have hmin : min (w u) (w v) ≤ min (s (J.connectedComponentMk u)) (s (J.connectedComponentMk v)) :=
    min_le_min (le_sup_verts w J u) (le_sup_verts w J v)
  omega

theorem main_gen (G H : SimpleGraph V) (B : Finset (Sym2 V)) :
    ∀ J : SimpleGraph V, J ≤ H →
      (∀ e ∈ B, e ∈ H.edgeSet ∧ H.IsBridge e ∧ e ∉ J.edgeSet) →
      ∑ e ∈ B, minDegree G e ≤ degPotential G J := by
  induction B using Finset.induction_on with
  | empty => intros; simp
  | insert e B0 heB ih =>
    induction e using Sym2.ind with
    | h u v =>
    intro J hJH hB
    obtain ⟨hH, hbr, hJ⟩ := hB s(u, v) (Finset.mem_insert_self _ _)
    have hHadj : H.Adj u v := hH
    have huv : u ≠ v := hHadj.ne
    have hJdel : J ≤ H.deleteEdges {s(u, v)} := by
      intro a b hab
      rw [deleteEdges_adj]
      refine ⟨hJH hab, ?_⟩
      intro hm
      rw [Set.mem_singleton_iff] at hm
      apply hJ
      rw [← hm]
      exact hab
    have hnr : ¬ J.Reachable u v := fun h => (isBridge_iff.mp hbr) (h.mono hJdel)
    set J' := J ⊔ SimpleGraph.fromEdgeSet {s(u, v)} with hJ'
    have hJ'H : J' ≤ H := by
      refine sup_le hJH ?_
      intro a b hab
      rw [fromEdgeSet_adj, Set.mem_singleton_iff] at hab
      rw [← mem_edgeSet, hab.1]
      exact hHadj
    have hB0 : ∀ e ∈ B0, e ∈ H.edgeSet ∧ H.IsBridge e ∧ e ∉ J'.edgeSet := by
      intro e he
      obtain ⟨h1, h2, h3⟩ := hB e (Finset.mem_insert_of_mem he)
      refine ⟨h1, h2, ?_⟩
      have hne : e ≠ s(u, v) := fun h => heB (h ▸ he)
      rw [hJ', edgeSet_sup, edgeSet_fromEdgeSet]
      simp [h3, hne]
    have := ih J' hJ'H hB0
    have hadj : J'.Adj u v := by
      rw [hJ', sup_adj]
      right
      simp [huv]
    have hm := merge (fun x => G.degree x) J J' le_sup_left u v hadj hnr
    rw [Finset.sum_insert heB]
    have hmd : minDegree G s(u, v) = min (G.degree u) (G.degree v) := rfl
    unfold degPotential at this ⊢
    omega

theorem lemma_2 {V : Type*} [Fintype V] (G J H : SimpleGraph V) (hJH : J ≤ H) (_hHG : H ≤ G) :
    bridgePotential G J H ≤ degPotential G J := by
  unfold bridgePotential
  apply main_gen G H _ J hJH
  intro e he
  simp only [bridges, Finset.mem_filter, mem_edgeFinset] at he
  exact ⟨he.1.1, he.1.2, fun h => he.2 (by simpa using h)⟩

end L2Proof

end TwoChoicesSuffice.KOut

open TwoChoicesSuffice.KOut in
theorem solution {V : Type*} [Fintype V] (G J H : SimpleGraph V) (hJH : J ≤ H) (hHG : H ≤ G) :
    bridgePotential G J H ≤ degPotential G J :=
  L2Proof.lemma_2 G J H hJH hHG

