-- Prove2me | solution 1 for MSTCuts2027.Parallel.Impl.assign_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:18:51.101088+00:00
-- url     : https://prove2.me/submissions/d4a25ab7-a8e7-47b4-abd1-a3a0a9643ec0

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants
import Theorems.hex_95.hex_8c.Thm_MSTCuts2027_Parallel_Impl_assign_loop_spec

open MSTCuts2027.Parallel MSTCuts2027.Parallel.Impl Prog

private theorem tinj {n : ℕ} {a b c d : Fin n} (h : tableAddr n a b = tableAddr n c d) :
    a = c ∧ b = d := by
  obtain ⟨h1, h2⟩ := tableAddr_inj b.2 d.2 h; exact ⟨Fin.ext h1, Fin.ext h2⟩

private theorem linj {n : ℕ} {a b c d : Fin n} (h : lamAddr n a b = lamAddr n c d) :
    a = c ∧ b = d := by
  obtain ⟨h1, h2⟩ := lamAddr_inj b.2 d.2 h; exact ⟨Fin.ext h1, Fin.ext h2⟩

private theorem table_ne_zero {n : ℕ} (a b : ℕ) : tableAddr n a b ≠ 0 := by
  have := one_le_tableAddr (n := n) a b; omega

private theorem table_ne_ord {n : ℕ} {a b : Fin n} (i : ℕ) : tableAddr n a b ≠ ordAddr n i := by
  have := tableAddr_lt a.2 b.2; have := ordAddr_ge (n := n) i; omega

private theorem table_ne_tree {n : ℕ} {a b : Fin n} (x l j i : ℕ) :
    tableAddr n a b ≠ treeAddr n x l j i := by
  have := tableAddr_lt a.2 b.2; have := treeAddr_ge (n := n) x l j i
  have := table_lt_treeBase (n := n); omega

private theorem table_ne_cut {n : ℕ} {a b : Fin n} (y z w : ℕ) :
    tableAddr n a b ≠ cutAddr n y z + w := by
  have := tableAddr_lt a.2 b.2; have := cutAddr_ge (n := n) y z w
  have := table_lt_treeBase (n := n); have := treeBase_le_cutBase (n := n); omega

/-- The read set of one thread. -/
private def RS (n : ℕ) (x : Fin n) (lb : ℕ) (B : Finset (Fin n)) (ℓ : Loc) : Prop :=
  ℓ ∈ SharedLoc n ∨ ℓ ∈ treeCells n x lb ∨ ℓ ∈ tableCells n {x} B ∨ ℓ ∈ tableCells n B B ∨
    ℓ ∈ lamCells n {x} B ∨ ℓ ∈ lamCells n B B

private theorem assign_disj {n : ℕ} {B : Finset (Fin n)} {lb : ℕ} {x x' : Fin n} (hx : x ∉ B)
    (hx' : x' ∉ B) (hne : x ≠ x') {ℓ : Loc} (h1 : ℓ ∈ assignCells n x B)
    (h2 : ℓ ∈ assignCells n x' B ∨ RS n x' lb B ℓ) : False := by
  obtain ⟨e, he, h | h | h | h⟩ := h1 <;> subst h
  · rcases h2 with ⟨e', he', h | h | h | h⟩ | (h | h | h | h | h | h)
    · exact hne (tinj (Loc.word.inj h)).1
    · exact hx ((tinj (Loc.word.inj h)).1 ▸ he')
    · cases h
    · cases h
    · rcases h with h | ⟨i, -, h⟩
      · exact table_ne_zero _ _ (Loc.word.inj h)
      · exact table_ne_ord _ (Loc.word.inj h)
    · obtain ⟨j, -, i, -, h⟩ := h; exact table_ne_tree _ _ _ _ (Loc.word.inj h)
    · obtain ⟨u, hu, v, -, h⟩ := h
      rw [Finset.mem_singleton] at hu; subst hu; exact hne (tinj (Loc.word.inj h)).1
    · obtain ⟨u, hu, v, -, h⟩ := h; exact hx ((tinj (Loc.word.inj h)).1 ▸ hu)
    · obtain ⟨u, -, v, -, h⟩ := h; cases h
    · obtain ⟨u, -, v, -, h⟩ := h; cases h
  · rcases h2 with ⟨e', he', h | h | h | h⟩ | (h | h | h | h | h | h)
    · exact hx' ((tinj (Loc.word.inj h)).1 ▸ he)
    · exact hne (tinj (Loc.word.inj h)).2
    · cases h
    · cases h
    · rcases h with h | ⟨i, -, h⟩
      · exact table_ne_zero _ _ (Loc.word.inj h)
      · exact table_ne_ord _ (Loc.word.inj h)
    · obtain ⟨j, -, i, -, h⟩ := h; exact table_ne_tree _ _ _ _ (Loc.word.inj h)
    · obtain ⟨u, hu, v, -, h⟩ := h
      rw [Finset.mem_singleton] at hu; subst hu; exact hx' ((tinj (Loc.word.inj h)).1 ▸ he)
    · obtain ⟨u, -, v, hv, h⟩ := h; exact hx ((tinj (Loc.word.inj h)).2 ▸ hv)
    · obtain ⟨u, -, v, -, h⟩ := h; cases h
    · obtain ⟨u, -, v, -, h⟩ := h; cases h
  · rcases h2 with ⟨e', he', h | h | h | h⟩ | (h | h | h | h | h | h)
    · cases h
    · cases h
    · exact hne (linj (Loc.real.inj h)).1
    · exact hx ((linj (Loc.real.inj h)).1 ▸ he')
    · rcases h with h | ⟨i, -, h⟩ <;> cases h
    · obtain ⟨j, -, i, -, h⟩ := h; cases h
    · obtain ⟨u, -, v, -, h⟩ := h; cases h
    · obtain ⟨u, -, v, -, h⟩ := h; cases h
    · obtain ⟨u, hu, v, -, h⟩ := h
      rw [Finset.mem_singleton] at hu; subst hu; exact hne (linj (Loc.real.inj h)).1
    · obtain ⟨u, hu, v, -, h⟩ := h; exact hx ((linj (Loc.real.inj h)).1 ▸ hu)
  · rcases h2 with ⟨e', he', h | h | h | h⟩ | (h | h | h | h | h | h)
    · cases h
    · cases h
    · exact hx' ((linj (Loc.real.inj h)).1 ▸ he)
    · exact hne (linj (Loc.real.inj h)).2
    · rcases h with h | ⟨i, -, h⟩ <;> cases h
    · obtain ⟨j, -, i, -, h⟩ := h; cases h
    · obtain ⟨u, -, v, -, h⟩ := h; cases h
    · obtain ⟨u, -, v, -, h⟩ := h; cases h
    · obtain ⟨u, hu, v, -, h⟩ := h
      rw [Finset.mem_singleton] at hu; subst hu; exact hx' ((linj (Loc.real.inj h)).1 ▸ he)
    · obtain ⟨u, -, v, hv, h⟩ := h; exact hx ((linj (Loc.real.inj h)).2 ▸ hv)

private theorem assign_good_disj {n : ℕ} {B : Finset (Fin n)} {x x' : Fin n} (hx' : x' ∉ B)
    (hne : x' ≠ x) {ℓ : Loc} (h1 : ℓ ∈ assignCells n x' B)
    (h2 : ℓ ∈ goodCells n (insert x B)) : False := by
  have hT : x' ∉ insert x B := by simp [hne, hx']
  obtain ⟨e, he, h | h | h | h⟩ := h1 <;> subst h <;>
    rcases h2 with ((⟨u, hu, v, hv, h⟩ | ⟨u, hu, v, hv, h⟩) | ⟨y, -, z, -, w, -, h⟩)
  · exact hT ((tinj (Loc.word.inj h)).1 ▸ hu)
  · cases h
  · exact table_ne_cut _ _ _ (Loc.word.inj h)
  · exact hT ((tinj (Loc.word.inj h)).2 ▸ hv)
  · cases h
  · exact table_ne_cut _ _ _ (Loc.word.inj h)
  · cases h
  · exact hT ((linj (Loc.real.inj h)).1 ▸ hu)
  · cases h
  · cases h
  · exact hT ((linj (Loc.real.inj h)).2 ▸ hv)
  · cases h

/-- What one thread guarantees. -/
private def QT (n : ℕ) (F : Finset (Fin n) → ℝ) (lb : ℕ) (LB : List (Fin n)) (c : ℕ) (x : Fin n)
    (o : Outcome ℝ) : Prop :=
  (∀ y ∈ LB, GoodEntry F o.store (insert x LB.toFinset) x y) ∧
  (∀ ℓ ∈ o.writes, ℓ ∈ assignCells n x LB.toFinset) ∧
  (∀ ℓ ∈ o.reads, RS n x lb LB.toFinset ℓ) ∧
  o.work ≤ c * LB.length + 1 ∧ o.depth ≤ c * (Nat.clog 2 LB.length + 1) + 1

theorem solution : ∃ c : ℕ, ∀ (n : ℕ) (F : Finset (Fin n) → ℝ) (P : Oracle ℝ n)
    (σ : Store ℝ) (la lb : ℕ) (LA LB : List (Fin n)),
    IsSymmetricCutFunction F →
    IsReady n σ → LB ≠ [] → OrdOK σ la LA → OrdOK σ lb LB → Disjoint LA.toFinset LB.toFinset →
    Good F σ LB.toFinset →
    (∀ x ∈ LA, IsRecursionTree σ.mem x lb LB ∧
      ∀ a : Fin n, σ.mem (treeAddr n x lb (Nat.clog 2 LB.length) 0) = ((a : ℕ) : ℤ) →
        GoodEntry F σ (insert x LB.toFinset) x a) →
    ∃ o, Halts (machine P) algorithms Prog.pAssign
        [(la : ℤ), (LA.length : ℤ), (lb : ℤ), (LB.length : ℤ)] σ o ∧
      (∀ x ∈ LA, ∀ y ∈ LB, GoodEntry F o.store (insert x LB.toFinset) x y) ∧
      (∀ ℓ ∈ o.writes, ∃ x ∈ LA, ℓ ∈ assignCells n x LB.toFinset) ∧
      (∀ ℓ ∈ o.reads, ℓ ∈ SharedLoc n ∨ (∃ x ∈ LA, ℓ ∈ treeCells n x lb) ∨
        ℓ ∈ tableCells n LA.toFinset LB.toFinset ∨ ℓ ∈ tableCells n LB.toFinset LB.toFinset ∨
        ℓ ∈ lamCells n LA.toFinset LB.toFinset ∨ ℓ ∈ lamCells n LB.toFinset LB.toFinset) ∧
      o.work ≤ c * (LA.length * LB.length + 1) ∧ o.depth ≤ c * (Nat.clog 2 LB.length + 1) := by
  obtain ⟨c, hc⟩ := assign_loop_spec
  refine ⟨c + 2, ?_⟩
  intro n F P σ la lb LA LB hF hσ hLB hA hB hdisj hgood htree
  have hW6 : ∀ t, t ≤ 9 * (n + 1) ^ 4 → t ≤ (machine P).wordMax := fun t ht => pow6_bound ht
  have hq : (n+1)^4 = n*n*n*n + 4*(n*n*n) + 6*(n*n) + 4*n + 1 := by ring
  have hW : ∀ t, t ≤ n → t ≤ (machine P).wordMax := fun t ht => hW6 t (by nlinarith [hq])
  have hlaA := hA.2.1
  have hlbB := hB.2.1
  apply spec_of_halts (body := assignBody) rfl
  have hlo : EvalTo (machine P) σ (frame [(la : ℤ), (LA.length : ℤ), (lb : ℤ), (LB.length : ℤ)])
      (0 : Expr) ((0 : ℕ) : ℤ) ∅ := evalTo_natConst 0 (Nat.zero_le _)
  have hhi : EvalTo (machine P) σ (frame [(la : ℤ), (LA.length : ℤ), (lb : ℤ), (LB.length : ℤ)])
      (.var 1) ((LA.length : ℕ) : ℤ) ∅ := evalTo_natVar rfl (hW _ (by omega))
  have hm : (((LA.length : ℕ) : ℤ) - ((0 : ℕ) : ℤ)).toNat = LA.length := by simp
  -- the threads
  have hth : ∀ k, ∃ o, ∀ hk : k < LA.length,
      Runs (machine P) algorithms
        (.call pAssignLoop [.read (eOrd (.var 0 + .var 4)), .var 2, 0, .var 3]) σ
        (Function.update (frame [(la : ℤ), (LA.length : ℤ), (lb : ℤ), (LB.length : ℤ)]) 4
          (((0 : ℕ) : ℤ) + (k : ℤ))) o ∧ QT n F lb LB c LA[k] o := by
    intro k
    by_cases hk : k < LA.length
    swap
    · exact ⟨⟨σ, fun _ => 0, ∅, ∅, 0, 0⟩, fun h => absurd h hk⟩
    set vk := Function.update (frame [(la : ℤ), (LA.length : ℤ), (lb : ℤ), (LB.length : ℤ)]) 4
          (((0 : ℕ) : ℤ) + (k : ℤ)) with hvk
    set x := LA[k] with hx
    have hxA : x ∈ LA := List.getElem_mem hk
    have hxB : x ∉ LB := fun h => Finset.disjoint_left.1 hdisj (List.mem_toFinset.2 hxA)
      (List.mem_toFinset.2 h)
    obtain ⟨htr, hroot⟩ := htree x hxA
    set S : Finset Loc := {Loc.word 0, Loc.word (ordAddr n (la + k))} with hS
    have h0S : Loc.word 0 ∈ S := by simp [hS]
    have e0 : EvalTo (machine P) σ vk (.var 0) (la : ℤ) S :=
      evalTo_natVar (by simp [hvk, Function.update, frame]) (hW _ (by omega))
    have e4 : EvalTo (machine P) σ vk (.var 4) (k : ℤ) S :=
      evalTo_natVar (by simp [hvk]) (hW _ (by omega))
    have eadd := evalTo_natAdd e0 e4 (hW _ (by omega))
    have eord := evalTo_eOrd hσ.1 h0S le_rfl eadd (by omega)
    have hordW : ordAddr n (la + k) ≤ (machine P).wordMax :=
      hW6 _ (by unfold ordAddr; nlinarith [hq])
    have erd := evalTo_natRead eord hordW (by simp [hS]) (hA.2.2 k hk) (hW _ (by omega))
    have e2 : EvalTo (machine P) σ vk (.var 2) (lb : ℤ) S :=
      evalTo_natVar (by simp [hvk, Function.update, frame]) (hW _ (by omega))
    have e3 : EvalTo (machine P) σ vk (.var 3) (LB.length : ℤ) S :=
      evalTo_natVar (by simp [hvk, Function.update, frame]) (hW _ (by omega))
    have ez : EvalTo (machine P) σ vk (0 : Expr) ((0 : ℕ) : ℤ) S := evalTo_natConst 0 (Nat.zero_le _)
    have hargs := evalListTo_cons erd (evalListTo_cons e2 (evalListTo_cons ez
      (evalListTo_cons e3 evalListTo_nil)))
    obtain ⟨o, ho, hpost, hwr, hrd, hwk, hdp⟩ :=
      hc n F P σ x lb LB 0 hF hσ hLB hB.1 hlbB hxB (Nat.zero_le _) htr hgood hroot
    have hspec := spec_call_halts (P := algorithms) (f := pAssignLoop) (Q := QT n F lb LB c x)
      (Q' := fun o' => o' = o) hargs ⟨o, ho, rfl⟩
      (by
        rintro o' rfl r hr
        refine ⟨?_, hwr, ?_, ?_, ?_⟩
        · intro y hy
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
          refine hpost i hi _ ?_
          have hnot : Loc.word (treeAddr n x lb 0 i) ∉ o'.writes := by
            intro h
            obtain ⟨e, -, h | h | h | h⟩ := hwr _ h
            · exact table_ne_tree _ _ _ _ (Loc.word.inj h).symm
            · exact table_ne_tree _ _ _ _ (Loc.word.inj h).symm
            · cases h
            · cases h
          rw [ho.frame_mem hnot]
          exact htr.1 i hi
        · intro ℓ hℓ
          rcases Finset.mem_union.1 hℓ with h | h
          · have := hr h
            simp only [hS, Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr ⟨la + k, by omega, rfl⟩)
          · rcases hrd ℓ h with rfl | h | h | h | h | h
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        · show o'.work + 1 ≤ c * LB.length + 1
          have : o'.work ≤ c * LB.length := hwk
          omega
        · show o'.depth + 1 ≤ c * (Nat.clog 2 LB.length + 1) + 1
          have : o'.depth ≤ c * (Nat.clog 2 LB.length - 0 + 1) := hdp
          simp at this; omega)
    obtain ⟨o2, ho2, hqo⟩ := hspec
    exact ⟨o2, fun _ => ⟨ho2, hqo⟩⟩
  choose g hg using hth
  have hxB : ∀ k (hk : k < LA.length), LA[k] ∉ LB.toFinset := fun k hk h =>
    Finset.disjoint_left.1 hdisj (List.mem_toFinset.2 (List.getElem_mem hk)) h
  have hcomp : ∀ k k', k < LA.length → k' < LA.length → k ≠ k' → Compatible (g k) (g k') := by
    intro k k' hk hk' hne
    have hxx : LA[k] ≠ LA[k'] := fun h => hne ((List.Nodup.getElem_inj_iff hA.1).1 h)
    obtain ⟨-, q1⟩ := hg k hk
    obtain ⟨-, q2⟩ := hg k' hk'
    refine ⟨Finset.disjoint_left.2 fun ℓ h1 h2 => ?_, Finset.disjoint_left.2 fun ℓ h1 h2 => ?_,
      Finset.disjoint_left.2 fun ℓ h1 h2 => ?_⟩
    · exact assign_disj (lb := lb) (hxB k hk) (hxB k' hk') hxx (q1.2.1 ℓ h1) (Or.inl (q2.2.1 ℓ h2))
    · exact assign_disj (lb := lb) (hxB k hk) (hxB k' hk') hxx (q1.2.1 ℓ h1) (Or.inr (q2.2.2.1 ℓ h2))
    · exact assign_disj (lb := lb) (hxB k' hk') (hxB k hk) (Ne.symm hxx) (q2.2.1 ℓ h2)
        (Or.inr (q1.2.2.1 ℓ h1))
  have hpw : ((List.range LA.length).map g).Pairwise Compatible := by
    rw [List.pairwise_map]
    exact (List.nodup_range).imp_of_mem (fun {a b} ha hb hab =>
      hcomp a b (List.mem_range.1 ha) (List.mem_range.1 hb) hab)
  have hmem : ∀ o ∈ (List.range LA.length).map g, ∃ k, ∃ hk : k < LA.length, o = g k := by
    intro o ho
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ho
    exact ⟨k, List.mem_range.1 hk, rfl⟩
  refine spec_parFor hlo hhi g (fun k hk => (hg k (by rw [hm] at hk; exact hk)).1)
    (by rw [hm]; exact hpw) ?_
  intro r hr
  rw [hm]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨hrun, q⟩ := hg k hk
    have hdw := compatible_pairwise_disjoint hpw
    have hgk : g k ∈ (List.range LA.length).map g := List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩
    have hother : ∀ ℓ, ℓ ∈ goodCells n (insert LA[k] LB.toFinset) → ℓ ∉ (g k).writes →
        ∀ o ∈ (List.range LA.length).map g, ℓ ∉ o.writes := by
      intro ℓ hℓ hnw o ho hw
      obtain ⟨k', hk', rfl⟩ := hmem o ho
      by_cases hkk : k' = k
      · subst hkk; exact hnw hw
      · have hxx : LA[k'] ≠ LA[k] := fun h => hkk ((List.Nodup.getElem_inj_iff hA.1).1 h)
        exact assign_good_disj (hxB k' hk') hxx ((hg k' hk').2.2.1 ℓ hw) hℓ
    refine (q.1 y hy).transfer' (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (List.mem_toFinset.2 hy)) (fun a => ⟨fun ha => ?_, fun ha => ?_⟩)
    · by_cases hw : Loc.word a ∈ (g k).writes
      · exact parStore_mem_of a _ σ hdw (g k) hgk hw
      · show (parStore σ _).mem a = _
        rw [parStore_mem_not a _ σ (hother _ ha hw), hrun.frame_mem hw]
    · by_cases hw : Loc.real a ∈ (g k).writes
      · exact parStore_rmem_of a _ σ hdw (g k) hgk hw
      · show (parStore σ _).rmem a = _
        rw [parStore_rmem_not a _ σ (hother _ ha hw), hrun.frame_rmem hw]
  · intro ℓ hℓ
    rcases (mem_foldl_union _ _ _ _).1 hℓ with h | ⟨o, ho, h⟩
    · simp at h
    · obtain ⟨k, hk, rfl⟩ := hmem o ho
      exact ⟨LA[k], List.getElem_mem hk, (hg k hk).2.2.1 ℓ h⟩
  · intro ℓ hℓ
    rcases (mem_foldl_union _ _ _ _).1 hℓ with h | ⟨o, ho, h⟩
    · exact absurd (hr h) (by simp)
    · obtain ⟨k, hk, rfl⟩ := hmem o ho
      have hxA := List.getElem_mem hk
      rcases (hg k hk).2.2.2.1 ℓ h with h | h | ⟨u, hu, v, hv, rfl⟩ | h | ⟨u, hu, v, hv, rfl⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨LA[k], hxA, h⟩)
      · rw [Finset.mem_singleton] at hu; subst hu
        exact Or.inr (Or.inr (Or.inl ⟨_, List.mem_toFinset.2 hxA, v, hv, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · rw [Finset.mem_singleton] at hu; subst hu
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, List.mem_toFinset.2 hxA, v, hv, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · show ((List.map Outcome.work ((List.range LA.length).map g)).sum + 1) ≤ _
    have hsum : (List.map Outcome.work ((List.range LA.length).map g)).sum ≤
        LA.length * (c * LB.length + 1) := by
      have := List.sum_le_card_nsmul (List.map Outcome.work ((List.range LA.length).map g))
        (c * LB.length + 1) (by
          intro w hw
          obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hw
          obtain ⟨k, hk, rfl⟩ := hmem o ho
          exact (hg k hk).2.2.2.2.1)
      simpa using this
    have hsb : 1 ≤ LB.length := List.length_pos_iff.2 hLB
    have : LA.length ≤ LA.length * LB.length := Nat.le_mul_of_pos_right _ hsb
    nlinarith
  · show (List.map Outcome.depth ((List.range LA.length).map g)).foldr max 0 + 1 ≤ _
    have := foldr_max_le (l := List.map Outcome.depth ((List.range LA.length).map g))
      (D := c * (Nat.clog 2 LB.length + 1) + 1) (by
        intro w hw
        obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hw
        obtain ⟨k, hk, rfl⟩ := hmem o ho
        exact (hg k hk).2.2.2.2.2)
    nlinarith
