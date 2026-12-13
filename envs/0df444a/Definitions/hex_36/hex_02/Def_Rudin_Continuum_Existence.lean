-- Prove2me | Definitions.hex_36.hex_02.Def_Rudin_Continuum_Existence
-- name    : Rudin_Continuum_Existence
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:14:13.433947+00:00
-- url     : https://prove2.me/theorems/36022da5-eea5-501e-a1f3-f05f7afb00e5
-- title:
--   The concrete Rudin sequence in the plane
-- statement:
--   Defines stages (a chain given as the image of a standard strip with a middle link, `Stage`), successor stages with small links (`Next`), the sequence of stages starting from a homeomorphism $e : \mathbb{R}^2 \cong E$ (`stages`, `base`), the special points as intersections of nested designated links (`dlink`, `nestedLinks`, `pt`), and the resulting Rudin sequence of chains in the plane (`seqOf`, `rudinSeq`, `Q`, `stage`).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Existence.lean

import Mathlib
import Definitions.hex_68.hex_1d.Def_Rudin_Continuum_Chains

open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

namespace Chains

variable {E : Type} [MetricSpace E]

/-- A stage of the construction: a chain of length `L`, the image under `φ` of the standard
chain, with a designated middle link `m`. -/
structure Stage (E : Type) [MetricSpace E] where
  L : ℕ
  m : ℕ
  φ : ℝ × ℝ → E
  emb : Emb L φ
  one_le : 1 ≤ m
  lt : m + 2 ≤ L

namespace Stage

/-- The chain of a stage. -/
def chain (S : Stage E) : Chain E := toChain S.L S.φ S.emb

@[simp] theorem chain_len (S : Stage E) : S.chain.len = S.L := rfl

@[simp] theorem chain_link (S : Stage E) (i : ℕ) : S.chain.link i = S.φ '' slink i := rfl

/-- The three designated links: the first, the middle link `m` and the last. -/
def dlink (S : Stage E) : Fin 3 → Set E
  | 0 => S.φ '' slink 0
  | 1 => S.φ '' slink S.m
  | 2 => S.φ '' slink (S.L - 1)

theorem dlink_eq_link (S : Stage E) (r : Fin 3) : ∃ i < S.L, S.dlink r = S.φ '' slink i := by
  have := S.lt
  fin_cases r
  · exact ⟨0, by omega, rfl⟩
  · exact ⟨S.m, by omega, rfl⟩
  · exact ⟨S.L - 1, by omega, rfl⟩

theorem isCompact_dlink (S : Stage E) (r : Fin 3) : IsCompact (S.dlink r) := by
  obtain ⟨i, hi, h⟩ := S.dlink_eq_link r
  rw [h]
  exact (isCompact_slink i).image_of_continuousOn (S.emb.cont.mono (slink_subset_rect hi))

theorem dlink_nonempty (S : Stage E) (r : Fin 3) : (S.dlink r).Nonempty := by
  obtain ⟨i, -, h⟩ := S.dlink_eq_link r
  rw [h]
  exact (slink_nonempty i).image _

theorem isType (S : Stage E) {x y z : E} (hx : x ∈ interior (S.dlink 0))
    (hy : y ∈ interior (S.dlink 1)) (hz : z ∈ interior (S.dlink 2)) : S.chain.IsType x y z :=
  ⟨Or.inl ⟨hx, hz⟩, ⟨S.m, S.one_le, by have := S.lt; simp; omega, hy⟩⟩

/-- `T` is a successor of `S` whose links have diameter less than `ε`. -/
def Next (S T : Stage E) (ε : ℝ) : Prop :=
  ∃ M η, T.φ = S.φ ∘ M ∧ StepData S.L S.m T.L T.m M η ∧ IsStep S.L S.m T.L T.m M ∧
    ∀ k < T.L, diam (T.φ '' slink k) < ε

theorem exists_next (S : Stage E) {ε : ℝ} (hε : 0 < ε) : ∃ T, S.Next T ε := by
  obtain ⟨η, hη, H⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_rect S.L).uniformContinuousOn_of_continuous S.emb.cont) (ε / 2) (half_pos hε)
  obtain ⟨L', m', M, hs, hstep⟩ := exists_stepData S.one_le S.lt (half_pos hη)
  refine ⟨⟨L', m', S.φ ∘ M, S.emb.comp hs, hs.one_le, hs.lt⟩, M, η / 2, rfl, hs, hstep, ?_⟩
  intro k hk
  refine lt_of_le_of_lt (diam_le_of_forall_dist_le (half_pos hε).le ?_) (half_lt_self hε)
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  have hmp := orect_subset_rect _ (hs.mapsTo (slink_subset_rect hk hp))
  have hmq := orect_subset_rect _ (hs.mapsTo (slink_subset_rect hk hq))
  exact (H _ hmp _ hmq (lt_of_le_of_lt (hs.small k hk p hp q hq) (half_lt_self hη))).le

theorem link_eq_of {S T : Stage E} {M : ℝ × ℝ → ℝ × ℝ} (hM : T.φ = S.φ ∘ M) (i : ℕ) :
    T.φ '' slink i = S.φ '' (M '' slink i) := by
  rw [hM, image_comp]

section Next

variable {S T : Stage E} {ε : ℝ} (h : S.Next T ε)
include h

theorem Next.refines : ∀ i < T.L, ∃ j < S.L, T.chain.link i ⊆ S.chain.link j := by
  obtain ⟨M, η, hM, hs, -, -⟩ := h
  intro i hi
  obtain ⟨j, hj, hsub⟩ := hs.refines i hi
  exact ⟨j, hj, by rw [chain_link, chain_link, link_eq_of hM]; exact image_mono hsub⟩

theorem Next.nested : T.chain.star ⊆ interior S.chain.star := by
  obtain ⟨M, η, hM, hs, -, -⟩ := h
  have hT : 1 ≤ T.L := by have := T.lt; omega
  have hS : 1 ≤ S.L := by have := S.lt; omega
  rw [chain, chain, star_toChain T.emb hT, star_toChain S.emb hS, hM, image_comp]
  exact S.emb.image_subset_interior hs.mapsTo.image_subset subset_rfl (isOpen_orect _)
    |>.trans (interior_mono (image_mono (orect_subset_rect _)))

theorem Next.dlink_subset (r : Fin 3) : T.dlink (r - 1) ⊆ interior (S.dlink r) := by
  obtain ⟨M, η, hM, hs, -, -⟩ := h
  have hS := S.lt
  fin_cases r
  · show T.φ '' slink (T.L - 1) ⊆ interior (S.φ '' slink 0)
    rw [link_eq_of hM]
    exact S.emb.image_olink_subset_interior (by omega) hs.last
  · show T.φ '' slink 0 ⊆ interior (S.φ '' slink S.m)
    rw [link_eq_of hM]
    exact S.emb.image_olink_subset_interior (by omega) hs.first
  · show T.φ '' slink T.m ⊆ interior (S.φ '' slink (S.L - 1))
    rw [link_eq_of hM]
    exact S.emb.image_olink_subset_interior (by omega) hs.mid

theorem Next.prop4 {l : ℕ} (hl : l < S.L) (hlL : l + 1 ≠ S.L) {i j : ℕ} (hij : i < j)
    (hj : j < T.L) (hi : T.chain.link i ⊆ S.chain.link l) (hj' : T.chain.link j ⊆ S.chain.link l) :
    (∀ k, i < k → k < j → T.chain.link k ⊆ interior (S.chain.link l)) ∨ (i < T.m ∧ T.m < j) := by
  obtain ⟨M, η, hM, hs, -, -⟩ := h
  have hsub : ∀ k < T.L, T.chain.link k ⊆ S.chain.link l ↔ M '' slink k ⊆ slink l := by
    intro k hk
    rw [chain_link, chain_link, link_eq_of hM]
    exact S.emb.inj.image_subset_image_iff
      (fun _ ⟨p, hp, hpe⟩ => hpe ▸ orect_subset_rect _ (hs.mapsTo (slink_subset_rect hk hp)))
      (slink_subset_rect hl)
  rcases hs.prop4 l hlL i j hij hj ((hsub i (hij.trans hj)).1 hi) ((hsub j hj).1 hj') with
    H | H
  · left
    intro k hik hkj
    rw [chain_link, chain_link, link_eq_of hM]
    exact S.emb.image_olink_subset_interior hl (H k hik hkj)
  · exact Or.inr H

theorem Next.diam_lt : ∀ k < T.L, diam (T.chain.link k) < ε := by
  obtain ⟨M, η, hM, hs, -, hd⟩ := h
  exact hd

end Next

end Stage

/-- The stages, starting from `S₀`, with links of diameter less than `1 / (n + 1)` at stage
`n + 1`. -/
def stages (S₀ : Stage E) : ℕ → Stage E
  | 0 => S₀
  | n + 1 => Classical.choose ((stages S₀ n).exists_next (ε := 1 / ((n : ℝ) + 1)) (by positivity))

theorem stages_next (S₀ : Stage E) (n : ℕ) :
    (stages S₀ n).Next (stages S₀ (n + 1)) (1 / ((n : ℝ) + 1)) :=
  Classical.choose_spec ((stages S₀ n).exists_next (ε := 1 / ((n : ℝ) + 1)) (by positivity))

/-- The nested designated links that define the point of role `r`. -/
def nestedLinks (S₀ : Stage E) (r : Fin 3) (n : ℕ) : Set E :=
  (stages S₀ (n + 1)).dlink (r - (n : Fin 3))

theorem nestedLinks_succ_subset (S₀ : Stage E) (r : Fin 3) (n : ℕ) :
    nestedLinks S₀ r (n + 1) ⊆ interior (nestedLinks S₀ r n) := by
  have := (stages_next S₀ (n + 1)).dlink_subset (r - (n : Fin 3))
  rwa [show r - (n : Fin 3) - 1 = r - ((n + 1 : ℕ) : Fin 3) by push_cast; ring] at this

theorem exists_mem_nestedLinks (S₀ : Stage E) (r : Fin 3) :
    ∃ x, ∀ n, x ∈ interior (nestedLinks S₀ r n) := by
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (nestedLinks S₀ r)
    (fun n => (nestedLinks_succ_subset S₀ r n).trans interior_subset)
    (fun n => Stage.dlink_nonempty _ _) (Stage.isCompact_dlink _ _)
    (fun n => (Stage.isCompact_dlink _ _).isClosed)
  exact ⟨x, fun n => nestedLinks_succ_subset S₀ r n (mem_iInter.1 hx (n + 1))⟩

/-- The point of role `r`. -/
def pt (S₀ : Stage E) (r : Fin 3) : E := Classical.choose (exists_mem_nestedLinks S₀ r)

theorem pt_mem (S₀ : Stage E) (r : Fin 3) (n : ℕ) :
    pt S₀ r ∈ interior ((stages S₀ (n + 1)).dlink (r - (n : Fin 3))) :=
  Classical.choose_spec (exists_mem_nestedLinks S₀ r) n

theorem natCast_fin_three (n : ℕ) : (n : Fin 3) = ⟨n % 3, Nat.mod_lt _ (by norm_num)⟩ :=
  Fin.ext (Fin.val_natCast n 3)

/-- The first stage: the homeomorphism `e` itself, on a strip of length `3`. -/
def base (e : ℝ × ℝ ≃ₜ E) : Stage E where
  L := 3
  m := 1
  φ := e
  emb := ⟨e.continuous.continuousOn, e.injective.injOn, fun U _ hU => e.isOpenMap U hU⟩
  one_le := le_rfl
  lt := le_rfl

theorem pt_cases (S₀ : Stage E) (r : Fin 3) :
    pt S₀ r = pt S₀ 0 ∨ pt S₀ r = pt S₀ 1 ∨ pt S₀ r = pt S₀ 2 := by
  fin_cases r <;> simp

theorem seq_type (S₀ : Stage E) (n : ℕ) :
    CycType (stages S₀ (n + 1)).chain n (pt S₀ 0) (pt S₀ 1) (pt S₀ 2) := by
  have hr : ∀ r : Fin 3, pt S₀ r ∈ interior ((stages S₀ (n + 1)).dlink (r - (n : Fin 3))) :=
    fun r => pt_mem S₀ r n
  have h3 : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
  unfold CycType
  interval_cases hn : n % 3
  · have e0 : (n : Fin 3) = 0 := by rw [natCast_fin_three]; ext; simp [hn]
    simp only [e0, sub_zero] at hr
    exact Stage.isType _ (hr 0) (hr 1) (hr 2)
  · have e1 : (n : Fin 3) = 1 := by rw [natCast_fin_three]; ext; simp [hn]
    simp only [e1] at hr
    exact Stage.isType _ (hr 1) (hr 2) (hr 0)
  · have e2 : (n : Fin 3) = 2 := by rw [natCast_fin_three]; ext; simp [hn]
    simp only [e2] at hr
    exact Stage.isType _ (hr 2) (hr 0) (hr 1)

theorem seq_prop4 (S₀ : Stage E) (n : ℕ) : ∀ l < (stages S₀ (n + 1)).chain.len,
    pt S₀ 0 ∉ (stages S₀ (n + 1)).chain.link l → pt S₀ 1 ∉ (stages S₀ (n + 1)).chain.link l →
    pt S₀ 2 ∉ (stages S₀ (n + 1)).chain.link l →
    ∀ i j, i < j → j < (stages S₀ (n + 1 + 1)).chain.len →
      (stages S₀ (n + 1 + 1)).chain.link i ⊆ (stages S₀ (n + 1)).chain.link l →
      (stages S₀ (n + 1 + 1)).chain.link j ⊆ (stages S₀ (n + 1)).chain.link l →
      (∀ k, i < k → k < j →
        (stages S₀ (n + 1 + 1)).chain.link k ⊆ interior ((stages S₀ (n + 1)).chain.link l)) ∨
      (∃ k, i < k ∧ k < j ∧ (pt S₀ 0 ∈ (stages S₀ (n + 1 + 1)).chain.link k ∨
        pt S₀ 1 ∈ (stages S₀ (n + 1 + 1)).chain.link k ∨
        pt S₀ 2 ∈ (stages S₀ (n + 1 + 1)).chain.link k)) := by
  intro l hl ha hb hc i j hij hj hi hj'
  have hlL : l + 1 ≠ (stages S₀ (n + 1)).L := by
    intro hlL
    have hmem := interior_subset (pt_mem S₀ (2 + n) n)
    rw [add_sub_cancel_right] at hmem
    have : (stages S₀ (n + 1)).dlink 2 = (stages S₀ (n + 1)).chain.link l := by
      rw [Stage.chain_link, show l = (stages S₀ (n + 1)).L - 1 by omega]; rfl
    rw [this] at hmem
    rcases pt_cases S₀ (2 + n) with h | h | h
    · exact ha (h ▸ hmem)
    · exact hb (h ▸ hmem)
    · exact hc (h ▸ hmem)
  rcases (stages_next S₀ (n + 1)).prop4 hl hlL hij hj hi hj' with H | ⟨h1, h2⟩
  · exact Or.inl H
  · right
    refine ⟨_, h1, h2, ?_⟩
    have hmem := interior_subset (pt_mem S₀ (1 + ((n + 1 : ℕ) : Fin 3)) (n + 1))
    rw [add_sub_cancel_right] at hmem
    rcases pt_cases S₀ (1 + ((n + 1 : ℕ) : Fin 3)) with h | h | h
    · exact Or.inl (h ▸ hmem)
    · exact Or.inr (Or.inl (h ▸ hmem))
    · exact Or.inr (Or.inr (h ▸ hmem))

/-- **Rudin 1.2.** The sequence of chains built from a homeomorphism `e : ℝ × ℝ ≃ₜ E`: the
chain `Γ n` is the chain of stage `n + 1`. -/
def seqOf (e : ℝ × ℝ ≃ₜ E) : RudinSeq E where
  a := pt (base e) 0
  b := pt (base e) 1
  c := pt (base e) 2
  Γ n := (stages (base e) (n + 1)).chain
  type n := seq_type (base e) n
  nested n := (stages_next (base e) (n + 1)).nested
  refines n := (stages_next (base e) (n + 1)).refines
  prop4 n := seq_prop4 (base e) n
  diam_lt n := (stages_next (base e) n).diam_lt

@[simp] theorem seqOf_Gamma (e : ℝ × ℝ ≃ₜ E) (n : ℕ) :
    (seqOf e).Γ n = (stages (base e) (n + 1)).chain := rfl

end Chains

/-- The plane as `ℝ × ℝ`. -/
def planeHomeomorph : ℝ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    (EuclideanSpace.equiv (Fin 2) ℝ).symm).toHomeomorph

/-- **Rudin 1.2.** Rudin's sequence of chains of 2-cells in the plane, with properties (1)–(5).
This is the concrete sequence on which the rest of the formalisation is built. -/
def rudinSeq : RudinSeq (EuclideanSpace ℝ (Fin 2)) := Chains.seqOf planeHomeomorph

namespace Plane

/-- The plane. -/
abbrev E : Type := EuclideanSpace ℝ (Fin 2)

/-- Rudin's sequence of chains, as built above. -/
noncomputable abbrev Q : RudinSeq E := rudinSeq

/-- The stage whose chain is `Γ n`. -/
noncomputable abbrev stage (n : ℕ) : Chains.Stage E := Chains.stages (Chains.base planeHomeomorph) (n + 1)

end Plane

end

end Erdos910.Rudin


