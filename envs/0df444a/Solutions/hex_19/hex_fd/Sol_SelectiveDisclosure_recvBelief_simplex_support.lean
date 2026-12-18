-- Prove2me | solution 1 for SelectiveDisclosure.recvBelief_simplex_support
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:18:48.942961+00:00
-- url     : https://prove2.me/submissions/c74ad3fe-fd6d-4654-98bb-af46b43c09f3

import Mathlib
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE


/-! CPS measure helpers and list lemmas about `disclosed`. -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option warn.classDefReducibility false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-! ### The CPS as a measure on the power set -/

/-- every set of plays is measurable -/
def measPlay (Θ : Type*) : MeasurableSpace (Play Θ) := ⊤

attribute [local instance] measPlay

theorem mset (s : Set (Play Θ)) : MeasurableSet s := MeasurableSpace.measurableSet_top

/-- `ν B` as a measure. -/
noncomputable def cpsM {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    (B : Set (Play Θ)) (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) : Measure (Play Θ) :=
  Measure.ofMeasurable (fun s _ => ν B s) (hν.empty B hB hne)
    (fun f _ hd => hν.iUnion B hB hne f (fun i j hij => hd hij))

theorem cpsM_apply {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) (s : Set (Play Θ)) :
    cpsM hν B hB hne s = ν B s :=
  Measure.ofMeasurable_apply s (mset s)

theorem cps_union {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) {X Y : Set (Play Θ)}
    (hXY : Disjoint X Y) : ν B (X ∪ Y) = ν B X + ν B Y := by
  rw [← cpsM_apply hν hB hne, ← cpsM_apply hν hB hne, ← cpsM_apply hν hB hne]
  exact measure_union hXY (mset Y)

theorem cps_mono {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) {X Y : Set (Play Θ)}
    (hXY : X ⊆ Y) : ν B X ≤ ν B Y := by
  rw [← cpsM_apply hν hB hne, ← cpsM_apply hν hB hne]
  exact measure_mono hXY

theorem cps_le_one {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) (X : Set (Play Θ)) :
    ν B X ≤ 1 := by
  rw [← hν.univ B hB hne]; exact cps_mono hν hB hne (Set.subset_univ X)

theorem cps_eq_one {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) {C : Set (Play Θ)}
    (hBC : B ⊆ C) : ν B C = 1 :=
  le_antisymm (cps_le_one hν hB hne C) (hν.supported B hB hne ▸ cps_mono hν hB hne hBC)

theorem cps_inter {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) (C : Set (Play Θ)) :
    ν B C = ν B (C ∩ B) := by
  have h1 : ν B (C ∩ Bᶜ) = 0 := by
    have h2 : ν B (B ∪ (C ∩ Bᶜ)) = ν B B + ν B (C ∩ Bᶜ) :=
      cps_union hν hB hne (Set.disjoint_left.2 fun x hx hx' => hx'.2 hx)
    have h3 : ν B (B ∪ (C ∩ Bᶜ)) ≤ 1 := cps_le_one hν hB hne _
    rw [h2, hν.supported B hB hne] at h3
    have h4 : ν B (C ∩ Bᶜ) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (cps_le_one hν hB hne _)
    by_contra hc
    have : 1 < 1 + ν B (C ∩ Bᶜ) := ENNReal.lt_add_right ENNReal.one_ne_top hc
    exact absurd h3 (not_le.2 this)
  conv_lhs => rw [← Set.inter_union_compl C B]
  rw [cps_union hν hB hne (Set.disjoint_left.2 fun x hx hx' => hx'.2 hx.2), h1, add_zero]

/-! ### Lists -/

theorem length_disclosed (hs : Hist Θ) (D : Finset ℕ) :
    (disclosed hs D).length ≤ hs.length := by
  cases hs with
  | nil => simp [disclosed]
  | cons x rest =>
    simp only [disclosed, List.length_cons, List.length_map, add_le_add_iff_right]
    exact (List.length_filter_le _ _).trans (List.length_zipIdx).le

theorem mem_of_mem_disclosed {hs : Hist Θ} {D : Finset ℕ} {x : Experiment Θ × ℕ}
    (hx : x ∈ disclosed hs D) : x ∈ hs := by
  cases hs with
  | nil => simp [disclosed] at hx
  | cons y rest =>
    simp only [disclosed, List.mem_cons, List.mem_map, List.mem_filter] at hx
    rcases hx with hx | ⟨z, ⟨hz, _⟩, rfl⟩
    · exact hx ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.fst_mem_of_mem_zipIdx hz)

theorem disclosed_eq_of_length {hs : Hist Θ} {D : Finset ℕ}
    (h : (disclosed hs D).length = hs.length) :
    disclosed hs D = hs ∧ ∀ i ∈ Finset.Icc 1 (hs.length - 1), i ∈ D := by
  cases hs with
  | nil => simp [disclosed]
  | cons y rest =>
    simp only [disclosed, List.length_cons, List.length_map, add_left_inj] at h
    have hall := List.length_filter_eq_length_iff.1 (h.trans List.length_zipIdx.symm)
    have hf := List.filter_eq_self.2 hall
    refine ⟨?_, ?_⟩
    · simp only [disclosed, hf, List.zipIdx_map_fst]
    · intro i hi
      simp only [List.length_cons, Nat.add_sub_cancel, Finset.mem_Icc] at hi
      obtain ⟨j, rfl⟩ : ∃ j, i = 1 + j := ⟨i - 1, by omega⟩
      have hmem : (rest[j]'(by omega), 1 + j) ∈ rest.zipIdx 1 := by
        rw [List.mk_add_mem_zipIdx_iff_getElem?]; simp
      simpa using hall _ hmem

/-! ### Positivity -/

theorem pmf_toReal_pos {X : Type*} (q : PMF X) {x : X} (hx : q x ≠ 0) : 0 < (q x).toReal :=
  ENNReal.toReal_pos hx (PMF.apply_ne_top q x)

theorem naiveLik_pos (E : Environment Θ A) (h : Hist Θ) (θ : Θ)
    (hh : ∀ x ∈ h, x.1 θ x.2 ≠ 0) : 0 < naiveLik E h θ := by
  unfold naiveLik Environment.π0
  refine mul_pos (pmf_toReal_pos _ (E.prior_pos θ)) (List.prod_pos ?_)
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨x, hx, rfl⟩ := ha
  exact pmf_toReal_pos _ (hh x hx)

theorem naiveLik_nonneg (E : Environment Θ A) (h : Hist Θ) (θ : Θ) : 0 ≤ naiveLik E h θ := by
  unfold naiveLik
  refine mul_nonneg ENNReal.toReal_nonneg (List.prod_nonneg ?_)
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨x, _, rfl⟩ := ha
  exact ENNReal.toReal_nonneg


end Infra

end SelectiveDisclosure


/-! Receiver beliefs of any CPS are probability vectors supported on the states consistent with
the disclosed history. -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

theorem recvInfo_sub (p : PMF ℕ) (h : Hist Θ) : recvInfo p h ⊆ feasibleSet p :=
  fun _ hP => hP.1

theorem recvBelief_zero_of (p : PMF ℕ) (ν : ConditionalLaw (Play Θ)) (hν : IsCPS p ν)
    (h : Hist Θ) (hne : (recvInfo p h).Nonempty) (θ : Θ) (x : Experiment Θ × ℕ) (hx : x ∈ h)
    (h0 : x.1 θ x.2 = 0) : recvBelief ν p h θ = 0 := by
  unfold recvBelief
  rw [cps_inter hν (recvInfo_sub p h) hne]
  have : {P : Play Θ | P.θ = θ} ∩ recvInfo p h = ∅ := by
    ext P
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hθ hP
    have hxs : x ∈ P.hs := by
      have := hP.2
      rw [← this] at hx
      exact mem_of_mem_disclosed hx
    exact hP.1.2.2.2.1 x hxs (hθ ▸ h0)
  rw [this, hν.empty _ (recvInfo_sub p h) hne, ENNReal.toReal_zero]

theorem recvBelief_sum (p : PMF ℕ) (ν : ConditionalLaw (Play Θ)) (hν : IsCPS p ν)
    (h : Hist Θ) (hne : (recvInfo p h).Nonempty) : ∑ θ, recvBelief ν p h θ = 1 := by
  unfold recvBelief
  have hB := recvInfo_sub p h
  have hfin : ∀ θ ∈ (Finset.univ : Finset Θ), ν (recvInfo p h) {P | P.θ = θ} ≠ ⊤ :=
    fun θ _ => ne_top_of_le_ne_top ENNReal.one_ne_top (cps_le_one hν hB hne _)
  rw [← ENNReal.toReal_sum hfin]
  have hU : (Set.univ : Set (Play Θ)) = ⋃ θ ∈ (Finset.univ : Finset Θ), {P | P.θ = θ} := by
    ext P; simp
  have hsum : ν (recvInfo p h) (⋃ θ ∈ (Finset.univ : Finset Θ), {P : Play Θ | P.θ = θ}) =
      ∑ θ, ν (recvInfo p h) {P | P.θ = θ} := by
    rw [← cpsM_apply hν hB hne]
    rw [measure_biUnion_finset]
    · simp only [cpsM_apply hν hB hne]
    · intro a _ b _ hab
      exact Set.disjoint_left.2 fun P ha hb => hab (ha.symm.trans hb)
    · intro θ _; exact mset _
  rw [← hsum, ← hU, hν.univ _ hB hne, ENNReal.toReal_one]

/-- The receiver's belief at a reached information set is a probability vector on the states that
give every disclosed pair positive probability. -/
theorem recvBelief_simplex_support (p : PMF ℕ) (ν : ConditionalLaw (Play Θ)) (hν : IsCPS p ν)
    (h : Hist Θ) (hne : (recvInfo p h).Nonempty) :
    recvBelief ν p h ∈ stdSimplex ℝ Θ ∧
      ∀ θ, recvBelief ν p h θ ≠ 0 → ∀ x ∈ h, x.1 θ x.2 ≠ 0 :=
  ⟨⟨fun θ => ENNReal.toReal_nonneg, recvBelief_sum p ν hν h hne⟩,
    fun θ hθ x hx h0 => hθ (recvBelief_zero_of p ν hν h hne θ x hx h0)⟩

end Infra

end SelectiveDisclosure

open SelectiveDisclosure in
theorem solution {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (p : PMF ℕ) (ν : ConditionalLaw (Play Θ)) (hν : IsCPS p ν) (h : Hist Θ)
    (hne : (Play.recvInfo p h).Nonempty) :
    recvBelief ν p h ∈ stdSimplex ℝ Θ ∧
      ∀ θ, recvBelief ν p h θ ≠ 0 → ∀ x ∈ h, x.1 θ x.2 ≠ 0 :=
  SelectiveDisclosure.Infra.recvBelief_simplex_support p ν hν h hne
