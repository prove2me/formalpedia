-- Prove2me | solution 1 for PhyloCSP.invariant_extension
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:56:25.696135+00:00
-- url     : https://prove2.me/submissions/707c8ab4-c761-4bc5-a397-09055cf79c5e

import Mathlib
import Definitions.hex_35.hex_0c.Def_PhyloCSP_Consistent
import Definitions.hex_5f.hex_65.Def_PhyloCSP_TransformationOfF
import Theorems.hex_33.hex_58.Thm_MeasureTheory_isProjectiveLimit_projectiveLimit

set_option autoImplicit false

namespace PhyloCSP.IEAux

def zf (A : Z) : Finset ℚ := A

/-- first difference of two leaves -/
def dd (A B : Z) : WithTop ℚ := (symmDiff (zf A) (zf B)).min

theorem dd_comm (A B : Z) : dd A B = dd B A := by
  unfold dd; rw [symmDiff_comm]

theorem mem_iff_of_lt_dd {A B : Z} {q : ℚ} (h : (q : WithTop ℚ) < dd A B) :
    (q ∈ zf A ↔ q ∈ zf B) := by
  by_contra hc
  have hq : q ∈ symmDiff (zf A) (zf B) := by
    rw [Finset.mem_symmDiff]; tauto
  exact absurd (Finset.min_le hq) (not_le.mpr h)

theorem dd_exists {A B : Z} (h : A ≠ B) : ∃ q : ℚ, dd A B = q ∧ q ∈ symmDiff (zf A) (zf B) := by
  have hne : (symmDiff (zf A) (zf B)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    exact h ((symmDiff_eq_bot (a := zf A) (b := zf B)).mp he)
  obtain ⟨q, hq⟩ := Finset.min_of_nonempty hne
  exact ⟨q, hq, Finset.mem_of_min hq⟩

theorem dd_self (A : Z) : dd A A = ⊤ := by
  unfold dd; simp

theorem dd_tri (A B C : Z) : min (dd A B) (dd B C) ≤ dd A C := by
  unfold dd
  apply Finset.le_min
  intro m hm
  have := symmDiff_triangle (zf A) (zf B) (zf C) hm
  rcases Finset.mem_union.mp this with h | h
  · exact min_le_of_left_le (Finset.min_le h)
  · exact min_le_of_right_le (Finset.min_le h)

theorem dd_L {A B C : Z} (h : dd A B < dd B C) : dd A C = dd A B := by
  have hAB : A ≠ B := by
    rintro rfl; rw [dd_self] at h; exact absurd h (not_lt.mpr le_top)
  obtain ⟨q, hq, hqm⟩ := dd_exists hAB
  apply le_antisymm
  · rw [hq]; unfold dd
    apply Finset.min_le
    have h2 := mem_iff_of_lt_dd (hq ▸ h : (q : WithTop ℚ) < dd B C)
    rw [Finset.mem_symmDiff] at hqm ⊢; tauto
  · have := dd_tri A B C
    rwa [min_eq_left h.le] at this

theorem dd_not_all {A B C : Z} (hAB : A ≠ B) (h1 : dd A B = dd A C) (h2 : dd A B = dd B C) :
    False := by
  obtain ⟨q, hq, hqm⟩ := dd_exists hAB
  have h3 : q ∈ symmDiff (zf A) (zf C) := by
    have : (symmDiff (zf A) (zf C)).min = q := by rw [← hq, h1]; rfl
    exact Finset.mem_of_min this
  have h4 : q ∈ symmDiff (zf B) (zf C) := by
    have : (symmDiff (zf B) (zf C)).min = q := by rw [← hq, h2]; rfl
    exact Finset.mem_of_min this
  rw [Finset.mem_symmDiff] at hqm h3 h4; tauto

theorem fraisse_iff (A B E : Z) :
    fraisseRel A B E = true ↔ A ≠ B ∧ A ≠ E ∧ B ≠ E ∧ dd A B = dd A E := by
  unfold fraisseRel
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2, h3, _, h5⟩
    exact ⟨h1, h2, h3, congrArg Prod.fst h5⟩
  · rintro ⟨h1, h2, h3, h5⟩
    have hlt : dd A B < dd B E := by
      have := dd_tri B A E
      rw [dd_comm B A, ← h5, min_self] at this
      refine lt_of_le_of_ne this ?_
      intro heq
      exact dd_not_all h1 h5 heq
    refine ⟨h1, h2, h3, ⟨hlt, ?_⟩, ?_⟩
    · show ((zf B).filter (fun a : ℚ => ((a : ℚ) : WithTop ℚ) < dd B E)).filter
          (fun a : ℚ => ((a : ℚ) : WithTop ℚ) < dd A B) =
        (zf A).filter (fun a : ℚ => ((a : ℚ) : WithTop ℚ) < dd A B)
      ext q
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hb, _⟩, hq⟩
        exact ⟨(mem_iff_of_lt_dd hq).mpr hb, hq⟩
      · rintro ⟨ha, hq⟩
        exact ⟨⟨(mem_iff_of_lt_dd hq).mp ha, lt_trans hq hlt⟩, hq⟩
    · show (dd A B, (zf A).filter (fun a : ℚ => ((a : ℚ) : WithTop ℚ) < dd A B)) =
        (dd A E, (zf A).filter (fun a : ℚ => ((a : ℚ) : WithTop ℚ) < dd A E))
      rw [h5]

theorem fraisse_isTree : IsTreeRel fraisseRel := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z ⟨hxy, hxz, hyz⟩
    rw [fraisse_iff, fraisse_iff]
    constructor
    · rintro ⟨_, _, _, h⟩; exact ⟨hxz, hxy, hyz.symm, h.symm⟩
    · rintro ⟨_, _, _, h⟩; exact ⟨hxy, hxz, hyz, h.symm⟩
  · intro x y z ⟨hxy, hxz, hyz⟩
    simp only [fraisse_iff]
    have nall : ∀ {A B C : Z}, A ≠ B → dd A B = dd A C → dd A B = dd B C → False :=
      fun h a b => dd_not_all h a b
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases lt_trichotomy (dd x y) (dd y z) with h | h | h
      · left; exact ⟨hxy, hxz, hyz, (dd_L h).symm⟩
      · right; left
        exact ⟨hxy.symm, hyz, hxz, by rw [dd_comm y x]; exact h⟩
      · right; right
        have h' : dd z y < dd y x := by rw [dd_comm z y, dd_comm y x]; exact h
        exact ⟨hxz.symm, hyz.symm, hxy, dd_L h'⟩
    · rintro ⟨⟨_, _, _, h1⟩, ⟨_, _, _, h2⟩⟩
      rw [dd_comm y x] at h2
      exact nall hxy h1 h2
    · rintro ⟨⟨_, _, _, h1⟩, ⟨_, _, _, h2⟩⟩
      rw [dd_comm z x, dd_comm z y] at h2
      exact nall hxy h1 (h1.trans h2)
    · rintro ⟨⟨_, _, _, h1⟩, ⟨_, _, _, h2⟩⟩
      rw [dd_comm y x] at h1
      rw [dd_comm z x, dd_comm z y] at h2
      exact nall hxy (h1.trans h2.symm) h1
  · intro x y z w ⟨hxy, hxz, hxw, hyz, hyw, hzw⟩ h
    rw [fraisse_iff] at h ⊢
    rw [fraisse_iff]
    obtain ⟨_, _, _, hr⟩ := h
    rcases lt_trichotomy (dd x w) (dd x y) with h1 | h1 | h1
    · right
      have a1 : dd w x < dd x y := by rw [dd_comm]; exact h1
      have a2 : dd w x < dd x z := by rw [dd_comm, ← hr]; exact h1
      exact ⟨hyw.symm, hzw.symm, hyz, (dd_L a1).trans (dd_L a2).symm⟩
    · left; exact ⟨hxw, hxz, hzw.symm, h1.trans hr⟩
    · right
      have a1 : dd y x < dd x w := by rw [dd_comm]; exact h1
      have a2 : dd z x < dd x w := by rw [dd_comm, ← hr]; exact h1
      refine ⟨hyw.symm, hzw.symm, hyz, ?_⟩
      rw [dd_comm w y, dd_comm w z, dd_L a1, dd_L a2, dd_comm y x, dd_comm z x, hr]
  · intro x y z h
    unfold fraisseRel
    rw [decide_eq_false_iff_not]
    rintro ⟨h1, h2, h3, _⟩
    rcases h with h | h | h <;> contradiction


open MeasureTheory

noncomputable def eZ : Z ≃ ℕ := by
  haveI : Infinite Z := show Infinite (Finset ℚ) from inferInstance
  letI := Denumerable.ofEncodableOfInfinite Z
  exact Denumerable.eqv Z

noncomputable def ιK (K : Finset ℕ) : ↥K ↪ Z := ⟨fun s => eZ.symm s.1, by
  intro a b h; exact Subtype.ext (eZ.symm.injective h)⟩

def PZ : Pattern Z := ⟨fraisseRel, fraisse_isTree⟩

noncomputable def TK (K : Finset ℕ) : Pattern ↥K := PZ.comap (ιK K)

noncomputable def ν (F : TreeTransformation) (K : Finset ℕ) : Measure (↥K → ↥K → ↥K → Bool) :=
  ((F.law K (TK K)).map Subtype.val).toMeasure

instance (F : TreeTransformation) (K : Finset ℕ) : IsProbabilityMeasure (ν F K) := by
  unfold ν; infer_instance

def resK {A K : Finset ℕ} (h : A ⊆ K) (R : ↥K → ↥K → ↥K → Bool) : ↥A → ↥A → ↥A → Bool :=
  fun a b c => R (inclEmb h a) (inclEmb h b) (inclEmb h c)

theorem prob_eq_of_subsingleton {α : Type} [MeasurableSpace α] [Subsingleton α] (μ μ' : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] : μ = μ' := by
  ext s _
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have : s = Set.univ := Set.eq_univ_of_forall (fun y => Subsingleton.elim x y ▸ hx)
    simp [this]

theorem cons (F : TreeTransformation) (hF : Consistent F) {A K : Finset ℕ} (h : A ⊆ K) :
    ν F A = (ν F K).map (resK h) := by
  by_cases hA : A.Nonempty
  · have hc := hF K (TK K) A h hA
    have hT : (TK K).comap (inclEmb h) = TK A := rfl
    unfold ν
    rw [PMF.toMeasure_map _ _ (Measurable.of_discrete), PMF.map_comp, ← hT, ← hc, PMF.map_comp]
    rfl
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA
    haveI : IsEmpty ↥(∅ : Finset ℕ) := ⟨fun a => absurd a.2 (Finset.notMem_empty _)⟩
    haveI : IsProbabilityMeasure ((ν F K).map (resK h)) :=
      Measure.isProbabilityMeasure_map (Measurable.of_discrete).aemeasurable
    exact prob_eq_of_subsingleton _ _

def coords (J : Finset (ℕ × ℕ × ℕ)) : Finset ℕ :=
  J.image Prod.fst ∪ J.image (fun j => j.2.1) ∪ J.image (fun j => j.2.2)

def Cov (J : Finset (ℕ × ℕ × ℕ)) (K : Finset ℕ) : Prop :=
  ∀ j ∈ J, j.1 ∈ K ∧ j.2.1 ∈ K ∧ j.2.2 ∈ K

theorem cov_coords (J : Finset (ℕ × ℕ × ℕ)) : Cov J (coords J) := by
  intro j hj
  refine ⟨?_, ?_, ?_⟩ <;> simp only [coords, Finset.mem_union, Finset.mem_image]
  · exact Or.inl (Or.inl ⟨j, hj, rfl⟩)
  · exact Or.inl (Or.inr ⟨j, hj, rfl⟩)
  · exact Or.inr ⟨j, hj, rfl⟩

theorem coords_sub {J : Finset (ℕ × ℕ × ℕ)} {K : Finset ℕ} (h : Cov J K) : coords J ⊆ K := by
  intro n hn
  simp only [coords, Finset.mem_union, Finset.mem_image] at hn
  rcases hn with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
  · exact (h j hj).1
  · exact (h j hj).2.1
  · exact (h j hj).2.2

def gmap (J : Finset (ℕ × ℕ × ℕ)) (K : Finset ℕ) (h : Cov J K) (R : ↥K → ↥K → ↥K → Bool) :
    ↥J → Bool :=
  fun j => R ⟨j.1.1, (h j.1 j.2).1⟩ ⟨j.1.2.1, (h j.1 j.2).2.1⟩ ⟨j.1.2.2, (h j.1 j.2).2.2⟩

noncomputable def PF (F : TreeTransformation) (J : Finset (ℕ × ℕ × ℕ)) : Measure (↥J → Bool) :=
  (ν F (coords J)).map (gmap J (coords J) (cov_coords J))

instance (F : TreeTransformation) (J : Finset (ℕ × ℕ × ℕ)) : IsProbabilityMeasure (PF F J) := by
  unfold PF; exact Measure.isProbabilityMeasure_map (Measurable.of_discrete).aemeasurable

theorem indep (F : TreeTransformation) (hF : Consistent F) {J : Finset (ℕ × ℕ × ℕ)} {K : Finset ℕ}
    (h : Cov J K) : PF F J = (ν F K).map (gmap J K h) := by
  unfold PF
  rw [cons F hF (coords_sub h), Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  rfl

theorem proj (F : TreeTransformation) (hF : Consistent F) :
    IsProjectiveMeasureFamily (α := fun _ : ℕ × ℕ × ℕ => Bool) (PF F) := by
  intro I J hJI
  have hc : Cov J (coords I) := fun j hj => cov_coords I j (hJI hj)
  rw [indep F hF hc]
  unfold PF
  rw [Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : ℕ × ℕ × ℕ => Bool) hJI) Measurable.of_discrete]
  rfl

end PhyloCSP.IEAux

namespace PhyloCSP.IEAux
open MeasureTheory

instance polishB : ∀ i : ℕ × ℕ × ℕ, PolishSpace ((fun _ : ℕ × ℕ × ℕ => Bool) i) :=
  fun _ => inferInstance

instance borelB : ∀ i : ℕ × ℕ × ℕ, BorelSpace ((fun _ : ℕ × ℕ × ℕ => Bool) i) :=
  fun _ => inferInstance

noncomputable def μ0 (F : TreeTransformation) (hF : Consistent F) : Measure (ℕ × ℕ × ℕ → Bool) :=
  projectiveLimit (α := fun _ : ℕ × ℕ × ℕ => Bool) (PF F) (proj F hF)

theorem μ0_lim (F : TreeTransformation) (hF : Consistent F) :
    IsProjectiveLimit (α := fun _ : ℕ × ℕ × ℕ => Bool) (μ0 F hF) (PF F) :=
  isProjectiveLimit_projectiveLimit (proj F hF)

instance patDisc (S : Finset ℕ) : DiscreteMeasurableSpace (Pattern ↥S) :=
  ⟨fun s => s.toFinite.measurableSet⟩

noncomputable def Φ (f : ℕ × ℕ × ℕ → Bool) : Z → Z → Z → Bool := fun a b c => f (eZ a, eZ b, eZ c)

noncomputable def Ψ (D : Z → Z → Z → Bool) : ℕ × ℕ × ℕ → Bool := fun i => D (eZ.symm i.1) (eZ.symm i.2.1) (eZ.symm i.2.2)

theorem Φ_meas : Measurable Φ := by unfold Φ; fun_prop

theorem Ψ_meas : Measurable Ψ := by unfold Ψ; fun_prop

theorem Φ_Ψ (D : Z → Z → Z → Bool) : Φ (Ψ D) = D := by
  funext a b c; simp [Φ, Ψ]

theorem Ψ_Φ (f : ℕ × ℕ × ℕ → Bool) : Ψ (Φ f) = f := by
  funext i; simp [Φ, Ψ]

noncomputable def μZ (F : TreeTransformation) (hF : Consistent F) : Measure (Z → Z → Z → Bool) :=
  (μ0 F hF).map Φ

theorem res_meas {S : Finset ℕ} (x : ↥S ↪ Z) :
    Measurable (fun D : Z → Z → Z → Bool => fun a b c => D (x a) (x b) (x c)) := by
  fun_prop

theorem cyl (F : TreeTransformation) (hF : Consistent F) (K : Finset ℕ)
    (B : Set (↥K → ↥K → ↥K → Bool)) :
    μ0 F hF {f | (fun a b c : ↥K => f (a.1, b.1, c.1)) ∈ B} = ν F K B := by
  have hJ : Cov (K ×ˢ K ×ˢ K) K := by
    intro j hj
    simp only [Finset.mem_product] at hj
    exact hj
  let h : (↥(K ×ˢ K ×ˢ K) → Bool) → (↥K → ↥K → ↥K → Bool) := fun g a b c =>
    g ⟨(a.1, b.1, c.1), by simp only [Finset.mem_product]; exact ⟨a.2, b.2, c.2⟩⟩
  have hset : {f : ℕ × ℕ × ℕ → Bool | (fun a b c : ↥K => f (a.1, b.1, c.1)) ∈ B} =
      (K ×ˢ K ×ˢ K).restrict ⁻¹' (h ⁻¹' B) := rfl
  rw [hset, ← Measure.map_apply (Finset.measurable_restrict _) (MeasurableSet.of_discrete),
    μ0_lim F hF, indep F hF hJ, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  rfl

theorem cylZ (F : TreeTransformation) (hF : Consistent F) (S : Finset ℕ) (x : ↥S ↪ Z)
    (T : Pattern ↥S) (hT : ∀ a b c, T.1 a b c = fraisseRel (x a) (x b) (x c))
    (B : Set (↥S → ↥S → ↥S → Bool)) :
    μZ F hF {D | (fun a b c => D (x a) (x b) (x c)) ∈ B} =
      ((F.law S T).map Subtype.val).toMeasure B := by
  let φ : ↥S ↪ ℕ := ⟨fun a => eZ (x a), fun a b h => x.injective (eZ.injective h)⟩
  let K : Finset ℕ := S.attach.map φ
  let σf : ↥S → ↥K := fun a => ⟨φ a, Finset.mem_map_of_mem _ (Finset.mem_attach _ _)⟩
  have hbij : Function.Bijective σf := by
    constructor
    · intro a b h
      exact φ.injective (congrArg Subtype.val h)
    · rintro ⟨k, hk⟩
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hk
      exact ⟨a, rfl⟩
  let σ : ↥S ≃ ↥K := Equiv.ofBijective σf hbij
  have hσ : ∀ k : ↥K, x (σ.symm k) = eZ.symm k.1 := by
    intro k
    have h1 : (σ (σ.symm k)).1 = k.1 := congrArg Subtype.val (σ.apply_symm_apply k)
    have h2 : (σ (σ.symm k)).1 = eZ (x (σ.symm k)) := rfl
    rw [← h1, h2, Equiv.symm_apply_apply]
  have hTK : T.relabel σ = TK K := by
    apply Subtype.ext
    funext k1 k2 k3
    show T.1 (σ.symm k1) (σ.symm k2) (σ.symm k3) =
      fraisseRel (eZ.symm k1.1) (eZ.symm k2.1) (eZ.symm k3.1)
    rw [hT, hσ, hσ, hσ]
  let B' : Set (↥K → ↥K → ↥K → Bool) := {R | (fun a b c => R (σ a) (σ b) (σ c)) ∈ B}
  have hset : Φ ⁻¹' {D : Z → Z → Z → Bool | (fun a b c => D (x a) (x b) (x c)) ∈ B} =
      {f | (fun a b c : ↥K => f (a.1, b.1, c.1)) ∈ B'} := rfl
  unfold μZ
  rw [Measure.map_apply Φ_meas (s := {D : Z → Z → Z → Bool | (fun a b c => D (x a) (x b) (x c)) ∈ B})
    ((res_meas x) MeasurableSet.of_discrete), hset, cyl F hF K B']
  unfold ν
  rw [← hTK, F.equivariant, PMF.map_comp,
    PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete MeasurableSet.of_discrete,
    PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete MeasurableSet.of_discrete]
  congr 1
  ext P
  simp only [Set.mem_preimage, Function.comp_apply, Set.mem_ofPred_eq, B']
  have : (fun a b c => (Pattern.relabel σ P).1 (σ a) (σ b) (σ c)) = P.1 := by
    funext a b c
    simp [Pattern.relabel, Pattern.comap]
  rw [this]

theorem tree_of_fin {X : Type} [DecidableEq X] (C : X → X → X → Bool)
    (h : ∀ s : Finset X, IsTreeRel (fun a b c : ↥s => C a b c)) : IsTreeRel C := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z ⟨hxy, hxz, hyz⟩
    obtain ⟨h1, -, -, -⟩ := h {x, y, z}
    exact h1 ⟨x, by simp⟩ ⟨y, by simp⟩ ⟨z, by simp⟩
      ⟨fun e => hxy (congrArg Subtype.val e), fun e => hxz (congrArg Subtype.val e),
        fun e => hyz (congrArg Subtype.val e)⟩
  · intro x y z ⟨hxy, hxz, hyz⟩
    obtain ⟨-, h2, -, -⟩ := h {x, y, z}
    exact h2 ⟨x, by simp⟩ ⟨y, by simp⟩ ⟨z, by simp⟩
      ⟨fun e => hxy (congrArg Subtype.val e), fun e => hxz (congrArg Subtype.val e),
        fun e => hyz (congrArg Subtype.val e)⟩
  · intro x y z w ⟨hxy, hxz, hxw, hyz, hyw, hzw⟩
    obtain ⟨-, -, h3, -⟩ := h {x, y, z, w}
    exact h3 ⟨x, by simp⟩ ⟨y, by simp⟩ ⟨z, by simp⟩ ⟨w, by simp⟩
      ⟨fun e => hxy (congrArg Subtype.val e), fun e => hxz (congrArg Subtype.val e),
        fun e => hxw (congrArg Subtype.val e), fun e => hyz (congrArg Subtype.val e),
        fun e => hyw (congrArg Subtype.val e), fun e => hzw (congrArg Subtype.val e)⟩
  · intro x y z hh
    obtain ⟨-, -, -, h4⟩ := h {x, y, z}
    apply h4 ⟨x, by simp⟩ ⟨y, by simp⟩ ⟨z, by simp⟩
    rcases hh with e | e | e
    · exact Or.inl (Subtype.ext e)
    · exact Or.inr (Or.inl (Subtype.ext e))
    · exact Or.inr (Or.inr (Subtype.ext e))

theorem tree_of_K (D : Z → Z → Z → Bool)
    (h : ∀ K : Finset ℕ, IsTreeRel (fun a b c : ↥K => D (ιK K a) (ιK K b) (ιK K c))) :
    IsTreeRel D := by
  apply tree_of_fin
  intro s
  let K : Finset ℕ := s.map eZ.toEmbedding
  let emb : ↥s ↪ ↥K := ⟨fun a => ⟨eZ a.1, Finset.mem_map_of_mem _ a.2⟩, by
    intro a b hab
    exact Subtype.ext (eZ.injective (congrArg Subtype.val hab))⟩
  have := (h K).comap emb
  have e1 : (fun a b c : ↥s => D a b c) = fun a b c =>
      D (ιK K (emb a)) (ιK K (emb b)) (ιK K (emb c)) := by
    funext a b c
    show D a.1 b.1 c.1 = D (eZ.symm (eZ a.1)) (eZ.symm (eZ b.1)) (eZ.symm (eZ c.1))
    simp only [Equiv.symm_apply_apply]
  rw [e1]; exact this

theorem prob (F : TreeTransformation) (hF : Consistent F) : IsProbabilityMeasure (μZ F hF) := by
  have h0 : IsProbabilityMeasure (μ0 F hF) := by
    constructor
    have := congrArg (fun m => m Set.univ) (μ0_lim F hF ∅)
    simp only at this
    rw [Measure.map_apply (Finset.measurable_restrict _) MeasurableSet.univ, Set.preimage_univ]
      at this
    rw [this]; exact measure_univ
  unfold μZ
  exact Measure.isProbabilityMeasure_map Φ_meas.aemeasurable

theorem ae_tree (F : TreeTransformation) (hF : Consistent F) : ∀ᵐ D ∂(μZ F hF), IsTreeRel D := by
  have : ∀ᵐ D ∂(μZ F hF), ∀ K : Finset ℕ,
      IsTreeRel (fun a b c : ↥K => D (ιK K a) (ιK K b) (ιK K c)) := by
    rw [ae_all_iff]
    intro K
    rw [ae_iff]
    have e := cylZ F hF K (ιK K) (TK K) (fun a b c => rfl) {R | ¬ IsTreeRel R}
    simp only [Set.mem_ofPred_eq] at e
    rw [e, PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete, PMF.support_map]
    rw [Set.disjoint_left]
    rintro _ ⟨P, _, rfl⟩ hP
    exact hP P.2
  filter_upwards [this] with D hD
  exact tree_of_K D hD

theorem inv (F : TreeTransformation) (hF : Consistent F) : IsAutInvariant (μZ F hF) := by
  intro g hg
  have hg' : g⁻¹ ∈ AutF := inv_mem hg
  have hact : Measurable (actRel g) := by unfold actRel; fun_prop
  haveI := prob F hF
  have hlim : IsProjectiveLimit (α := fun _ : ℕ × ℕ × ℕ => Bool)
      (((μZ F hF).map (actRel g)).map Ψ) (PF F) := by
    intro I
    haveI : IsProbabilityMeasure ((μZ F hF).map (actRel g)) :=
      Measure.isProbabilityMeasure_map hact.aemeasurable
    ext X _
    have hc := cov_coords I
    rw [Measure.map_apply (Finset.measurable_restrict _) MeasurableSet.of_discrete,
      Measure.map_apply Ψ_meas ((Finset.measurable_restrict _) MeasurableSet.of_discrete),
      Measure.map_apply hact (Ψ_meas ((Finset.measurable_restrict _) MeasurableSet.of_discrete)),
      indep F hF hc, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    let x : ↥(coords I) ↪ Z := (ιK (coords I)).trans (g⁻¹ : Equiv.Perm Z).toEmbedding
    have hT : ∀ a b c, (TK (coords I)).1 a b c = fraisseRel (x a) (x b) (x c) := by
      intro a b c
      exact (hg' _ _ _).symm
    have e := cylZ F hF (coords I) x (TK (coords I)) hT (gmap I (coords I) hc ⁻¹' X)
    exact e
  have h1 : ((μZ F hF).map (actRel g)).map Ψ = μ0 F hF := hlim.unique (μ0_lim F hF)
  calc (μZ F hF).map (actRel g) = (((μZ F hF).map (actRel g)).map Ψ).map Φ := by
        rw [Measure.map_map Φ_meas Ψ_meas]
        have : Φ ∘ Ψ = id := funext Φ_Ψ
        rw [this, Measure.map_id]
    _ = μZ F hF := by rw [h1]; rfl

end PhyloCSP.IEAux

open PhyloCSP in
theorem solution (F : TreeTransformation) (hF : Consistent F) :
    ∃ μ : MeasureTheory.Measure (Z → Z → Z → Bool), IsTransformationOfF μ ∧ IsAutInvariant μ ∧
      ∀ (S : Finset ℕ) (x : ↥S ↪ Z) (T : Pattern ↥S),
        (∀ a b c, T.1 a b c = fraisseRel (x a) (x b) (x c)) →
        ∀ R : Pattern ↥S,
          μ {D | ∀ a b c, D (x a) (x b) (x c) = R.1 a b c} = F.law S T R := by
  refine ⟨IEAux.μZ F hF, ⟨IEAux.prob F hF, IEAux.ae_tree F hF⟩, IEAux.inv F hF, ?_⟩
  intro S x T hT R
  have hset : {D : Z → Z → Z → Bool | ∀ a b c, D (x a) (x b) (x c) = R.1 a b c} =
      {D | (fun a b c => D (x a) (x b) (x c)) ∈ ({R.1} : Set (↥S → ↥S → ↥S → Bool))} := by
    ext D
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h; funext a b c; exact h a b c
    · intro h a b c; exact congrFun (congrFun (congrFun h a) b) c
  rw [hset, IEAux.cylZ F hF S x T hT,
    PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete
      MeasurableSet.of_discrete]
  have : (Subtype.val ⁻¹' ({R.1} : Set (↥S → ↥S → ↥S → Bool)) : Set (Pattern ↥S)) = {R} := by
    ext P; simp [Subtype.ext_iff]
  rw [this, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.of_discrete)]
