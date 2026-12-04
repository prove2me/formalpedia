-- Prove2me | solution 1 for MinModulusMission.antipodal_sumset_cardinality_and_deficit_convolution
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-10-18T21:44:26.764818+00:00
-- url     : https://prove2.me/submissions/185af49f-9119-4127-a650-70334f8c04da

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic.NormNum
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
open Finset
open scoped Classical Pointwise
namespace AntipodalExportCover
variable {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [DecidableEq G]

noncomputable def cover (g : ι → G) (A : Finset ι) (d : ℕ) : Finset G :=
  (univ : Finset (Sym A d)).image (fun s => (s.val.map (fun i => g i.val)).sum)

theorem mem_cover (g : ι → G) (A : Finset ι) (d : ℕ) (x : G) :
    x ∈ cover g A d ↔ ∃ s : Multiset ι,
      s.card = d ∧ (∀ i ∈ s, i ∈ A) ∧ (s.map g).sum = x := by
  constructor
  · rintro hx
    obtain ⟨s, _, rfl⟩ := mem_image.mp hx
    refine ⟨s.val.map Subtype.val, ?_, ?_, ?_⟩
    · simpa using s.property
    · intro i hi
      obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hi
      exact j.property
    · simp [Multiset.map_map, Function.comp_def]
  · rintro ⟨s, hs, hA, rfl⟩
    let t : Multiset A := s.attach.map (fun i => ⟨i.val, hA i.val i.property⟩)
    have ht : t.card = d := by simpa [t] using hs
    apply mem_image.mpr
    refine ⟨⟨t, ht⟩, mem_univ _, ?_⟩
    simp [t, Multiset.map_map, Function.comp_def]

theorem cover_as_multiset {n : ℕ} {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] (g : Fin n → G) (d : ℕ) :
    cover g univ d=univ.filter (fun x =>
      ∃ s : Multiset (Fin n),s.card=d ∧ (s.map g).sum=x) := by
  ext x
  simp only [mem_cover,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨s,hs,_,he⟩
    exact ⟨s,hs,he⟩
  · rintro ⟨s,hs,he⟩
    exact ⟨s,hs,fun _ _ => True.intro,he⟩
end AntipodalExportCover
namespace AntipodalExportInvolution
open Finset
variable {G : Type*} [AddCommGroup G] [Fintype G] [IsAddCyclic G]

theorem unique_nonzero_involution (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)
    (hx2 : 2 • x = 0) (hy2 : 2 • y = 0) : x = y := by
  classical
  by_contra hxy
  have hsub : ({0, x, y} : Finset G) ⊆ univ.filter (fun z => 2 • z = 0) := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp [hx2, hy2]
  have hc := card_le_card hsub
  have hb := IsAddCyclic.card_nsmul_eq_zero_le (α := G) (n := 2) (by omega)
  have hthree : ({0, x, y} : Finset G).card = 3 := by
    simp [hxy, Ne.symm hx, Ne.symm hy]
  omega

end AntipodalExportInvolution
open AntipodalExportCover
namespace AntipodalCover
variable {G : Type*} [AddCommGroup G] [Fintype G] [IsAddCyclic G] [DecidableEq G]

noncomputable def paired (A : Finset G) (T : G) : Finset G :=
  (A.image (fun x => 2 • x)).filter (fun y =>
    ∃ x ∈ A, 2 • x=y ∧ x+T∈A)

theorem double_eq_iff (T : G) (hT : T≠0) (hT2 : 2 • T=0) (x y : G) :
    2 • x=2 • y ↔ x=y ∨ x=y+T := by
  constructor
  · intro h
    by_cases he : x=y
    · exact Or.inl he
    · right
      have hz : 2 • (x-y)=0 := by rw [smul_sub,h,sub_self]
      have heq := AntipodalExportInvolution.unique_nonzero_involution (x-y) T
        (sub_ne_zero.mpr he) hT hz hT2
      exact sub_eq_iff_eq_add.mp heq |>.trans (add_comm T y)
  · rintro (rfl | rfl)
    · rfl
    · simp [smul_add,hT2]

theorem card_eq_image_add_paired (A : Finset G) (T : G)
    (hT : T≠0) (hT2 : 2 • T=0) :
    A.card=(A.image (fun x => 2 • x)).card+(paired A T).card := by
  have hf (y : G) (hy : y∈A.image (fun x => 2 • x)) :
      (A.filter (fun x => 2 • x=y)).card=1+(if y∈paired A T then 1 else 0) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have hxt : x≠x+T := by
      intro h
      have : T=0 := by simpa using (add_left_cancel (show x+T=x+0 by simpa using h.symm))
      exact hT this
    have hp : 2 • x∈paired A T ↔ x+T∈A := by
      constructor
      · rintro hy
        obtain ⟨z,hz,hzx,hzt⟩ := (mem_filter.mp hy).2
        rcases (double_eq_iff T hT hT2 z x).mp hzx with rfl | rfl
        · exact hzt
        · exact hz
      · intro h
        exact mem_filter.mpr ⟨mem_image.mpr ⟨x,hx,rfl⟩,x,hx,rfl,h⟩
    by_cases ht : x+T∈A
    · have he : A.filter (fun z => 2 • z=2 • x)={x,x+T} := by
        ext z
        simp only [mem_filter,mem_insert,mem_singleton]
        constructor
        · rintro ⟨_,hz⟩
          exact (double_eq_iff T hT hT2 z x).mp hz
        · intro hz
          exact ⟨hz.elim (fun he => he ▸ hx) (fun he => he ▸ ht),
            (double_eq_iff T hT hT2 z x).mpr hz⟩
      rw [he]
      simp [hxt,hp,ht]
    · have he : A.filter (fun z => 2 • z=2 • x)={x} := by
        ext z
        simp only [mem_filter,mem_singleton]
        constructor
        · rintro ⟨hz,he⟩
          exact ((double_eq_iff T hT hT2 z x).mp he).resolve_right
            (fun heq => ht (heq ▸ hz))
        · rintro rfl
          exact ⟨hx,rfl⟩
      rw [he]
      simp [hp,ht]
  calc
    A.card=∑ y∈A.image (fun x => 2 • x),(A.filter (fun x => 2 • x=y)).card :=
      card_eq_sum_card_fiberwise fun _ hx => mem_image_of_mem _ hx
    _ = ∑ y∈A.image (fun x => 2 • x),(1+(if y∈paired A T then 1 else 0)) :=
      sum_congr rfl hf
    _ = _ := by
      rw [sum_add_distrib]
      have he : (A.image (fun x => 2 • x)).filter (fun y => y∈paired A T)=paired A T := by
        exact filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset _ _))
      simp only [sum_const,smul_eq_mul,mul_one]
      rw [← sum_filter]
      simp [he]

variable {n : ℕ}

theorem image_double_cover (g : Fin n → G) (d : ℕ) :
    (cover g univ d).image (fun x => 2 • x)=
      cover (fun i => 2 • g i) univ d := by
  ext y
  simp only [mem_image,mem_cover]
  constructor
  · rintro ⟨x,⟨s,hs,hmem,rfl⟩,rfl⟩
    refine ⟨s,hs,hmem,?_⟩
    simp only [← Multiset.sum_map_nsmul]
  · rintro ⟨s,hs,hmem,rfl⟩
    refine ⟨(s.map g).sum,⟨s,hs,hmem,rfl⟩,?_⟩
    simp only [← Multiset.sum_map_nsmul]

theorem add_atom_mem_cover (g : Fin n → G) (d : ℕ) (x : G)
    (hx : x∈cover g univ d) (a : Fin n) : x+g a∈cover g univ (d+1) := by
  obtain ⟨s,hs,_,rfl⟩ := (mem_cover g univ d x).mp hx
  apply (mem_cover g univ (d+1) _).mpr
  refine ⟨a::ₘs,by simp [hs],fun _ _ => mem_univ _,?_⟩
  simp [add_comm]

theorem previous_cover_subset_paired (g : Fin n → G) (T : G)
    (a b : Fin n) (ha : g a=0) (hb : g b=T) (d : ℕ) :
    cover (fun i => 2 • g i) univ d ⊆ paired (cover g univ (d+1)) T := by
  intro y hy
  rw [← image_double_cover] at hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have hxa : x∈cover g univ (d+1) := by
    simpa [ha] using add_atom_mem_cover g d x hx a
  have hxb : x+T∈cover g univ (d+1) := by
    simpa [hb] using add_atom_mem_cover g d x hx b
  exact mem_filter.mpr ⟨mem_image.mpr ⟨x,hxa,rfl⟩,x,hxa,rfl,hxb⟩

noncomputable def extra (g : Fin n → G) (T : G) (d : ℕ) : Finset G :=
  paired (cover g univ (d+1)) T \ cover (fun i => 2 • g i) univ d

/-- A cardinal identity at every degree, without validity or a central-degree
restriction. The last term counts the previously unaccounted paired fibres. -/
theorem cover_card_decomposition (g : Fin n → G) (T : G)
    (hT : T≠0) (hT2 : 2 • T=0) (a b : Fin n)
    (ha : g a=0) (hb : g b=T) (d : ℕ) :
    (cover g univ (d+1)).card=
      (cover (fun i => 2 • g i) univ (d+1)).card+
      (cover (fun i => 2 • g i) univ d).card+(extra g T d).card := by
  have hp := card_sdiff_add_card_eq_card
    (previous_cover_subset_paired g T a b ha hb d)
  have hc := card_eq_image_add_paired (cover g univ (d+1)) T hT hT2
  rw [image_double_cover] at hc
  change (extra g T d).card+_=_ at hp
  omega

noncomputable def deficit (g : Fin n → G) (dimension d : ℕ) : ℤ :=
  (cover g univ (d+1)).card-(cover g univ d).card-dimension.choose (d+1)

/-- The exact correction to Pascal's recurrence for the two consecutive
growth deficits of the contracted tuple. -/
theorem deficit_convolution (g : Fin n → G) (T : G)
    (hT : T≠0) (hT2 : 2 • T=0) (a b : Fin n)
    (ha : g a=0) (hb : g b=T) (d : ℕ) :
    deficit g n (d+1)=
      deficit (fun i => 2 • g i) (n-1) (d+1)+
      deficit (fun i => 2 • g i) (n-1) d+
      (extra g T (d+1)).card-(extra g T d).card := by
  have hpos : 1≤n := Nat.succ_le_iff.mpr (Nat.zero_lt_of_lt a.isLt)
  have hn : n-1+1=n := by omega
  have hc : n.choose (d+2)=(n-1).choose (d+1)+(n-1).choose (d+2) := by
    simpa only [Nat.succ_eq_add_one,hn] using Nat.choose_succ_succ (n-1) (d+1)
  have h0 := cover_card_decomposition g T hT hT2 a b ha hb d
  have h1 := cover_card_decomposition g T hT hT2 a b ha hb (d+1)
  have hz0 : ((cover g univ (d+1)).card : ℤ)=
      (cover (fun i => 2 • g i) univ (d+1)).card+
      (cover (fun i => 2 • g i) univ d).card+(extra g T d).card := by exact_mod_cast h0
  have hz1 : ((cover g univ (d+1+1)).card : ℤ)=
      (cover (fun i => 2 • g i) univ (d+1+1)).card+
      (cover (fun i => 2 • g i) univ (d+1)).card+(extra g T (d+1)).card := by exact_mod_cast h1
  have hzc : (n.choose (d+2) : ℤ)=(n-1).choose (d+1)+(n-1).choose (d+2) := by exact_mod_cast hc
  simp only [deficit,show d+1+1=d+2 from by omega] at *
  omega

theorem degree_growth_of_contracted_growth (g : Fin n → G) (T : G)
    (hT : T≠0) (hT2 : 2 • T=0) (a b : Fin n)
    (ha : g a=0) (hb : g b=T) (d : ℕ)
    (hfirst : (cover (fun i => 2 • g i) univ d).card+(n-1).choose (d+1)≤
      (cover (fun i => 2 • g i) univ (d+1)).card)
    (hsecond : (cover (fun i => 2 • g i) univ (d+1)).card+(n-1).choose (d+2)≤
      (cover (fun i => 2 • g i) univ (d+2)).card)
    (hextra : (extra g T d).card≤(extra g T (d+1)).card) :
    (cover g univ (d+1)).card+n.choose (d+2)≤(cover g univ (d+2)).card := by
  have hpos : 1≤n := Nat.succ_le_iff.mpr (Nat.zero_lt_of_lt a.isLt)
  have hn : n-1+1=n := by omega
  have hc : n.choose (d+2)=(n-1).choose (d+1)+(n-1).choose (d+2) := by
    simpa only [Nat.succ_eq_add_one,hn] using Nat.choose_succ_succ (n-1) (d+1)
  have h0 := cover_card_decomposition g T hT hT2 a b ha hb d
  have h1 := cover_card_decomposition g T hT hT2 a b ha hb (d+1)
  have he : d+1+1=d+2 := by omega
  rw [he] at h1
  omega

theorem sum_choose_succ (m d : ℕ) :
    (∑ j∈range (d+2),(m+1).choose j)=
      (∑ j∈range (d+2),m.choose j)+(∑ j∈range (d+1),m.choose j) := by
  induction d with
  | zero => simp [sum_range_succ,Nat.add_assoc]
  | succ d ih =>
    have hc : (m+1).choose (d+2)=m.choose (d+1)+m.choose (d+2) :=
      Nat.choose_succ_succ m (d+1)
    have he : d+1+2=d+2+1 := by omega
    rw [he,sum_range_succ (fun j => (m+1).choose j) (d+2),
      sum_range_succ (fun j => m.choose j) (d+2),ih]
    have hs := sum_range_succ (fun j => m.choose j) (d+1)
    omega

noncomputable def cumulativeDeficit (g : Fin n → G) (dimension d : ℕ) : ℤ :=
  (∑ j∈range (d+1),dimension.choose j : ℕ)-(cover g univ d).card

/-- Cumulative deficits subtract the nonnegative residual itself, avoiding
any assumption on how that residual changes between adjacent degrees. -/
theorem cumulative_deficit_convolution (g : Fin n → G) (T : G)
    (hT : T≠0) (hT2 : 2 • T=0) (a b : Fin n)
    (ha : g a=0) (hb : g b=T) (d : ℕ) :
    cumulativeDeficit g n (d+1)=
      cumulativeDeficit (fun i => 2 • g i) (n-1) (d+1)+
      cumulativeDeficit (fun i => 2 • g i) (n-1) d-(extra g T d).card := by
  have hpos : 1≤n := Nat.succ_le_iff.mpr (Nat.zero_lt_of_lt a.isLt)
  have hn : n-1+1=n := by omega
  have hsum := sum_choose_succ (n-1) d
  rw [hn] at hsum
  have hs : ((∑ j∈range (d+2),n.choose j : ℕ) : ℤ)=
      (∑ j∈range (d+2),(n-1).choose j : ℕ)+(∑ j∈range (d+1),(n-1).choose j : ℕ) := by
    exact_mod_cast hsum
  have hc := cover_card_decomposition g T hT hT2 a b ha hb d
  have hcz : ((cover g univ (d+1)).card : ℤ)=
      (cover (fun i => 2 • g i) univ (d+1)).card+
      (cover (fun i => 2 • g i) univ d).card+(extra g T d).card := by exact_mod_cast hc
  simp only [cumulativeDeficit,show d+1+1=d+2 from by omega]
  omega

end AntipodalCover

theorem solution
    (n N : ℕ) [NeZero N] (g : Fin n → ZMod N)
    (T : ZMod N) (hT : T ≠ 0) (hT2 : 2 • T = 0)
    (a b : Fin n) (ha : g a = 0) (hb : g b = T) :
    let C : ℕ → Finset (ZMod N) := fun d => Finset.univ.filter (fun x =>
      ∃ s : Multiset (Fin n), s.card = d ∧ (s.map g).sum = x)
    let D : ℕ → Finset (ZMod N) := fun d => Finset.univ.filter (fun y =>
      ∃ s : Multiset (Fin n), s.card = d ∧ (s.map (fun i => 2 • g i)).sum = y)
    let E : ℕ → Finset (ZMod N) := fun d =>
      (D (d+1)).filter (fun y => ∃ x ∈ C (d+1), 2 • x = y ∧ x+T ∈ C (d+1)) \ D d
    (∀ d : ℕ, (C (d+1)).card = (D (d+1)).card + (D d).card + (E d).card) ∧
    (∀ d : ℕ,
      ((C (d+2)).card : ℤ) - (C (d+1)).card - n.choose (d+2) =
        (((D (d+2)).card : ℤ) - (D (d+1)).card - (n-1).choose (d+2)) +
        (((D (d+1)).card : ℤ) - (D d).card - (n-1).choose (d+1)) +
        (E (d+1)).card - (E d).card) ∧
    (∀ d : ℕ,
      ((∑ j ∈ Finset.range (d+2), n.choose j : ℕ) : ℤ) - (C (d+1)).card =
        (((∑ j ∈ Finset.range (d+2), (n-1).choose j : ℕ) : ℤ) - (D (d+1)).card) +
        (((∑ j ∈ Finset.range (d+1), (n-1).choose j : ℕ) : ℤ) - (D d).card) -
        (E d).card) := by
  dsimp only
  simp only [← AntipodalExportCover.cover_as_multiset]
  refine ⟨?_,?_,?_⟩
  · intro d
    simpa only [AntipodalCover.extra,AntipodalCover.paired,
      AntipodalCover.image_double_cover] using
      AntipodalCover.cover_card_decomposition g T hT hT2 a b ha hb d
  · intro d
    simpa only [AntipodalCover.deficit,AntipodalCover.extra,AntipodalCover.paired,
      AntipodalCover.image_double_cover,Nat.add_assoc] using
      AntipodalCover.deficit_convolution g T hT hT2 a b ha hb d
  · intro d
    simpa only [AntipodalCover.cumulativeDeficit,AntipodalCover.extra,AntipodalCover.paired,
      AntipodalCover.image_double_cover,Nat.add_assoc] using
      AntipodalCover.cumulative_deficit_convolution g T hT hT2 a b ha hb d

#print axioms solution
