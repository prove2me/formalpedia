-- Prove2me | solution 1 for P06_MajorityBinaryProjections
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T22:15:32.226949+00:00
-- url     : https://prove2.me/submissions/8092b248-424a-447e-a20f-efa5e065a197

import Definitions.hex_c6.hex_31.Def_P06_MajorityBinaryModel

namespace MajorityBinary
variable {ι : Type} {R : Rel ι}

private theorem majority_two (a b c d : Bool) :
    (a = d ∧ b = d) ∨ (a = d ∧ c = d) ∨ (b = d ∧ c = d) → maj a b c = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Match any selected coordinates simultaneously, using three smaller witnesses. -/
theorem extendOn (h : Closed R) {x : Row ι} (hx : Compatible R x) (s : Finset ι) :
    ∃ y, R y ∧ ∀ i ∈ s, y i = x i := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases big : 2 < s.card
    · obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp big
      obtain ⟨u,hu,eu⟩ := ih (s.erase a) (Finset.erase_ssubset ha)
      obtain ⟨v,hv,ev⟩ := ih (s.erase b) (Finset.erase_ssubset hb)
      obtain ⟨w,hw,ew⟩ := ih (s.erase c) (Finset.erase_ssubset hc)
      refine ⟨combine u v w, h u v w hu hv hw, ?_⟩
      intro i hi
      apply majority_two
      by_cases ia : i = a
      · subst i
        exact Or.inr (Or.inr ⟨ev _ (Finset.mem_erase.mpr ⟨ab, hi⟩),
          ew _ (Finset.mem_erase.mpr ⟨ac, hi⟩)⟩)
      have ua := eu i (Finset.mem_erase.mpr ⟨ia,hi⟩)
      by_cases ib : i = b
      · subst i
        exact Or.inr (Or.inl ⟨ua, ew _ (Finset.mem_erase.mpr ⟨bc,hi⟩)⟩)
      exact Or.inl ⟨ua, ev i (Finset.mem_erase.mpr ⟨ib,hi⟩)⟩
    · have sizes : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
      rcases sizes with e | e | e
      · obtain ⟨y,hy⟩ := hx.1
        exact ⟨y,hy,by simp [Finset.card_eq_zero.mp e]⟩
      · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp e
        obtain ⟨y,hy,ey⟩ := hx.2.1 a
        exact ⟨y,hy,by simpa using ey⟩
      · obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp e
        obtain ⟨y,hy,ea,eb⟩ := hx.2.2 a b
        exact ⟨y,hy,by simp [ea,eb]⟩

theorem reconstruct [Fintype ι] (h : Closed R) : Reconstructs R := by
  intro x
  constructor
  · intro hx
    exact ⟨⟨x,hx⟩, fun _ => ⟨x,hx,rfl⟩, fun _ _ => ⟨x,hx,rfl,rfl⟩⟩
  · intro hx
    obtain ⟨y,hy,he⟩ := extendOn h hx Finset.univ
    have e : y = x := funext fun i => he i (Finset.mem_univ i)
    exact e ▸ hy

private theorem lit_maj (x y z : Row ι) (l : Slot ι) :
    lit (combine x y z) l = maj (lit x l) (lit y l) (lit z l) := by
  rcases l with _ | ⟨i,b⟩
  · rfl
  · simp only [lit, combine]
    cases x i <;> cases y i <;> cases z i <;> cases b <;> rfl

private theorem or_maj : ∀ a b c d e f : Bool,
    (a || d) = true → (b || e) = true → (c || f) = true →
    (maj a b c || maj d e f) = true := by decide

theorem closed_of_definable (h : Definable R) : Closed R := by
  obtain ⟨F,hF⟩ := h
  intro x y z hx hy hz
  apply (hF _).mpr
  intro c hc
  unfold eval
  rw [lit_maj, lit_maj]
  exact or_maj _ _ _ _ _ _ ((hF x).mp hx c hc) ((hF y).mp hy c hc) ((hF z).mp hz c hc)

variable [Fintype ι] [DecidableEq ι] [DecidablePred R]

private theorem witness {x : Row ι} (h : Models (canonical R) x) (c : Clause ι)
    (hc : eval x c = false) : ∃ y, R y ∧ eval y c = false := by
  by_contra hn
  have mem : c ∈ canonical R := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro y hy
    cases he : eval y c with
    | true => rfl
    | false => exact (hn ⟨y,hy,he⟩).elim
  exact Bool.false_ne_true (hc.symm.trans (h c mem))

theorem canonical_iff (x : Row ι) : Models (canonical R) x ↔ Compatible R x := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨y,hy,_⟩ := witness h (none,none) rfl
      exact ⟨y,hy⟩
    · intro i
      obtain ⟨y,hy,he⟩ := witness h (some (i,x i),none) (by simp [eval,lit])
      exact ⟨y,hy,by simpa [eval,lit] using he⟩
    · intro i j
      obtain ⟨y,hy,he⟩ := witness h (some (i,x i),some (j,x j)) (by simp [eval,lit])
      exact ⟨y,hy,by simpa [eval,lit] using he⟩
  · intro hx c hc
    have valid := (Finset.mem_filter.mp hc).2
    rcases c with ⟨_ | ⟨i,b⟩, _ | ⟨j,d⟩⟩
    · obtain ⟨y,hy⟩ := hx.1
      exact valid y hy
    · obtain ⟨y,hy,e⟩ := hx.2.1 j
      simpa only [eval,lit,e] using valid y hy
    · obtain ⟨y,hy,e⟩ := hx.2.1 i
      simpa only [eval,lit,e] using valid y hy
    · obtain ⟨y,hy,ei,ej⟩ := hx.2.2 i j
      simpa only [eval,lit,ei,ej] using valid y hy

end MajorityBinary

open MajorityBinary

theorem solution : MajorityBinary.Statement := by
  classical
  have build {ι : Type} [Fintype ι] {R : Rel ι} (h : Reconstructs R) : Definable R :=
    ⟨canonical R, fun x => (h x).trans (canonical_iff x).symm⟩
  refine ⟨fun R => ⟨reconstruct, fun h => closed_of_definable (build h)⟩,
    fun R => ⟨fun h => build (reconstruct h), closed_of_definable⟩, ?_⟩
  intro ι _ _ R _
  exact ⟨canonical_iff, fun_iff R⟩
where
  fun_iff {ι : Type} [Fintype ι] [DecidableEq ι] (R : Rel ι) [DecidablePred R] :
      Closed R ↔ ∀ x, R x ↔ Models (canonical R) x :=
    ⟨fun h x => (reconstruct h x).trans (canonical_iff x).symm,
      fun h => closed_of_definable ⟨canonical R,h⟩⟩

#print axioms MajorityBinary.extendOn
#print axioms MajorityBinary.canonical_iff
#print axioms MajorityBinary.closed_of_definable
#print axioms solution
