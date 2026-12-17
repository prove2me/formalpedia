-- Prove2me | solution 1 for OrientedLatticeShift.plane_lower
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-17T04:37:22.15163+00:00
-- url     : https://prove2.me/submissions/b2d78f77-5aa1-4ba5-b670-33bca51c101f

import Definitions.hex_3e.hex_e7.Def_OrientedLatticeShift
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open Set TopologicalSpace

namespace OrientedLatticeShift
namespace Grid

variable {d : ℕ}

/-- The integer sup metric. -/
def δ (g h : Lattice d) : ℕ := Finset.univ.sup fun i => (g i - h i).natAbs

theorem δ_le {g h : Lattice d} {r : ℕ} :
    δ g h ≤ r ↔ ∀ i, (g i - h i).natAbs ≤ r := by
  simp [δ, Finset.sup_le_iff]

@[simp] theorem δ_self (g : Lattice d) : δ g g = 0 := by simp [δ]
theorem δ_comm (g h : Lattice d) : δ g h = δ h g := by
  unfold δ
  congr 1
  funext i
  omega

theorem δ_triangle (g h k : Lattice d) : δ g k ≤ δ g h + δ h k := by
  apply δ_le.mpr
  intro i
  have e := δ_le.mp (le_refl (δ g h)) i
  have f := δ_le.mp (le_refl (δ h k)) i
  omega

@[simp] theorem δ_add (g h k : Lattice d) : δ (g + k) (h + k) = δ g h := by
  simp [δ]

@[simp] theorem δ_sub (g h : Lattice d) : δ (g - h) 0 = δ g h := by
  simp [δ]

@[simp] theorem δ_zero_sub (g h : Lattice d) : δ 0 (g - h) = δ g h := by
  rw [δ_comm,δ_sub]

abbrev Ball (d r : ℕ) := {g : Lattice d // δ g 0 ≤ r}

instance ballFinite (r : ℕ) : Finite (Ball d r) := by
  let f : Ball d r → Fin d → Fin (2*r+1) := fun v i =>
    ⟨(v.val i + r).toNat, by
      have hi := δ_le.mp v.property i
      rw [Pi.zero_apply] at hi
      omega⟩
  apply Finite.of_injective f
  intro g h he
  apply Subtype.ext
  funext i
  have hg := δ_le.mp g.property i
  have hh := δ_le.mp h.property i
  have e : (g.val i + r).toNat = (h.val i + r).toNat := congrArg Fin.val (congrFun he i)
  rw [Pi.zero_apply] at hg hh
  omega

theorem δ_neg (g : Lattice d) : δ (-g) 0 = δ g 0 := by simp [δ]

theorem δ_plus (g h : Lattice d) : δ (g+h) 0 ≤ δ g 0 + δ h 0 := by
  have e := δ_triangle (g+h) h 0
  rw [show δ (g+h) h = δ g 0 by simpa using δ_add g 0 h] at e
  exact e

end Grid
end OrientedLatticeShift

open Set OrientedLatticeShift.Grid

namespace OrientedLatticeShift
namespace Coding

variable {d r : ℕ}

abbrev Raw (d : ℕ) := Lattice d → Lattice d → Fin 16

def view (g : Lattice d) (w : Raw d) : Raw d := fun s p => w s (p+g)

theorem view_add (g h : Lattice d) (w : Raw d) :
    view g (view h w) = view (g+h) w := by
  funext s p
  simp [view,add_assoc]

@[simp] theorem view_zero (w : Raw d) : view 0 w = w := by
  funext s p
  simp [view]

def Proper (r : ℕ) (w : Raw d) : Prop :=
  ∀ s : Lattice d, s ≠ 0 → δ s 0 ≤ r → ∀ p : Lattice d, w s p ≠ w s (p+s)

theorem Proper.mono {w : Raw d} (hw : Proper r w) {b : ℕ} (hb : b ≤ r) :
    Proper b w := fun _ h e => hw _ h (e.trans hb)

theorem Proper.at_view {w : Raw d} (hw : Proper r w) (g : Lattice d) :
    Proper r (view g w) := by
  intro s hs h p
  simp only [view, add_right_comm p s g]
  exact hw s hs h _

def Same (b : ℕ) (w z : Raw d) : Prop :=
  ∀ s p, δ p 0 ≤ b → w s p = z s p

theorem Same.mono {w z : Raw d} (e : Same r w z) {b : ℕ} (hb : b ≤ r) :
    Same b w z := fun _ _ h => e _ _ (h.trans hb)

theorem Same.at_view {w z : Raw d} {g : Lattice d} {b : ℕ}
    (e : Same r w z) (h : b + δ g 0 ≤ r) : Same b (view g w) (view g z) := by
  intro s p hp
  apply e
  have := δ_plus p g
  omega

def Local {α : Sort*} (f : Raw d → α) : Prop :=
  ∃ b : ℕ, ∀ w z, Same b w z → f w = f z

theorem Local.const {α : Sort*} (a : α) : Local (fun _ : Raw d => a) :=
  ⟨0,fun _ _ _ => rfl⟩

theorem Local.map {α β : Sort*} {f : Raw d → α} (h : Local f) (p : α → β) :
    Local (fun w => p (f w)) := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,fun w z e => congrArg p (hb w z e)⟩

theorem Local.pair {α β γ : Sort*} {f : Raw d → α} {g : Raw d → β}
    (h : Local f) (k : Local g) (p : α → β → γ) :
    Local (fun w => p (f w) (g w)) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a+b, fun w z e => by dsimp only; rw [ha w z (e.mono (by omega)),hb w z (e.mono (by omega))]⟩

theorem Local.at_view {α : Sort*} {f : Raw d → α} (h : Local f) (g : Lattice d) :
    Local (fun w => f (view g w)) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a+δ g 0,fun w z e => ha _ _ (e.at_view (le_refl _))⟩

def Sees (r : ℕ) (A : Raw d → Prop) (w : Raw d) : Prop :=
  ∃ g, δ g 0 ≤ r ∧ A (view g w)

theorem Local.sees {A : Raw d → Prop} (h : Local A) (r : ℕ) : Local (Sees r A) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a+r,?_⟩
  intro w z e
  apply propext
  constructor <;> rintro ⟨g,hg,h⟩
  · exact ⟨g,hg,(ha _ _ (e.at_view (g := g) (by omega))) ▸ h⟩
  · exact ⟨g,hg,(ha _ _ (e.at_view (g := g) (by omega))).symm ▸ h⟩

def Separated (r : ℕ) (A : Raw d → Prop) : Prop :=
  ∀ w, Proper r w → A w → ∀ g, δ g 0 ≤ r → A (view g w) → g = 0

def label (r : ℕ) (w : Raw d) (g : Ball d r) : Fin 16 := w g.val 0

theorem label_local (d r : ℕ) : Local (@label d r) :=
  ⟨0,fun w z h => funext fun g => h _ _ (by simp)⟩

theorem label_sep (i : Ball d r → Fin 16) :
    Separated r (fun w => label r w = i) := by
  intro w hw h g hg h'
  by_contra he
  have e := congrFun (Eq.trans h (Eq.symm h')) (⟨g,hg⟩ : Ball d r)
  exact hw g he hg 0 e

/-- A finite greedy construction relative to an arbitrary local predicate. -/
theorem local_net (r : ℕ) {U : Raw d → Prop} (hu : Local U) :
    ∃ A : Raw d → Prop, Local A ∧ (∀ w, A w → U w) ∧ Separated r A ∧
      ∀ w, Proper r w → U w → Sees r A w := by
  classical
  let _ := Fintype.ofFinite (Ball d r)
  suffices ∀ s : Finset (Ball d r → Fin 16),
      ∃ A : Raw d → Prop, Local A ∧ (∀ w, A w → U w) ∧ Separated r A ∧
        ∀ w, Proper r w → U w → label r w ∈ s → Sees r A w by
    obtain ⟨A,ha,hb,hc,he⟩ := this Finset.univ
    exact ⟨A,ha,hb,hc,fun w hw h => he w hw h (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => False, Local.const _, fun _ h => h.elim,fun _ _ h => h.elim,
      fun _ _ _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert i s _ ih =>
    obtain ⟨A,ha,hb,hc,he⟩ := ih
    let B (w : Raw d) := A w ∨ ((U w ∧ label r w = i) ∧ ¬Sees r A w)
    have hl : Local B :=
      ha.pair ((hu.pair (label_local d r) (fun p a => p ∧ a = i)).pair
        (ha.sees r) (fun p q => p ∧ ¬q)) Or
    refine ⟨B,hl,?_,?_,?_⟩
    · rintro w (h|⟨⟨h,_⟩,_⟩)
      · exact hb w h
      · exact h
    · intro w hw x g hg y
      rcases x with x|⟨⟨_,x⟩,ex⟩ <;> rcases y with y|⟨⟨_,y⟩,ey⟩
      · exact hc _ hw x _ hg y
      · exact (ey ⟨-g,by rw [δ_neg]; exact hg,by rw [view_add,neg_add_cancel,view_zero]; exact x⟩).elim
      · exact (ex ⟨g,hg,y⟩).elim
      · exact label_sep i w hw x g hg y
    · intro w hw h hmem
      by_cases e : Sees r A w
      · obtain ⟨g,hg,hh⟩ := e
        exact ⟨g,hg,Or.inl hh⟩
      · have eq : label r w = i := (Finset.mem_insert.mp hmem).resolve_right
          fun t => e (he w hw h t)
        exact ⟨0,by simp,by rw [view_zero]; exact Or.inr ⟨⟨h,eq⟩,e⟩⟩

/-- A local binary code with a syndetic set of unassigned sites. -/
structure Plan (d : ℕ) where
  guard : ℕ
  reach : ℕ
  bit : Raw d → Fin 2
  hole : Raw d → Prop
  bLocal : Local bit
  hLocal : Local hole
  reserve : ∀ w, Proper guard w → Sees reach hole w

def Plan.blank (d : ℕ) : Plan d where
  guard := 0
  reach := 0
  bit := fun _ => 0
  hole := fun _ => True
  bLocal := Local.const _
  hLocal := Local.const _
  reserve := fun _ _ => ⟨0,by simp,trivial⟩

def Plan.Fits (P : Plan d) (w : Raw d) (x : Config d) : Prop :=
  ∀ g, ¬P.hole (view g w) → x g = P.bit (view g w)

def Breaks (s : Lattice d) (b : ℕ) : Set (Config d) :=
  {x | ∃ g : Lattice d, δ g 0 ≤ b ∧ x g ≠ x (g+s)}

theorem clopen_breaks (s : Lattice d) (b : ℕ) : IsClopen (Breaks s b) := by
  rw [show Breaks s b = ⋃ g : Ball d b, {x : Config d | x g.val ≠ x (g.val+s)} by
    ext; simp [Breaks,Ball]]
  apply isClopen_iUnion_of_finite
  intro g
  exact (isClopen_discrete {a : Fin 2 × Fin 2 | a.1 ≠ a.2}).preimage
    (f := fun x : Config d => (x g.val, x (g.val+s)))
    ((continuous_apply g.val).prodMk (continuous_apply (g.val+s)))

def flip (a : Fin 2) : Fin 2 := a+1

theorem flip_ne : ∀ a : Fin 2, flip a ≠ a := by decide

theorem remote (hd : 0 < d) (n : ℕ) : ∃ t : Lattice d, δ t 0 = n := by
  let t : Lattice d := fun _ => n
  refine ⟨t,le_antisymm (δ_le.mpr (by intro i; simp [t])) ?_⟩
  simpa [t] using δ_le.mp (le_refl (δ t 0)) ⟨0,hd⟩

/-- Choose a sparse set A in the holes. At a site of A, force a difference
from its s-neighbor and protect both sites. Near a distant translate of each
marker at least one old hole survives. -/
theorem protect (hd : 0 < d) (P : Plan d) {s : Lattice d} (hs : s ≠ 0) :
    ∃ (Q : Plan d) (b : ℕ), ∀ w x, Proper Q.guard w → Q.Fits w x →
      Proper P.guard w ∧ P.Fits w x ∧ x ∈ Breaks s b := by
  classical
  obtain ⟨t,ht⟩ := remote hd (P.reach + δ s 0 + 1)
  let r := P.reach + δ t 0 + δ s 0
  let b := r + P.reach
  have rs : δ s 0 ≤ r := by unfold r; omega
  obtain ⟨A,ha,hu,hsep,hc⟩ := local_net r P.hLocal
  let U (w : Raw d) := P.hole w ∧ ¬A w ∧ ¬A (view (-s) w)
  let f (w : Raw d) := if A w then flip (P.bit (view s w)) else P.bit w
  have hf : Local f := by
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := P.bLocal
    refine ⟨i+j+δ s 0,?_⟩
    intro w z he
    unfold f
    simp only [hi w z (he.mono (by omega)),hj w z (he.mono (by omega)),
      hj (view s w) (view s z) (he.at_view (by omega))]
  have hl : Local U := P.hLocal.pair (ha.pair (ha.at_view (-s))
    (fun p q => ¬p ∧ ¬q)) And
  have hits (w : Raw d) (hw : Proper (P.guard+r) w) : Sees b A w := by
    obtain ⟨g,hg,h⟩ := P.reserve w (hw.mono (by omega))
    obtain ⟨v,hv,h'⟩ := hc _ ((hw.mono (show r ≤ P.guard+r by omega)).at_view g) h
    rw [view_add] at h'
    exact ⟨v+g,(δ_plus _ _).trans (Nat.add_le_add hv hg),h'⟩
  have kept (w : Raw d) (hw : Proper (P.guard+r) w) : Sees (b+r) U w := by
    obtain ⟨g,hg,h⟩ := hits w hw
    let z := view g w
    have hz : Proper (P.guard+r) z := hw.at_view _
    obtain ⟨v,hv,h'⟩ := P.reserve (view t z) ((hz.mono (by omega)).at_view _)
    rw [view_add] at h'
    have low : δ s 0 < δ (v+t) 0 := by
      have hh := δ_triangle t (v+t) 0
      rw [show δ t (v+t) = δ v 0 by rw [δ_comm]; simpa using δ_add v 0 t] at hh
      omega
    have high : δ (v+t) 0 + δ s 0 ≤ r := by
      have := δ_plus v t
      unfold r
      omega
    refine ⟨(v+t)+g,by have := δ_plus (v+t) g; omega,?_⟩
    rw [← view_add]
    refine ⟨h',?_,?_⟩
    · intro he
      have e := hsep z (hz.mono (by omega)) h _ (show δ (v+t) 0 ≤ r by omega) he
      rw [e,δ_self] at low
      omega
    · intro he
      rw [view_add] at he
      have le : δ (-s+(v+t)) 0 ≤ r := by
        have ht' := δ_plus (-s) (v+t)
        rw [δ_neg] at ht'
        omega
      have e := hsep z (hz.mono (by omega)) h _ le he
      have e' : v+t = s := by symm; rw [← neg_add_eq_zero]; exact e
      rw [e'] at low
      exact lt_irrefl _ low
  let Q : Plan d := ⟨P.guard+r,b+r,f,U,hf,hl,kept⟩
  refine ⟨Q,b,?_⟩
  intro w x hw hx
  change Proper (P.guard+r) w at hw
  change ∀ g, ¬U (view g w) → x g = f (view g w) at hx
  refine ⟨hw.mono (by omega),?_,?_⟩
  · intro g hg
    rw [hx g (fun h => hg h.1)]
    exact if_neg (fun e => hg (hu _ e))
  · obtain ⟨g,hg,h⟩ := hits w hw
    have hsg : ¬A (view (g+s) w) := by
      intro he
      rw [add_comm,← view_add] at he
      exact hs (hsep _ ((hw.mono (by omega)).at_view _) h _ rs he)
    have hn : ¬ U (view (g+s) w) := by
      intro e
      apply e.2.2
      rw [view_add,show -s+(g+s) = g by abel]
      exact h
    refine ⟨g,hg,?_⟩
    rw [hx g (fun e => e.2.1 h),hx (g+s) hn]
    unfold f
    rw [if_pos h,if_neg hsg,view_add,add_comm s g]
    exact flip_ne _

def Reachable (V : Set (Config d)) : Prop :=
  IsClosed V ∧ ∃ P : Plan d, ∀ w x, Proper P.guard w → P.Fits w x → x ∈ V

theorem refine_code (hd : 0 < d) (V : {A : Set (Config d) // Reachable A})
    (s : Lattice d) : ∃ W : {A : Set (Config d) // Reachable A},
      W.val ⊆ V.val ∧ ∀ x ∈ W.val, shift s x = x → s = 0 := by
  by_cases h : s = 0
  · exact ⟨V,Subset.rfl,fun _ _ _ => h⟩
  obtain ⟨hv,P,hp⟩ := V.property
  obtain ⟨Q,b,hq⟩ := protect hd P h
  have he : Reachable (V.val ∩ Breaks s b) := by
    refine ⟨hv.inter (clopen_breaks _ _).1,Q,?_⟩
    intro w x hw hx
    obtain ⟨hw',hx',hb⟩ := hq w x hw hx
    exact ⟨hp w x hw' hx',hb⟩
  refine ⟨⟨_,he⟩, inter_subset_left,?_⟩
  rintro x ⟨_,g,_,hg⟩ e
  exact (hg (congrFun e g).symm).elim

theorem exhaustion (hd : 0 < d) :
    ∃ V : ℕ → Set (Config d), (∀ n, Reachable (V n)) ∧ Antitone V ∧
      ∀ x ∈ ⋂ n, V n, Free x := by
  classical
  obtain ⟨s,hs⟩ := exists_surjective_nat (Lattice d)
  choose next hnext using refine_code hd
  have hstart : Reachable (univ : Set (Config d)) :=
    ⟨isClosed_univ,Plan.blank d,fun _ _ _ _ => mem_univ _⟩
  let F : ℕ → {A : Set (Config d) // Reachable A} :=
    Nat.rec ⟨univ,hstart⟩ fun n A => next A (s n)
  refine ⟨fun n => (F n).val,fun n => (F n).property,
    antitone_nat_of_succ_le (fun n => (hnext (F n) (s n)).1),?_⟩
  intro x hx g e
  obtain ⟨n,rfl⟩ := hs g
  exact (hnext (F n) (s n)).2 x (mem_iInter.mp hx (n+1)) e

end Coding
end OrientedLatticeShift

open Set OrientedLatticeShift.Grid

namespace OrientedLatticeShift
namespace Coding

variable {d k n : ℕ}

def block (n : ℕ) (x : Config d) (g : Ball d n) : Fin 2 := x g.val

theorem block_eq {x y : Config d} :
    block n x = block n y ↔ ∀ g, δ g 0 ≤ n → x g = y g := by
  exact ⟨fun e g h => congrFun e ⟨g,h⟩,fun e => funext fun g => e g g.property⟩

theorem block_open {P : (Ball d n → Fin 2) → Prop} :
    IsOpen {x : Config d | P (block n x)} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  refine ⟨⋂ g : Ball d n, {y : Config d | y g.val = x g.val},?_,?_,
    mem_iInter.mpr fun _ => rfl⟩
  · intro y hy
    have e : block n y = block n x := funext fun g => mem_iInter.mp hy g
    change P (block n y)
    rw [e]
    exact hx
  · exact isOpen_iInter_of_finite fun g =>
      (isOpen_discrete {x g.val}).preimage (f := fun y : Config d => y g.val) (continuous_apply g.val)

def Decides (c : FreePart d → Fin k) (n : ℕ) (p : Ball d n → Fin 2) : Prop :=
  ∀ y z : FreePart d, block n y.val = p → block n z.val = p → c y = c z

def Good (c : FreePart d → Fin k) (n : ℕ) : Set (Config d) :=
  {x | Decides c n (block n x)}

theorem good_mono (c : FreePart d → Fin k) : Monotone (Good c) := by
  intro a b hab x hx y z hy hz
  apply hx y z
  · exact block_eq.mpr fun g h => block_eq.mp hy g (h.trans hab)
  · exact block_eq.mpr fun g h => block_eq.mp hz g (h.trans hab)

theorem good_cover {c : FreePart d → Fin k} (hc : Continuous c) (x : FreePart d) :
    ∃ n, x.val ∈ Good c n := by
  have hop : IsOpen (c ⁻¹' {c x}) := (isOpen_discrete _).preimage hc
  obtain ⟨U,ho,hu⟩ := isOpen_induced_iff.mp hop
  have hx : x.val ∈ U := by
    change x ∈ (Subtype.val ⁻¹' U : Set (FreePart d))
    rw [hu]
    exact rfl
  obtain ⟨I,A,hA,hsub⟩ := isOpen_pi_iff.mp ho _ hx
  let n := I.sup fun g => δ g 0
  have fixed (y : FreePart d) (hy : block n y.val = block n x.val) : c y = c x := by
    change y ∈ c ⁻¹' {c x}
    rw [← hu]
    apply hsub
    intro g hg
    rw [block_eq.mp hy g (Finset.le_sup (f := fun v => δ v 0) hg)]
    exact (hA g hg).2
  exact ⟨n,fun y z hy hz => (fixed _ hy).trans (fixed _ hz).symm⟩

theorem shrink {V : ℕ → Set (Config d)} (hv : ∀ n, IsClosed (V n))
    (hm : Antitone V) {U : Set (Config d)} (ho : IsOpen U)
    (hi : (⋂ n, V n) ⊆ U) : ∃ n, V n ⊆ U := by
  by_contra! h
  have hn (n) : (V n \ U).Nonempty := Set.not_subset.mp (h n)
  have hc (n) : IsClosed (V n \ U) := (hv n).sdiff ho
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => V n \ U) (fun n => sdiff_subset_sdiff (hm (Nat.le_succ n)) Subset.rfl)
      hn (hc 0).isCompact hc
  exact (mem_iInter.mp hx 0).2 (hi (mem_iInter.mpr fun n => (mem_iInter.mp hx n).1))

theorem bounded (hd : 0 < d) {c : FreePart d → Fin k} (hc : Continuous c) :
    ∃ (n : ℕ) (P : Plan d), ∀ w x, Proper P.guard w → P.Fits w x →
      x ∈ Good c n ∧ ∃ y : FreePart d, block (n+1) y.val = block (n+1) x := by
  obtain ⟨V,hv,hm,hf⟩ := exhaustion hd
  have hcl (n) := (hv n).1
  have cover : (⋂ n, V n) ⊆ ⋃ n, Good c n :=
    fun x hx => mem_iUnion.mpr (good_cover hc ⟨x,hf x hx⟩)
  obtain ⟨n,hn⟩ := (isClosed_iInter hcl).isCompact.elim_directed_cover
    (Good c) (fun _ => block_open) cover (good_mono c).directed_le
  let U := {x : Config d | ∃ y : FreePart d, block (n+1) y.val = block (n+1) x}
  have ho : IsOpen U := block_open (P := fun p => ∃ y : FreePart d, block (n+1) y.val = p)
  obtain ⟨b,hb⟩ := shrink hcl hm ((show IsOpen (Good c n) from block_open).inter ho)
    (fun x hx => ⟨hn hx, ⟨⟨x,hf x hx⟩,rfl⟩⟩)
  obtain ⟨P,hP⟩ := (hv b).2
  exact ⟨n,P,fun w x hw hx => hb (hP w x hw hx)⟩

structure Rule (d : ℕ) (R : Fin k → Fin k → Prop) where
  guard : ℕ
  radius : ℕ
  run : Raw d → Fin k
  locality : ∀ w z, Same radius w z → run w = run z
  legal : ∀ w, Proper guard w → ∀ i : Fin d, R (run w) (run (view (basis i) w))

theorem has_free (d : ℕ) : Nonempty (FreePart d) := by
  classical
  refine ⟨⟨fun t => if t = 0 then 1 else 0,?_⟩⟩
  intro g e
  by_contra h
  have a := congrFun e 0
  simp [shift,h] at a

theorem δ_step (i : Fin d) : δ (basis i) 0 ≤ 1 := by
  apply δ_le.mpr
  intro j
  by_cases h : j = i <;> simp [basis,h]

theorem tr_block {x y : Config d} (h : block (n+1) x = block (n+1) y) (i : Fin d) :
    block n (shift (basis i) x) = block n (shift (basis i) y) := by
  apply block_eq.mpr
  intro g hg
  exact block_eq.mp h _ ((δ_plus _ _).trans (Nat.add_le_add hg (δ_step i)))

/-- Finite local transfer. The input variables separate a displacement from
every one of its translates. There is no freeness restriction beyond the
finite list of inequalities required by the guard. -/
theorem transfer (hd : 0 < d) {R : Fin k → Fin k → Prop} (h : ContinuousTo d R) :
    Nonempty (Rule d R) := by
  classical
  obtain ⟨c,hc,he⟩ := h
  obtain ⟨n,P,hP⟩ := bounded hd hc
  have select (p : Ball d (n+1) → Fin 2) :
      ∃ x : FreePart d, (∃ y : FreePart d, block (n+1) y.val = p) → block (n+1) x.val = p := by
    by_cases e : ∃ y : FreePart d, block (n+1) y.val = p
    · exact ⟨e.choose,fun _ => e.choose_spec⟩
    exact ⟨(has_free d).some,fun h => (e h).elim⟩
  choose read hr using select
  let code (w : Raw d) : Config d := fun g => P.bit (view g w)
  let F (w : Raw d) := read (block (n+1) (code w))
  have hfit (w : Raw d) : P.Fits w (code w) := fun _ _ => rfl
  have heq (w : Raw d) (hw : Proper P.guard w) :
      block (n+1) (F w).val = block (n+1) (code w) :=
    hr _ (hP w _ hw (hfit w)).2
  obtain ⟨b,hb⟩ := P.bLocal
  refine ⟨⟨P.guard,b+(n+1),fun w => c (F w),?_,?_⟩⟩
  · intro w z e
    have eq : block (n+1) (code w) = block (n+1) (code z) :=
      block_eq.mpr fun g hg => hb _ _ (e.at_view (g := g) (by omega))
    unfold F
    rw [eq]
  · intro w hw i
    have hh : code (view (basis i) w) = shift (basis i) (code w) := by
      funext g
      simp only [code,shift,view_add]
    have eg : c (F (view (basis i) w)) = c (translate (basis i) (F w)) := by
      apply (hP _ _ (hw.at_view (basis i)) (hfit _)).1
      · exact block_eq.mpr fun g hg => block_eq.mp (heq _ (hw.at_view _)) g (by omega)
      · rw [hh]
        exact tr_block (heq w hw) _
    rw [eg]
    exact he _ _ ⟨i,rfl⟩

end Coding
end OrientedLatticeShift

open Set OrientedLatticeShift.Grid OrientedLatticeShift.Coding
namespace OrientedLatticeShift
namespace Energy

variable {d k : ℕ}

/-- Break an interval into blocks of length a. Color the first block with
a separate color and alternate two colors through the other blocks. -/
def wave (p a x : ℤ) : Fin 16 :=
  if x % p < a then 2 else if (x % p / a) % 2 = 0 then 0 else 1

theorem wave_period (a p x : ℤ) : wave p a (x+p) = wave p a x := by
  simp [wave,Int.add_emod_right]

theorem wave_step {p a : ℤ} (ha : 0 < a) (hp : 2*a ≤ p) (x : ℤ) :
    wave p a x ≠ wave p a (x+a) := by
  have hp' : 0 < p := by omega
  have hx := Int.emod_nonneg x hp'.ne'
  have hx' := Int.emod_lt_of_pos x hp'
  have e : (x+a) % p = (x % p + a) % p := by
    rw [Int.add_emod x a p,Int.emod_eq_of_lt ha.le (show a < p by omega)]
  unfold wave
  rw [e]
  by_cases h : x % p + a < p
  · rw [Int.emod_eq_of_lt (by omega) h,
      Int.add_ediv_of_dvd_right (a := x % p) (dvd_refl a), Int.ediv_self ha.ne']
    split_ifs <;> omega
  · have he : (x % p + a) % p = x % p + a - p := by
      rw [← Int.sub_emod_right,Int.emod_eq_of_lt (by omega) (by omega)]
    rw [he]
    split_ifs <;> omega

theorem wave_ne {p a : ℤ} (ha : a ≠ 0) (hp : 2*(a.natAbs : ℤ) ≤ p) (x : ℤ) :
    wave p a.natAbs x ≠ wave p a.natAbs (x+a) := by
  have h : (0 : ℤ) < a.natAbs := by omega
  by_cases he : 0 ≤ a
  · simpa [Int.natAbs_of_nonneg he] using wave_step h hp x
  · have eq : x+a+(a.natAbs : ℤ) = x := by omega
    have hx := wave_step h hp (x+a)
    rw [eq] at hx
    exact hx.symm

open Classical in
noncomputable def axis (j : Fin d) (s : Lattice d) : Fin d :=
  if s j ≠ 0 then j else if h : ∃ i, s i ≠ 0 then h.choose else j

theorem axis_nonzero (j : Fin d) {s : Lattice d} (hs : s ≠ 0) : s (axis j s) ≠ 0 := by
  have he : ∃ i, s i ≠ 0 := by
    by_contra! h
    exact hs (funext h)
  unfold axis
  split
  · assumption
  exact he.choose_spec

theorem axis_eq {s : Lattice d} {j : Fin d} (h : s j ≠ 0) : axis j s = j := by
  unfold axis
  rw [if_pos h]

/-- Period p on one side of a horizontal cut and p+1 on the other.
For a displacement transverse to the cut use only the transverse coordinate. -/
noncomputable def strip (p : ℕ) (j : Fin d) : Raw d := fun s x =>
  wave (if s j = 0 ∧ x j ≤ 0 then (p : ℤ) else ↑p+1)
    (s (axis j s)).natAbs (x (axis j s))

theorem strip_valid {p r : ℕ} (hp : 2*r ≤ p) (j : Fin d) : Proper r (strip p j) := by
  intro s hs hb x
  have he := δ_le.mp hb (axis j s)
  rw [Pi.zero_apply] at he
  unfold strip
  have same : (s j = 0 ∧ (x+s) j ≤ 0) = (s j = 0 ∧ x j ≤ 0) := by
    by_cases h : s j = 0 <;> simp [h]
  simp only [same]
  rw [Pi.add_apply]
  apply wave_ne (axis_nonzero j hs)
  split <;> omega

theorem strip_period {p : ℕ} {i j : Fin d} (hij : i ≠ j)
    (s x : Lattice d) (n : ℕ) (hn : n = if x j ≤ 0 then p else p+1) :
    strip p j s (x+n • basis i) = strip p j s x := by
  have ej : (x+n • basis i) j = x j := by simp [basis,hij.symm]
  unfold strip
  rw [ej]
  by_cases h : axis j s = i
  · have hs : s j = 0 := by
      by_contra e
      exact hij (h.symm.trans (axis_eq e))
    have hi : (x+n • basis i) i = x i + n := by simp [basis]
    rw [h,hi,hn]
    simp only [hs,true_and]
    split <;> simp [wave_period]
  · have hi : (x+n • basis i) (axis j s) = x (axis j s) := by simp [basis,h]
    rw [hi]

variable {R : Fin k → Fin k → Prop}

def Panel (R : Fin k → Fin k → Prop) (p q H : ℕ) (f : ℕ → ℕ → Fin k) : Prop :=
  (∀ x y, R (f x y) (f (x+1) y)) ∧ (∀ x y, R (f x y) (f x (y+1))) ∧
  (∀ x, f (x+p) 0 = f x 0) ∧ (∀ x, f (x+q) H = f x H) ∧
  (∀ x y, f (x+p*q) y = f x y)

theorem strip_multiple {i j : Fin d} (hij : i ≠ j) (x s : Lattice d)
    (p a b : ℕ) (ha : a = if x j ≤ 0 then p else p+1) :
    strip p j s (x+(a*b) • basis i) = strip p j s x := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ,add_smul,← add_assoc,strip_period hij s _ a ?_,ih]
    simpa [basis,hij.symm] using ha

theorem make_panel (L : Rule d R) {p : ℕ} (hp : 2*L.guard ≤ p)
    {i j : Fin d} (hij : i ≠ j) :
    ∃ H f, Panel R p (p+1) H f := by
  let h := L.radius
  let W := strip p j
  let o (x y : ℕ) : Lattice d := x • basis i + ((y : ℤ)-h) • basis j
  let f (x y : ℕ) := L.run (view (o x y) W)
  have hor (x y a : ℕ) : o (x+a) y = a • basis i + o x y := by
    unfold o
    rw [add_smul]
    abel
  have vert (x y : ℕ) : o x (y+1) = basis j + o x y := by
    unfold o
    rw [Nat.cast_add,Nat.cast_one,show (y : ℤ)+1-h = 1+(y-h) by omega,add_smul,one_smul]
    abel
  have pos (x y : ℕ) (g : Lattice d) :
      (g + o x y) j = g j + ((y : ℤ)-h) := by simp [o,basis,hij.symm]
  have same (x y a : ℕ)
      (he : ∀ s g, δ g 0 ≤ h → W s (g + o x y + a • basis i) = W s (g + o x y)) :
      f (x+a) y = f x y := by
    apply L.locality
    intro s g hg
    unfold view
    rw [hor,add_comm (a • basis i),← add_assoc]
    exact he _ _ hg
  refine ⟨2*h+1,f,?_,?_,?_,?_,?_⟩
  · intro x y
    unfold f
    rw [hor,one_smul]
    have he := L.legal (view (o x y) W) ((strip_valid hp j).at_view _) i
    rw [view_add] at he
    exact he
  · intro x y
    unfold f
    rw [vert]
    have he := L.legal (view (o x y) W) ((strip_valid hp j).at_view _) j
    rw [view_add] at he
    exact he
  · intro x
    apply same
    intro s g hg
    apply strip_period hij
    have he := δ_le.mp hg j
    rw [Pi.zero_apply] at he
    rw [pos, if_pos (by omega)]
  · intro x
    apply same
    intro s g hg
    apply strip_period hij
    have he := δ_le.mp hg j
    rw [Pi.zero_apply] at he
    rw [pos, if_neg (by omega)]
  · intro x y
    apply same
    intro s g _
    by_cases he : (g + o x y) j ≤ 0
    · exact strip_multiple hij _ _ _ _ _ (if_pos he).symm
    · rw [mul_comm]
      exact strip_multiple hij _ _ _ _ _ (if_neg he).symm

def Binary (R : Fin k → Fin k → Prop) (w : Fin k → Fin k → ℕ) : Prop :=
  (∀ a b, R a b → w a b ≤ 1) ∧
  ∀ a b c e, R a b → R a c → R b e → R c e → w a b + w b e = w a c + w c e

def total (w : Fin k → Fin k → ℕ) (g : ℕ → Fin k) (p : ℕ) : ℕ :=
  ∑ x ∈ Finset.range p, w (g x) (g (x+1))

theorem total_repeat (w : Fin k → Fin k → ℕ) {g : ℕ → Fin k} {p : ℕ}
    (hg : ∀ x, g (x+p) = g x) (n : ℕ) :
    total w g (n*p) = n * total w g p := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [Nat.succ_mul,add_comm (n*p),Nat.succ_mul, ← ih]
    unfold total
    rw [Finset.sum_range_add,add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [add_comm p i,hg,add_right_comm i p 1,hg]

theorem equal_totals {w : Fin k → Fin k → ℕ} (hw : Binary R w)
    {p q H : ℕ} {f : ℕ → ℕ → Fin k} (hf : Panel R p q H f) :
    q * total w (fun x => f x 0) p = p * total w (fun x => f x H) q := by
  obtain ⟨hor,vert,start,finish,cycle⟩ := hf
  let row (y n : ℕ) := total w (fun x => f x y) n
  have strip_sum (y n : ℕ) : row y n + w (f n y) (f n (y+1)) =
      w (f 0 y) (f 0 (y+1)) + row (y+1) n := by
    induction n with
    | zero => simp [row,total]
    | succ n ih =>
      have hs (l : ℕ) : row l (n+1) = row l n + w (f n l) (f (n+1) l) :=
        Finset.sum_range_succ _ _
      rw [hs,hs]
      have e := hw.2 _ _ _ _ (hor n y) (vert n y) (vert (n+1) y) (hor n (y+1))
      omega
  have hrow (y : ℕ) : row 0 (p*q) = row y (p*q) := by
    induction y with
    | zero => rfl
    | succ y ih =>
      have e := strip_sum y (p*q)
      have ec (a) : f (p*q) a = f 0 a := by simpa using cycle 0 a
      rw [ec,ec] at e
      omega
  rw [← total_repeat w (g := fun x => f x 0) start q,
      ← total_repeat w (g := fun x => f x H) finish p,mul_comm q]
  exact hrow H

theorem constant_weight {w : Fin k → Fin k → ℕ} (hw : Binary R w)
    {p H : ℕ} {f : ℕ → ℕ → Fin k} (hf : Panel R p (p+1) H f) :
    ∃ b : ℕ, b ≤ 1 ∧ ∀ i < p, w (f i 0) (f (i+1) 0) = b := by
  let g (i : ℕ) := w (f i 0) (f (i+1) 0)
  let v := ∑ i ∈ Finset.range p, g i
  have h (i : ℕ) (_ : i ∈ Finset.range p) : g i ≤ 1 := hw.1 _ _ (hf.1 i 0)
  have hd : p ∣ v := by
    have e : p ∣ (p+1)*v := ⟨_,equal_totals hw hf⟩
    rw [add_mul,one_mul] at e
    exact (Nat.dvd_add_iff_right (dvd_mul_right p v)).mpr e
  by_cases he : v = 0
  · exact ⟨0,by decide,fun i hi =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
        (show ∑ i ∈ Finset.range p, g i = 0 from he) i (Finset.mem_range.mpr hi)⟩
  have hle : v ≤ p := by simpa [v] using Finset.sum_le_card_nsmul _ _ _ h
  have hsum : ∑ i ∈ Finset.range p, g i = ∑ _i ∈ Finset.range p, 1 := by
    simpa [v] using le_antisymm hle (Nat.le_of_dvd (Nat.pos_of_ne_zero he) hd)
  exact ⟨1,le_rfl,fun i hi => (Finset.sum_eq_sum_iff_of_le h).mp hsum i (Finset.mem_range.mpr hi)⟩

/-- A rank along edges of a given weight and a clock in each flat part of
the rank. The periods needed here divide six. -/
def Clock (R : Fin k → Fin k → Prop) (w : Fin k → Fin k → ℕ) (b : ℕ)
    (r z : Fin k → ℕ) (m : ℕ) : Prop :=
  (m = 2 ∨ m = 3) ∧
  ∀ x y, R x y → w x y = b →
    r x ≤ r y ∧ (r x = r y → z y = (z x + 1) % m)

theorem no_walk {w : Fin k → Fin k → ℕ} {b : ℕ} {r z : Fin k → ℕ} {m : ℕ}
    (hc : Clock R w b r z m) (t : ℕ) (g : ℕ → Fin k)
    (harc : ∀ i, R (g i) (g (i+1))) (hperiod : g (6*t+1) = g 0)
    (hmono : ∀ i < 6*t+1, w (g i) (g (i+1)) = b) : False := by
  have eq (i : ℕ) (hi : i ≤ 6*t+1) : r (g i) = r (g 0) := by
    have hle (a c : ℕ) (ha : a ≤ c) (hs : c ≤ 6*t+1) : r (g a) ≤ r (g c) := by
      induction c, ha using Nat.le_induction with
      | base => exact le_rfl
      | succ c _ ih =>
        exact (ih (by omega)).trans ((hc.2 _ _ (harc c) (hmono c hs)).1)
    have h := hle i _ hi le_rfl
    rw [hperiod] at h
    exact le_antisymm h (hle 0 _ (Nat.zero_le _) hi)
  have step (i : ℕ) (hi : i < 6*t+1) :
      z (g (i+1)) = (z (g i) + 1) % m :=
    (hc.2 _ _ (harc i) (hmono i hi)).2 ((eq _ (by omega)).trans (eq _ hi).symm)
  have e (i : ℕ) (hi : i < 6*t+1) : z (g (i+1)) = (z (g 0) + (i+1)) % m := by
    induction i with
    | zero => exact step 0 hi
    | succ i ih =>
      rw [step _ hi,ih (by omega),Nat.mod_add_mod,add_assoc]
  have h := e (6*t) (by omega)
  rw [hperiod] at h
  rcases hc.1 with h'|h' <;> rw [h'] at h <;> omega

theorem block {R : Fin k → Fin k → Prop} {w : Fin k → Fin k → ℕ}
    (hw : Binary R w)
    (clock : ∀ b : ℕ, b ≤ 1 → ∃ r z m, Clock R w b r z m)
    (hd : 1 < d) : ¬ContinuousTo d R := by
  intro h
  obtain ⟨L⟩ := transfer (by omega : 0 < d) h
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,hd⟩
  let p := 6 * L.guard + 1
  obtain ⟨H,f,hf⟩ := make_panel L (p := p) (by unfold p; omega)
    (show i ≠ j by simp [i,j])
  obtain ⟨b,hb,hm⟩ := constant_weight hw hf
  obtain ⟨r,z,m,hc⟩ := clock b hb
  exact no_walk hc L.guard (fun i => f i 0) (fun i => hf.1 i 0)
    (by simpa [p] using hf.2.2.1 0) hm

end Energy
end OrientedLatticeShift

open OrientedLatticeShift.Coding OrientedLatticeShift.Energy

namespace OrientedLatticeShift

namespace Signals

variable {d k : ℕ}

/-- A Boolean signal on three consecutive entries moves one step to the
left on every two-row strip. Each of its two constant subshifts has a
strict rank on pairs. -/
def Transport (R : Fin k → Fin k → Prop) (M : Fin k → Fin k → Fin k → Bool) : Prop :=
  ∀ a b, R a b → ∀ c, R b c → ∀ e, R a e → ∀ f, R b f → R e f →
    ∀ u, R u e → (∃ v, R v a ∧ R v u) → (∃ v, R c v ∧ R f v) →
      M a b c = M u e f

def Increasing (R : Fin k → Fin k → Prop) (M : Fin k → Fin k → Fin k → Bool)
    (L : Bool → Fin k → Fin k → ℕ) : Prop :=
  ∀ a b, R a b → ∀ c, R b c → L (M a b c) a b < L (M a b c) b c

theorem block {R : Fin k → Fin k → Prop} {M : Fin k → Fin k → Fin k → Bool}
    {L : Bool → Fin k → Fin k → ℕ} (ht : Transport R M) (hl : Increasing R M L)
    (hd : 1 < d) : ¬ContinuousTo d R := by
  intro h
  obtain ⟨F⟩ := transfer (by omega : 0 < d) h
  let p := 2 * F.guard + 1
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,hd⟩
  obtain ⟨H,f,hor,vert,start,finish,_⟩ := make_panel F (p := p) (by unfold p; omega)
    (show i ≠ j by simp [i,j])
  let m (x y : ℕ) := M (f x y) (f (x+1) y) (f (x+2) y)
  have step (x y : ℕ) : m (x+1) y = m x (y+1) :=
    ht _ _ (hor (x+1) y) _ (hor (x+2) y) _ (vert (x+1) y) _ (vert (x+2) y)
      (hor (x+1) (y+1)) _ (hor x (y+1)) ⟨_,hor x y, vert x y⟩
      ⟨_,vert (x+3) y,hor (x+2) (y+1)⟩
  have travel (x y : ℕ) : m x y = m (x+y) 0 := by
    induction y generalizing x with
    | zero => rfl
    | succ y ih => rw [← step,ih,show x+1+y = x+(y+1) by omega]
  have per (x : ℕ) : m (x+p) H = m x H := by
    rw [travel (x+p) H,travel x H,add_right_comm x p H]
    unfold m
    rw [add_right_comm (x+H) p 1,add_right_comm (x+H) p 2,start,start,start]
  have per' (x : ℕ) : m (x+(p+1)) H = m x H := by
    unfold m
    rw [add_right_comm x (p+1) 1,add_right_comm x (p+1) 2,finish,finish,finish]
  have const (x : ℕ) : m x H = m 0 H := by
    induction x with
    | zero => rfl
    | succ x ih => rw [← per,show x+1+p = x+(p+1) by omega,per',ih]
  let r (x) := L (m 0 H) (f x H) (f (x+1) H)
  have hr (x : ℕ) : r x < r (x+1) := by
    unfold r
    rw [← const x]
    exact hl _ _ (hor x H) _ (hor (x+1) H)
  have e : r 0 < r (0+(p+1)) := strictMono_nat_of_lt_succ hr (by omega)
  unfold r at e
  rw [add_right_comm 0 (p+1) 1,finish,finish] at e
  exact lt_irrefl _ e

end Signals
end OrientedLatticeShift

open OrientedLatticeShift

namespace OrientedLatticeShift
namespace Check

variable {d k : ℕ}

/-- Row-major bit matrices and vectors of four-bit entries. -/
def bit (A i : ℕ) : ℕ := (A >>> i) &&& 1

def arc (k A : ℕ) (a b : Fin k) : Prop := bit A (k * a.val + b.val) = 1

instance arcDec (k A : ℕ) : DecidableRel (arc k A) :=
  fun a b => inferInstanceAs (Decidable (bit A (k*a.val+b.val) = 1))

def weight (A : ℕ) (a b : Fin k) : ℕ := bit A (k * a.val + b.val)

def entry (A : ℕ) (a : Fin k) : ℕ := (A >>> (4 * a.val)) &&& 15

def No (d k A : ℕ) : Prop :=
  ∀ R : Fin k → Fin k → Prop, Oriented R → (∀ a b, R a b → arc k A a b) →
    ¬ContinuousTo d R

theorem exact_no {A : ℕ} (h : ¬ContinuousTo d (arc k A)) : No d k A := by
  rintro R _ hr ⟨c,hc,he⟩
  exact h ⟨c,hc,fun x y hxy => hr _ _ (he _ _ hxy)⟩

def EnergyOK (k A W r z m s u n : ℕ) : Prop :=
  Energy.Binary (arc k A) (weight W) ∧
  Energy.Clock (arc k A) (weight W) 0 (entry r) (entry z) m ∧
  Energy.Clock (arc k A) (weight W) 1 (entry s) (entry u) n

set_option synthInstance.maxSize 1024 in
instance energyDec (k A W r z m s u n : ℕ) :
    Decidable (EnergyOK k A W r z m s u n) := by
  unfold EnergyOK Energy.Binary Energy.Clock
  infer_instance

theorem fromEnergy {A : ℕ} (hd : 1 < d) (W r z m s u n : ℕ)
    (h : EnergyOK k A W r z m s u n) : No d k A := by
  apply exact_no
  apply Energy.block h.1 _ hd
  intro b hb
  rcases show b = 0 ∨ b = 1 by omega with rfl|rfl
  · exact ⟨_,_,_,h.2.1⟩
  · exact ⟨_,_,_,h.2.2⟩

def flag (A : ℕ) (a b c : Fin k) : Bool :=
  bit A (k * (k * a.val + b.val) + c.val) == 1

def rank (P Q : ℕ) (v : Bool) (a b : Fin k) : ℕ :=
  ((if v then Q else P) >>> (4 * (k * a.val + b.val))) &&& 15

def SignalOK (k A M P Q : ℕ) : Prop :=
  Signals.Transport (arc k A) (flag M) ∧ Signals.Increasing (arc k A) (flag M) (rank P Q)

instance signalDec (k A M P Q : ℕ) : Decidable (SignalOK k A M P Q) := by
  unfold SignalOK Signals.Transport Signals.Increasing
  infer_instance

theorem fromSignal {A : ℕ} (hd : 1 < d) (M P Q : ℕ) (h : SignalOK k A M P Q) :
    No d k A :=
  exact_no (Signals.block h.1 h.2 hd)

theorem trim {A B : ℕ} (h : No d k B)
    (sub : ∀ x y, arc k A x y → (∃ z, arc k A z x) →
      (∃ z, arc k A y z) → arc k B x y) : No d k A := by
  rintro R ho hi ⟨c,hc,he⟩
  let T (x y : Fin k) := R x y ∧ arc k B x y
  apply h T ⟨fun _ e => ho.1 _ e.1,fun _ _ e f => ho.2 _ _ e.1 f.1⟩
    (fun _ _ e => e.2)
  refine ⟨c,hc,?_⟩
  rintro x y ⟨i,hy⟩
  have hxy := he x y ⟨i,hy⟩
  refine ⟨hxy,sub _ _ (hi _ _ hxy) ?_ ?_⟩
  · refine ⟨_,hi _ _ (he (translate (-(basis i)) x) x ⟨i,?_⟩)⟩
    apply Subtype.ext
    funext g
    simp [translate,shift]
  · exact ⟨_,hi _ _ (he y _ ⟨i,rfl⟩)⟩

/-- A step in the finite case split. Each branch removes one directed arc.
It may relabel vertices before continuing with the remaining cases. -/
def numbering (k p : ℕ) (i : Fin k) : Fin k :=
  ⟨entry p i % k,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def Sub (k A x y B p : ℕ) : Prop :=
  (∀ a b, numbering k p a = numbering k p b → a = b) ∧
  (∀ a b, arc k A a b → ¬ (a.val = x ∧ b.val = y) →
    arc k B (numbering k p a) (numbering k p b))

instance subDec (k A x y B p : ℕ) : Decidable (Sub k A x y B p) := by
  unfold Sub
  infer_instance

theorem part {A x y B p : ℕ} (hs : Sub k A x y B p) (h : No d k B)
    {R : Fin k → Fin k → Prop} (ho : Oriented R) (hi : ∀ a b, R a b → arc k A a b)
    (hne : ∀ a b, R a b → ¬(a.val = x ∧ b.val = y)) : ¬ContinuousTo d R := by
  rintro ⟨c,hc,he⟩
  let f := numbering k p
  let T (i j : Fin k) := ∃ a b, R a b ∧ f a = i ∧ f b = j
  apply h T
  · constructor
    · rintro _ ⟨a,b,h,rfl,e⟩
      exact ho.1 _ ((hs.1 _ _ e) ▸ h)
    · rintro _ _ ⟨a,b,h,rfl,rfl⟩ ⟨s,t,l,e,e'⟩
      obtain rfl := hs.1 _ _ e
      obtain rfl := hs.1 _ _ e'
      exact ho.2 _ _ h l
  · rintro _ _ ⟨a,b,h,rfl,rfl⟩
    exact hs.2 _ _ (hi _ _ h) (hne _ _ h)
  · exact ⟨f ∘ c,(continuous_of_discreteTopology (f := f)).comp hc,
      fun u v huv => ⟨_,_,he u v huv,rfl,rfl⟩⟩

theorem branch {A B C : ℕ} (x y p q : ℕ) (hb : No d k B) (hc : No d k C)
    (hs : Sub k A x y B p ∧ Sub k A y x C q) : No d k A := by
  intro R ho hi
  by_cases he : ∀ a b, R a b → ¬(a.val = x ∧ b.val = y)
  · exact part hs.1 hb ho hi he
  push Not at he
  obtain ⟨a,b,h,rfl,rfl⟩ := he
  apply part hs.2 hc ho hi
  rintro s t e ⟨es,et⟩
  obtain rfl := Fin.ext es
  obtain rfl := Fin.ext et
  exact ho.2 _ _ h e

theorem pad {n : ℕ} (h : HasContinuous d k) (le : k ≤ n) :
    HasContinuous d n := by
  obtain ⟨R,ho,c,hc,he⟩ := h
  let f := Fin.castLE le
  have hi : Function.Injective f := fun _ _ e => Fin.ext (congrArg (@Fin.val n) e)
  let T (i j : Fin n) := ∃ a b, R a b ∧ f a = i ∧ f b = j
  refine ⟨T,?_,f ∘ c,(continuous_of_discreteTopology (f := f)).comp hc,
      fun u v huv => ⟨_,_,he u v huv,rfl,rfl⟩⟩
  constructor
  · rintro _ ⟨a,b,h,rfl,e⟩
    obtain rfl := hi e
    exact ho.1 _ h
  · rintro _ _ ⟨a,b,h,rfl,rfl⟩ ⟨s,t,l,e,e'⟩
    obtain rfl := hi e
    obtain rfl := hi e'
    exact ho.2 _ _ h l

theorem exclude {A n : ℕ} (h : No d n A)
    (full : ∀ a b : Fin n, a ≠ b → arc n A a b)
    (hc : HasContinuous d k) : n+1 ≤ k := by
  by_contra! hle
  obtain ⟨R,ho,he⟩ := pad hc (show k ≤ n by omega)
  apply h R ho _ he
  intro a b e
  apply full
  rintro rfl
  exact ho.1 _ e

end Check
end OrientedLatticeShift

namespace OrientedLatticeShift.Six
open OrientedLatticeShift.Check

theorem case0 : No 2 6 33539502144 :=
  fromEnergy (by decide) 0 74565 0 2 5592405 0 2 (by decide +kernel)

theorem case1 : No 2 6 24957956160 :=
  fromEnergy (by decide) 0 837 1179648 3 5592405 0 2 (by decide +kernel)

theorem case2 : No 2 6 29244665920 :=
  fromEnergy (by decide) 27917287424 4198981 0 2 2446677 0 2 (by decide +kernel)

theorem case3 : No 2 6 33472458816 :=
  fromEnergy (by decide) 0 69957 73728 3 5592405 0 2 (by decide +kernel)

theorem case4 : No 2 6 31392020544 :=
  fromEnergy (by decide) 2048 74565 0 2 5592389 0 2 (by decide +kernel)

theorem case5 : No 2 6 31324977216 :=
  fromEnergy (by decide) 2048 69957 73728 3 5592389 0 2 (by decide +kernel)

theorem case6 : No 2 6 33505948736 :=
  fromEnergy (by decide) 1024 74565 0 2 5592389 0 2 (by decide +kernel)

theorem case7 : No 2 6 29211112512 :=
  fromEnergy (by decide) 10955522048 3473717 0 2 3298645 0 2 (by decide +kernel)

theorem case8 : No 2 6 16795907136 :=
  fromEnergy (by decide) 671088640 266805 0 2 5461333 0 2 (by decide +kernel)

theorem case9 : No 2 6 27063630912 :=
  trim (B := 25972845568) (fromEnergy (by decide) 8791261184 4526645 0 2 4412757 0 2 (by decide +kernel)) (by decide +kernel)

theorem case10 : No 2 6 33538978368 :=
  fromEnergy (by decide) 0 74277 4608 3 5592405 0 2 (by decide +kernel)

theorem case11 : No 2 6 24957432384 :=
  fromEnergy (by decide) 9437184 82485 0 2 5584213 0 2 (by decide +kernel)

theorem case12 : No 2 6 32465760352 :=
  fromEnergy (by decide) 32 74565 0 2 5592404 0 2 (by decide +kernel)

theorem case13 : No 2 6 32398717024 :=
  fromEnergy (by decide) 32 69957 73728 3 5592404 0 2 (by decide +kernel)

theorem case14 : No 2 6 30251235424 :=
  fromEnergy (by decide) 2080 69957 73728 3 5592388 0 2 (by decide +kernel)

theorem case15 : No 2 6 32432206944 :=
  fromEnergy (by decide) 1056 74565 0 2 5592388 0 2 (by decide +kernel)

theorem case16 : No 2 6 28137370720 :=
  fromEnergy (by decide) 132128 74565 0 2 5592132 0 2 (by decide +kernel)

theorem case17 : No 2 6 15722165344 :=
  fromEnergy (by decide) 2148347904 3228930 0 2 4534869 0 2 (by decide +kernel)

theorem case18 : No 2 6 32465236576 :=
  fromEnergy (by decide) 32 74277 4608 3 5592404 0 2 (by decide +kernel)

theorem case19 : No 2 6 33522724944 :=
  fromEnergy (by decide) 16 74565 0 2 5592404 0 2 (by decide +kernel)

theorem case20 : No 2 6 29227888720 :=
  fromEnergy (by decide) 27917287440 4198981 0 2 2446676 0 2 (by decide +kernel)

theorem case21 : No 2 6 16812683344 :=
  fromEnergy (by decide) 65552 1057605 0 2 5592148 0 2 (by decide +kernel)

theorem case22 : No 2 6 31375243344 :=
  fromEnergy (by decide) 2064 74565 0 2 5592388 0 2 (by decide +kernel)

theorem case23 : No 2 6 16846173264 :=
  fromEnergy (by decide) 1040 1057605 0 2 5592388 0 2 (by decide +kernel)

theorem case24 : No 2 6 33522201168 :=
  fromEnergy (by decide) 16 74277 4608 3 5592404 0 2 (by decide +kernel)

theorem case25 : No 2 6 24940655184 :=
  fromEnergy (by decide) 21542208064 80 1114368 2 3425589 0 2 (by decide +kernel)

theorem case26 : No 2 6 16749179472 :=
  fromEnergy (by decide) 5242896 1065525 0 2 5584212 0 2 (by decide +kernel)

theorem case27 : No 2 6 30301501552 :=
  fromEnergy (by decide) 2096 74565 0 2 5592387 0 2 (by decide +kernel)

theorem case28 : No 2 6 32448459376 :=
  fromEnergy (by decide) 17180926464 0 1122848 3 4535093 4608 3 (by decide +kernel)

theorem case29 : No 2 6 23866913392 :=
  fromEnergy (by decide) 9437232 82485 0 2 5584211 0 2 (by decide +kernel)

theorem case30 : No 2 6 33539240008 :=
  fromEnergy (by decide) 15284043784 3482437 0 2 2184532 0 2 (by decide +kernel)

theorem case31 : No 2 6 1623432986 :=
  fromSignal (by decide) 23945242826377962555581283888211063591902461653155840 249230264683923102680470327524397072 1329227996094400902325099182298234880 (by decide +kernel)

theorem case32 : No 2 6 31391758408 :=
  fromEnergy (by decide) 1276119104 148051 0 2 4408629 0 2 (by decide +kernel)

theorem case33 : No 2 6 33505686600 :=
  fromEnergy (by decide) 6527909888 2380068 0 2 3355989 0 2 (by decide +kernel)

theorem case34 : No 2 6 24957170248 :=
  fromEnergy (by decide) 9437184 86580 0 2 5584213 0 2 (by decide +kernel)

theorem case35 : No 2 6 33408692808 :=
  fromEnergy (by decide) 520 136005 0 2 5592388 0 2 (by decide +kernel)

theorem case36 : No 2 6 32431944808 :=
  fromEnergy (by decide) 1064 74565 0 2 5592387 0 2 (by decide +kernel)

theorem case37 : No 2 6 32334951016 :=
  fromEnergy (by decide) 6560940032 3489810 0 2 3294549 0 2 (by decide +kernel)

theorem case38 : No 2 6 33488909400 :=
  trim (B := 202912856) (fromEnergy (by decide) 68681728 5525795 0 2 5518677 0 2 (by decide +kernel)) (by decide +kernel)

theorem case39 : No 2 6 16845911128 :=
  fromEnergy (by decide) 1048 1057605 0 2 5592387 0 2 (by decide +kernel)

theorem case40 : No 2 6 33539498052 :=
  fromEnergy (by decide) 0 74547 288 3 5592405 0 2 (by decide +kernel)

theorem case41 : No 2 6 24957952068 :=
  fromEnergy (by decide) 0 819 1179936 3 5592405 0 2 (by decide +kernel)

theorem case42 : No 2 6 32465756260 :=
  fromSignal (by decide) 11874700803316244666396509097565607148857224863744 346147844527675131370705146348288 92918353817348759255025596971351158030336 (by decide +kernel)

theorem case43 : No 2 6 33472454724 :=
  fromEnergy (by decide) 1048580 143685 0 2 5588308 0 2 (by decide +kernel)

theorem case44 : No 2 6 24956936260 :=
  fromEnergy (by decide) 3305635840 0 74016 3 3360085 0 2 (by decide +kernel)

theorem case45 : No 2 6 31324973124 :=
  fromEnergy (by decide) 1125916672 2380546 0 2 4400213 0 2 (by decide +kernel)

theorem case46 : No 2 6 29211108420 :=
  fromEnergy (by decide) 663552 144660 0 2 5587797 0 2 (by decide +kernel)

theorem case47 : No 2 6 32448459314 :=
  fromSignal (by decide) 310547838792531513558923983824734287242711694355551019293737472 1267650600228233905096331690000 92918354508218339944797311976074259726336 (by decide +kernel)

theorem case48 : No 2 6 24923382852 :=
  fromEnergy (by decide) 6593716224 0 1048848 2 3359829 0 2 (by decide +kernel)

theorem case49 : No 2 6 16731907140 :=
  fromEnergy (by decide) 5386010624 0 1057056 3 3425621 0 2 (by decide +kernel)

theorem case50 : No 2 6 29177610564 :=
  fromEnergy (by decide) 196608 75060 0 2 5591893 0 2 (by decide +kernel)

theorem case51 : No 2 6 1640729932 :=
  fromSignal (by decide) 23945242826557632746085149832668118482900243020742656 83076749736557556804058698936750336 5566142559784627039242853450086612992 (by decide +kernel)

theorem case52 : No 2 6 30251231332 :=
  fromEnergy (by decide) 1050660 143685 0 2 5588291 0 2 (by decide +kernel)

theorem case53 : No 2 6 23849641060 :=
  fromEnergy (by decide) 4513333312 3481920 0 2 4343109 0 2 (by decide +kernel)

theorem case54 : No 2 6 15658165348 :=
  fromEnergy (by decide) 4312268800 0 1057056 3 4474197 0 2 (by decide +kernel)

theorem case55 : No 2 6 27063630850 :=
  fromEnergy (by decide) 134144 74580 0 2 5592117 0 2 (by decide +kernel)

theorem step0 : No 2 6 34076373056 :=
  branch 4 5 5517840 4534800 case0 case0 (by decide +kernel)

theorem step1 : No 2 6 25494827072 :=
  branch 4 5 5517840 3490320 case1 case0 (by decide +kernel)

theorem step2 : No 2 6 34084761664 :=
  branch 3 5 5517840 5517840 step0 step1 (by decide +kernel)

theorem step3 : No 2 6 34088955968 :=
  branch 3 4 5517840 5456400 step2 step2 (by decide +kernel)

theorem step4 : No 2 6 29781536832 :=
  branch 4 5 5517840 4534800 case2 case3 (by decide +kernel)

theorem step5 : No 2 6 21199990848 :=
  branch 4 5 2442000 2442000 case2 case0 (by decide +kernel)

theorem step6 : No 2 6 29789925440 :=
  branch 3 5 5517840 5517840 step4 step5 (by decide +kernel)

theorem step7 : No 2 6 29794119744 :=
  branch 3 4 5517840 5456400 step6 step6 (by decide +kernel)

theorem step8 : No 2 6 34089087040 :=
  branch 2 5 5517840 5517840 step3 step7 (by decide +kernel)

theorem step9 : No 2 6 29714493504 :=
  branch 4 5 4400400 3417360 case2 case2 (by decide +kernel)

theorem step10 : No 2 6 21132947520 :=
  branch 4 5 3298320 2442000 case2 case1 (by decide +kernel)

theorem step11 : No 2 6 29722882112 :=
  branch 3 5 5517840 5517840 step9 step10 (by decide +kernel)

theorem step12 : No 2 6 21002924096 :=
  branch 4 5 3298320 2315280 case0 case0 (by decide +kernel)

theorem step13 : No 2 6 29592858688 :=
  branch 3 5 4534800 5517840 step10 step12 (by decide +kernel)

theorem step14 : No 2 6 29727076416 :=
  branch 3 4 5517840 5517840 step11 step13 (by decide +kernel)

theorem step15 : No 2 6 34022043712 :=
  branch 2 5 4534800 5517840 step7 step14 (by decide +kernel)

theorem step16 : No 2 6 34089152576 :=
  branch 2 4 5517840 5517840 step8 step15 (by decide +kernel)

theorem step17 : No 2 6 34089185344 :=
  branch 2 3 5517840 5514000 step16 step16 (by decide +kernel)

theorem step18 : No 2 6 31928891456 :=
  branch 4 5 5517840 4534800 case4 case6 (by decide +kernel)

theorem step19 : No 2 6 23347345472 :=
  branch 4 5 3490320 3490320 case11 case10 (by decide +kernel)

theorem step20 : No 2 6 31937280064 :=
  branch 3 5 5517840 5517840 step18 step19 (by decide +kernel)

theorem step21 : No 2 6 31941474368 :=
  branch 3 4 5517840 5456400 step20 step20 (by decide +kernel)

theorem step22 : No 2 6 27634055232 :=
  branch 4 5 4534800 1393440 case8 case6 (by decide +kernel)

theorem step23 : No 2 6 19052509248 :=
  branch 4 5 1393440 1393440 case4 case0 (by decide +kernel)

theorem step24 : No 2 6 27642443840 :=
  branch 3 5 5517840 5517840 step22 step23 (by decide +kernel)

theorem step25 : No 2 6 27646638144 :=
  branch 3 4 5517840 5456400 step24 step24 (by decide +kernel)

theorem step26 : No 2 6 31941605440 :=
  branch 2 5 5517840 5517840 step21 step25 (by decide +kernel)

theorem step27 : No 2 6 31861848128 :=
  branch 4 5 5517840 4534800 case5 case7 (by decide +kernel)

theorem step28 : No 2 6 23280302144 :=
  branch 4 5 4346640 1393440 case7 case11 (by decide +kernel)

theorem step29 : No 2 6 31870236736 :=
  branch 3 5 5517840 5517840 step27 step28 (by decide +kernel)

theorem step30 : No 2 6 31731824704 :=
  branch 4 5 5391120 4346640 case4 case8 (by decide +kernel)

theorem step31 : No 2 6 23150278720 :=
  branch 4 5 4346640 1266720 case6 case6 (by decide +kernel)

theorem step32 : No 2 6 31740213312 :=
  branch 3 5 5517840 5517840 step30 step31 (by decide +kernel)

theorem step33 : No 2 6 31874431040 :=
  branch 3 4 5517840 5517840 step29 step32 (by decide +kernel)

theorem step34 : No 2 6 27567011904 :=
  branch 4 5 4400400 1324320 case7 case11 (by decide +kernel)

theorem step35 : No 2 6 18985465920 :=
  branch 4 5 1266720 1393440 case11 case1 (by decide +kernel)

theorem step36 : No 2 6 27575400512 :=
  branch 3 5 5517840 5517840 step34 step35 (by decide +kernel)

theorem step37 : No 2 6 27436988480 :=
  branch 4 5 3298320 1266720 case11 case4 (by decide +kernel)

theorem step38 : No 2 6 18855442496 :=
  branch 4 5 3298320 1266720 case10 case0 (by decide +kernel)

theorem step39 : No 2 6 27445377088 :=
  branch 3 5 5517840 5517840 step37 step38 (by decide +kernel)

theorem step40 : No 2 6 27579594816 :=
  branch 3 4 5517840 5517840 step36 step39 (by decide +kernel)

theorem step41 : No 2 6 31874562112 :=
  branch 2 5 5517840 5517840 step33 step40 (by decide +kernel)

theorem step42 : No 2 6 31941670976 :=
  branch 2 4 5517840 5517840 step26 step41 (by decide +kernel)

theorem step43 : No 2 6 31941703744 :=
  branch 2 3 5517840 5514000 step42 step42 (by decide +kernel)

theorem step44 : No 2 6 34089187392 :=
  branch 1 5 5517840 5517840 step17 step43 (by decide +kernel)

theorem step45 : No 2 6 31895338048 :=
  branch 4 5 5448000 3481920 case8 case8 (by decide +kernel)

theorem step46 : No 2 6 23313792064 :=
  branch 4 5 3297600 2441520 case7 case11 (by decide +kernel)

theorem step47 : No 2 6 31903726656 :=
  branch 3 5 5517840 5517840 step45 step46 (by decide +kernel)

theorem step48 : No 2 6 23183768640 :=
  branch 4 5 3297600 2314560 case6 case6 (by decide +kernel)

theorem step49 : No 2 6 31773703232 :=
  branch 3 5 4534800 5517840 step46 step48 (by decide +kernel)

theorem step50 : No 2 6 31907920960 :=
  branch 3 4 5517840 5517840 step47 step49 (by decide +kernel)

theorem step51 : No 2 6 27600501824 :=
  branch 4 5 5517840 1393440 case9 case7 (by decide +kernel)

theorem step52 : No 2 6 19018955840 :=
  branch 4 5 1332000 1393440 case8 case2 (by decide +kernel)

theorem step53 : No 2 6 27608890432 :=
  branch 3 5 5517840 5517840 step51 step52 (by decide +kernel)

theorem step54 : No 2 6 27470478400 :=
  branch 4 5 2184240 1332000 case7 case5 (by decide +kernel)

theorem step55 : No 2 6 18888932416 :=
  branch 4 5 2184240 1332000 case6 case3 (by decide +kernel)

theorem step56 : No 2 6 27478867008 :=
  branch 3 5 5517840 5517840 step54 step55 (by decide +kernel)

theorem step57 : No 2 6 27613084736 :=
  branch 3 4 5517840 5517840 step53 step56 (by decide +kernel)

theorem step58 : No 2 6 31908052032 :=
  branch 2 5 5517840 5517840 step50 step57 (by decide +kernel)

theorem step59 : No 2 6 27533458496 :=
  branch 4 5 2180400 1197360 case8 case8 (by decide +kernel)

theorem step60 : No 2 6 18951912512 :=
  branch 4 5 2184240 1201200 case4 case2 (by decide +kernel)

theorem step61 : No 2 6 27541847104 :=
  branch 3 5 5517840 5517840 step59 step60 (by decide +kernel)

theorem step62 : No 2 6 18821889088 :=
  branch 4 5 2184240 1201200 case0 case0 (by decide +kernel)

theorem step63 : No 2 6 27411823680 :=
  branch 3 5 4534800 5517840 step60 step62 (by decide +kernel)

theorem step64 : No 2 6 27546041408 :=
  branch 3 4 5517840 5517840 step61 step63 (by decide +kernel)

theorem step65 : No 2 6 31841008704 :=
  branch 2 5 4534800 5517840 step57 step64 (by decide +kernel)

theorem step66 : No 2 6 31908117568 :=
  branch 2 4 5517840 5517840 step58 step65 (by decide +kernel)

theorem step67 : No 2 6 31908150336 :=
  branch 2 3 5517840 5514000 step66 step66 (by decide +kernel)

theorem step68 : No 2 6 34055633984 :=
  branch 1 5 4534800 5517840 step43 step67 (by decide +kernel)

theorem step69 : No 2 6 34089188416 :=
  branch 1 4 5517840 5517840 step44 step68 (by decide +kernel)

theorem step70 : No 2 6 31894814272 :=
  branch 4 5 4399440 3416400 case4 case4 (by decide +kernel)

theorem step71 : No 2 6 23313268288 :=
  branch 4 5 4399440 2371920 case5 case4 (by decide +kernel)

theorem step72 : No 2 6 31903202880 :=
  branch 3 5 5517840 5517840 step70 step71 (by decide +kernel)

theorem step73 : No 2 6 31907397184 :=
  branch 3 4 5517840 5456400 step72 step72 (by decide +kernel)

theorem step74 : No 2 6 27599978048 :=
  branch 4 5 3282000 2364240 case8 case11 (by decide +kernel)

theorem step75 : No 2 6 19018432064 :=
  branch 4 5 1323600 1323600 case7 case2 (by decide +kernel)

theorem step76 : No 2 6 27608366656 :=
  branch 3 5 5517840 5517840 step74 step75 (by decide +kernel)

theorem step77 : No 2 6 27612560960 :=
  branch 3 4 5517840 5456400 step76 step76 (by decide +kernel)

theorem step78 : No 2 6 31907528256 :=
  branch 2 5 5517840 5517840 step73 step77 (by decide +kernel)

theorem step79 : No 2 6 27532934720 :=
  branch 4 5 3282240 2299200 case4 case4 (by decide +kernel)

theorem step80 : No 2 6 18951388736 :=
  branch 4 5 2176320 1254720 case11 case2 (by decide +kernel)

theorem step81 : No 2 6 27541323328 :=
  branch 3 5 5517840 5517840 step79 step80 (by decide +kernel)

theorem step82 : No 2 6 18821365312 :=
  branch 4 5 2184240 1201200 case1 case1 (by decide +kernel)

theorem step83 : No 2 6 27411299904 :=
  branch 3 5 4534800 5517840 step80 step82 (by decide +kernel)

theorem step84 : No 2 6 27545517632 :=
  branch 3 4 5517840 5517840 step81 step83 (by decide +kernel)

theorem step85 : No 2 6 31840484928 :=
  branch 2 5 4534800 5517840 step77 step84 (by decide +kernel)

theorem step86 : No 2 6 31907593792 :=
  branch 2 4 5517840 5517840 step78 step85 (by decide +kernel)

theorem step87 : No 2 6 27540307520 :=
  branch 3 5 5509920 5509920 step12 step38 (by decide +kernel)

theorem step88 : No 2 6 27544501824 :=
  branch 3 4 5517840 5456400 step87 step87 (by decide +kernel)

theorem step89 : No 2 6 31839469120 :=
  branch 2 5 3490320 5517840 step84 step88 (by decide +kernel)

theorem step90 : No 2 6 31906577984 :=
  branch 2 4 5456400 5517840 step85 step89 (by decide +kernel)

theorem step91 : No 2 6 31907626560 :=
  branch 2 3 5517840 5517840 step86 step90 (by decide +kernel)

theorem step92 : No 2 6 34055110208 :=
  branch 1 5 3490320 5517840 step67 step91 (by decide +kernel)

theorem step93 : No 2 6 34088664640 :=
  branch 1 4 5456400 5517840 step68 step92 (by decide +kernel)

theorem step94 : No 2 6 34089188928 :=
  branch 1 3 5517840 5517840 step69 step93 (by decide +kernel)

theorem step95 : No 2 6 34089189184 :=
  branch 1 2 5517840 5517600 step94 step94 (by decide +kernel)

theorem step96 : No 2 6 33002631264 :=
  branch 4 5 5517840 4534800 case12 case19 (by decide +kernel)

theorem step97 : No 2 6 24421085280 :=
  branch 4 5 74565 3490320 case31 case30 (by decide +kernel)

theorem step98 : No 2 6 33011019872 :=
  branch 3 5 5517840 5517840 step96 step97 (by decide +kernel)

theorem step99 : No 2 6 33015214176 :=
  branch 3 4 5517840 5456400 step98 step98 (by decide +kernel)

theorem step100 : No 2 6 28707795040 :=
  branch 4 5 4534800 2442000 case21 case43 (by decide +kernel)

theorem step101 : No 2 6 20126249056 :=
  branch 4 5 344865 2442000 case42 case40 (by decide +kernel)

theorem step102 : No 2 6 28716183648 :=
  branch 3 5 5517840 5517840 step100 step101 (by decide +kernel)

theorem step103 : No 2 6 28720377952 :=
  branch 3 4 5517840 5456400 step102 step102 (by decide +kernel)

theorem step104 : No 2 6 33015345248 :=
  branch 2 5 5517840 5517840 step99 step103 (by decide +kernel)

theorem step105 : No 2 6 32935587936 :=
  branch 4 5 5517840 4534800 case13 case20 (by decide +kernel)

theorem step106 : No 2 6 24354041952 :=
  branch 4 5 4346640 2442000 case20 case44 (by decide +kernel)

theorem step107 : No 2 6 32943976544 :=
  branch 3 5 5517840 5517840 step105 step106 (by decide +kernel)

theorem step108 : No 2 6 32805564512 :=
  branch 4 5 5391120 4346640 case12 case21 (by decide +kernel)

theorem step109 : No 2 6 24224018528 :=
  branch 4 5 4346640 2315280 case19 case43 (by decide +kernel)

theorem step110 : No 2 6 32813953120 :=
  branch 3 5 5517840 5517840 step108 step109 (by decide +kernel)

theorem step111 : No 2 6 32948170848 :=
  branch 3 4 5517840 5517840 step107 step110 (by decide +kernel)

theorem step112 : No 2 6 28640751712 :=
  branch 4 5 4400400 2372880 case20 case44 (by decide +kernel)

theorem step113 : No 2 6 20059205728 :=
  branch 4 5 2315280 2442000 case44 case41 (by decide +kernel)

theorem step114 : No 2 6 28649140320 :=
  branch 3 5 5517840 5517840 step112 step113 (by decide +kernel)

theorem step115 : No 2 6 28510728288 :=
  branch 4 5 201285 218145 case31 case42 (by decide +kernel)

theorem step116 : No 2 6 19929182304 :=
  branch 4 5 3298320 2315280 case30 case40 (by decide +kernel)

theorem step117 : No 2 6 28519116896 :=
  branch 3 5 5517840 5517840 step115 step116 (by decide +kernel)

theorem step118 : No 2 6 28653334624 :=
  branch 3 4 5517840 5517840 step114 step117 (by decide +kernel)

theorem step119 : No 2 6 32948301920 :=
  branch 2 5 5517840 5517840 step111 step118 (by decide +kernel)

theorem step120 : No 2 6 33015410784 :=
  branch 2 4 5517840 5517840 step104 step119 (by decide +kernel)

theorem step121 : No 2 6 33015443552 :=
  branch 2 3 5517840 5514000 step120 step120 (by decide +kernel)

theorem step122 : No 2 6 30855149664 :=
  branch 4 5 4534800 3490320 case23 case35 (by decide +kernel)

theorem step123 : No 2 6 22273603680 :=
  branch 4 5 3490320 344865 case34 case30 (by decide +kernel)

theorem step124 : No 2 6 30863538272 :=
  branch 3 5 5517840 5517840 step122 step123 (by decide +kernel)

theorem step125 : No 2 6 30867732576 :=
  branch 3 4 5517840 5456400 step124 step124 (by decide +kernel)

theorem step126 : No 2 6 26560313440 :=
  branch 4 5 2442000 344865 case50 case19 (by decide +kernel)

theorem step127 : No 2 6 17978767456 :=
  branch 4 5 344865 344865 case12 case0 (by decide +kernel)

theorem step128 : No 2 6 26568702048 :=
  branch 3 5 5517840 5517840 step126 step127 (by decide +kernel)

theorem step129 : No 2 6 26572896352 :=
  branch 3 4 5517840 5456400 step128 step128 (by decide +kernel)

theorem step130 : No 2 6 30867863648 :=
  branch 2 5 5517840 5517840 step125 step129 (by decide +kernel)

theorem step131 : No 2 6 30788106336 :=
  branch 4 5 5517840 74565 case14 case51 (by decide +kernel)

theorem step132 : No 2 6 22206560352 :=
  branch 4 5 201285 5316660 case51 case31 (by decide +kernel)

theorem step133 : No 2 6 30796494944 :=
  branch 3 5 5517840 5517840 step131 step132 (by decide +kernel)

theorem step134 : No 2 6 30658082912 :=
  branch 4 5 4346640 2315280 case23 case50 (by decide +kernel)

theorem step135 : No 2 6 22076536928 :=
  branch 4 5 3298320 218145 case35 case19 (by decide +kernel)

theorem step136 : No 2 6 30666471520 :=
  branch 3 5 5517840 5517840 step134 step135 (by decide +kernel)

theorem step137 : No 2 6 30800689248 :=
  branch 3 4 5517840 5517840 step133 step136 (by decide +kernel)

theorem step138 : No 2 6 26493270112 :=
  branch 4 5 143685 5374260 case51 case31 (by decide +kernel)

theorem step139 : No 2 6 17911724128 :=
  branch 4 5 5247540 344865 case31 case1 (by decide +kernel)

theorem step140 : No 2 6 26501658720 :=
  branch 3 5 5517840 5517840 step138 step139 (by decide +kernel)

theorem step141 : No 2 6 26363246688 :=
  branch 4 5 3298320 218145 case34 case12 (by decide +kernel)

theorem step142 : No 2 6 17781700704 :=
  branch 4 5 218145 218145 case30 case0 (by decide +kernel)

theorem step143 : No 2 6 26371635296 :=
  branch 3 5 5517840 5517840 step141 step142 (by decide +kernel)

theorem step144 : No 2 6 26505853024 :=
  branch 3 4 5517840 5517840 step140 step143 (by decide +kernel)

theorem step145 : No 2 6 30800820320 :=
  branch 2 5 5517840 5517840 step137 step144 (by decide +kernel)

theorem step146 : No 2 6 30867929184 :=
  branch 2 4 5517840 5517840 step130 step145 (by decide +kernel)

theorem step147 : No 2 6 30867961952 :=
  branch 2 3 5517840 5514000 step146 step146 (by decide +kernel)

theorem step148 : No 2 6 33015445600 :=
  branch 1 5 5517840 5517840 step121 step147 (by decide +kernel)

theorem step149 : No 2 6 32969077856 :=
  branch 4 5 5517840 4534800 case15 case22 (by decide +kernel)

theorem step150 : No 2 6 24387531872 :=
  branch 4 5 4411920 3490320 case25 case32 (by decide +kernel)

theorem step151 : No 2 6 32977466464 :=
  branch 3 5 5517840 5517840 step149 step150 (by decide +kernel)

theorem step152 : No 2 6 32839054432 :=
  branch 4 5 5456400 4411920 case18 case26 (by decide +kernel)

theorem step153 : No 2 6 24257508448 :=
  branch 4 5 4411920 3428880 case24 case33 (by decide +kernel)

theorem step154 : No 2 6 32847443040 :=
  branch 3 5 5517840 5517840 step152 step153 (by decide +kernel)

theorem step155 : No 2 6 32981660768 :=
  branch 3 4 5517840 5517840 step151 step154 (by decide +kernel)

theorem step156 : No 2 6 28674241632 :=
  branch 4 5 5517840 2442000 case16 case45 (by decide +kernel)

theorem step157 : No 2 6 20092695648 :=
  branch 4 5 3167265 1393410 case47 case42 (by decide +kernel)

theorem step158 : No 2 6 28682630240 :=
  branch 3 5 5517840 5517840 step156 step157 (by decide +kernel)

theorem step159 : No 2 6 28544218208 :=
  branch 4 5 4281120 2380560 case26 case46 (by decide +kernel)

theorem step160 : No 2 6 19962672224 :=
  branch 4 5 3232800 283425 case33 case43 (by decide +kernel)

theorem step161 : No 2 6 28552606816 :=
  branch 3 5 5517840 5517840 step159 step160 (by decide +kernel)

theorem step162 : No 2 6 28686824544 :=
  branch 3 4 5517840 5517840 step158 step161 (by decide +kernel)

theorem step163 : No 2 6 32981791840 :=
  branch 2 5 5517840 5517840 step155 step162 (by decide +kernel)

theorem step164 : No 2 6 32902034528 :=
  branch 4 5 5325600 5517840 case15 case17 (by decide +kernel)

theorem step165 : No 2 6 24320488544 :=
  branch 4 5 4281120 2380560 case22 case49 (by decide +kernel)

theorem step166 : No 2 6 32910423136 :=
  branch 3 5 5517840 5517840 step164 step165 (by decide +kernel)

theorem step167 : No 2 6 32772011104 :=
  branch 4 5 5325600 4281120 case12 case23 (by decide +kernel)

theorem step168 : No 2 6 24190465120 :=
  branch 4 5 4281120 3232800 case19 case35 (by decide +kernel)

theorem step169 : No 2 6 32780399712 :=
  branch 3 5 5517840 5517840 step167 step168 (by decide +kernel)

theorem step170 : No 2 6 32914617440 :=
  branch 3 4 5517840 5517840 step166 step169 (by decide +kernel)

theorem step171 : No 2 6 28607198304 :=
  branch 4 5 4273440 2372880 case25 case48 (by decide +kernel)

theorem step172 : No 2 6 20025652320 :=
  branch 4 5 3232800 218145 case32 case44 (by decide +kernel)

theorem step173 : No 2 6 28615586912 :=
  branch 3 5 5517840 5517840 step171 step172 (by decide +kernel)

theorem step174 : No 2 6 28477174880 :=
  branch 4 5 266805 3232800 case31 case34 (by decide +kernel)

theorem step175 : No 2 6 19895628896 :=
  branch 4 5 3232800 152625 case30 case30 (by decide +kernel)

theorem step176 : No 2 6 28485563488 :=
  branch 3 5 5517840 5517840 step174 step175 (by decide +kernel)

theorem step177 : No 2 6 28619781216 :=
  branch 3 4 5517840 5517840 step173 step176 (by decide +kernel)

theorem step178 : No 2 6 32914748512 :=
  branch 2 5 5517840 5517840 step170 step177 (by decide +kernel)

theorem step179 : No 2 6 32981857376 :=
  branch 2 4 5517840 5517840 step163 step178 (by decide +kernel)

theorem step180 : No 2 6 32981890144 :=
  branch 2 3 5517840 5514000 step179 step179 (by decide +kernel)

theorem step181 : No 2 6 30821596256 :=
  branch 4 5 5448000 2437440 case17 case49 (by decide +kernel)

theorem step182 : No 2 6 22240050272 :=
  branch 4 5 2314560 344625 case48 case44 (by decide +kernel)

theorem step183 : No 2 6 30829984864 :=
  branch 3 5 5517840 5517840 step181 step182 (by decide +kernel)

theorem step184 : No 2 6 30691572832 :=
  branch 4 5 4346160 2314560 case26 case46 (by decide +kernel)

theorem step185 : No 2 6 22110026848 :=
  branch 4 5 3297600 217665 case33 case43 (by decide +kernel)

theorem step186 : No 2 6 30699961440 :=
  branch 3 5 5517840 5517840 step184 step185 (by decide +kernel)

theorem step187 : No 2 6 30834179168 :=
  branch 3 4 5517840 5517840 step183 step186 (by decide +kernel)

theorem step188 : No 2 6 26526760032 :=
  branch 4 5 1393440 344865 case55 case20 (by decide +kernel)

theorem step189 : No 2 6 17945214048 :=
  branch 4 5 283425 344865 case21 case2 (by decide +kernel)

theorem step190 : No 2 6 26535148640 :=
  branch 3 5 5517840 5517840 step188 step189 (by decide +kernel)

theorem step191 : No 2 6 26396736608 :=
  branch 4 5 2184240 283425 case46 case13 (by decide +kernel)

theorem step192 : No 2 6 17815190624 :=
  branch 4 5 152625 283425 case43 case3 (by decide +kernel)

theorem step193 : No 2 6 26405125216 :=
  branch 3 5 5517840 5517840 step191 step192 (by decide +kernel)

theorem step194 : No 2 6 26539342944 :=
  branch 3 4 5517840 5517840 step190 step193 (by decide +kernel)

theorem step195 : No 2 6 30834310240 :=
  branch 2 5 5517840 5517840 step187 step194 (by decide +kernel)

theorem step196 : No 2 6 30754552928 :=
  branch 4 5 5325600 1201200 case16 case55 (by decide +kernel)

theorem step197 : No 2 6 22173006944 :=
  branch 4 5 2184240 152625 case45 case20 (by decide +kernel)

theorem step198 : No 2 6 30762941536 :=
  branch 3 5 5517840 5517840 step196 step197 (by decide +kernel)

theorem step199 : No 2 6 30624529504 :=
  branch 4 5 4281120 2184240 case21 case50 (by decide +kernel)

theorem step200 : No 2 6 22042983520 :=
  branch 4 5 2184240 152625 case43 case19 (by decide +kernel)

theorem step201 : No 2 6 30632918112 :=
  branch 3 5 5517840 5517840 step199 step200 (by decide +kernel)

theorem step202 : No 2 6 30767135840 :=
  branch 3 4 5517840 5517840 step198 step201 (by decide +kernel)

theorem step203 : No 2 6 26459716704 :=
  branch 4 5 3278145 148785 case47 case21 (by decide +kernel)

theorem step204 : No 2 6 17878170720 :=
  branch 4 5 1070130 152625 case42 case2 (by decide +kernel)

theorem step205 : No 2 6 26468105312 :=
  branch 3 5 5517840 5517840 step203 step204 (by decide +kernel)

theorem step206 : No 2 6 26329693280 :=
  branch 4 5 152625 152625 case42 case12 (by decide +kernel)

theorem step207 : No 2 6 17748147296 :=
  branch 4 5 2184240 152625 case40 case0 (by decide +kernel)

theorem step208 : No 2 6 26338081888 :=
  branch 3 5 5517840 5517840 step206 step207 (by decide +kernel)

theorem step209 : No 2 6 26472299616 :=
  branch 3 4 5517840 5517840 step205 step208 (by decide +kernel)

theorem step210 : No 2 6 30767266912 :=
  branch 2 5 5517840 5517840 step202 step209 (by decide +kernel)

theorem step211 : No 2 6 30834375776 :=
  branch 2 4 5517840 5517840 step195 step210 (by decide +kernel)

theorem step212 : No 2 6 30834408544 :=
  branch 2 3 5517840 5514000 step211 step211 (by decide +kernel)

theorem step213 : No 2 6 32981892192 :=
  branch 1 5 5517840 5517840 step180 step212 (by decide +kernel)

theorem step214 : No 2 6 33015446624 :=
  branch 1 4 5517840 5517840 step148 step213 (by decide +kernel)

theorem step215 : No 2 6 32968554080 :=
  branch 4 5 5448000 4530480 case15 case25 (by decide +kernel)

theorem step216 : No 2 6 24387008096 :=
  branch 4 5 5448000 3490305 case16 case47 (by decide +kernel)

theorem step217 : No 2 6 32976942688 :=
  branch 3 5 5517840 5517840 step215 step216 (by decide +kernel)

theorem step218 : No 2 6 32981136992 :=
  branch 3 4 5517840 5456400 step217 step217 (by decide +kernel)

theorem step219 : No 2 6 28673717856 :=
  branch 4 5 5379120 2430000 case17 case48 (by decide +kernel)

theorem step220 : No 2 6 20092171872 :=
  branch 4 5 1323600 340545 case55 case21 (by decide +kernel)

theorem step221 : No 2 6 28682106464 :=
  branch 3 5 5517840 5517840 step219 step220 (by decide +kernel)

theorem step222 : No 2 6 28686300768 :=
  branch 3 4 5517840 5456400 step221 step221 (by decide +kernel)

theorem step223 : No 2 6 32981268064 :=
  branch 2 5 5517840 5517840 step218 step222 (by decide +kernel)

theorem step224 : No 2 6 32901510752 :=
  branch 4 5 5379120 5379120 case15 case16 (by decide +kernel)

theorem step225 : No 2 6 24319964768 :=
  branch 4 5 5325600 1254720 case17 case55 (by decide +kernel)

theorem step226 : No 2 6 32909899360 :=
  branch 3 5 5517840 5517840 step224 step225 (by decide +kernel)

theorem step227 : No 2 6 32771487328 :=
  branch 4 5 5325600 5325600 case13 case14 (by decide +kernel)

theorem step228 : No 2 6 24189941344 :=
  branch 4 5 4281120 266805 case20 case51 (by decide +kernel)

theorem step229 : No 2 6 32779875936 :=
  branch 3 5 5517840 5517840 step227 step228 (by decide +kernel)

theorem step230 : No 2 6 32914093664 :=
  branch 3 4 5517840 5517840 step226 step229 (by decide +kernel)

theorem step231 : No 2 6 28606674528 :=
  branch 4 5 4330800 2299200 case22 case45 (by decide +kernel)

theorem step232 : No 2 6 20025128544 :=
  branch 4 5 2180400 206145 case49 case20 (by decide +kernel)

theorem step233 : No 2 6 28615063136 :=
  branch 3 5 5517840 5517840 step231 step232 (by decide +kernel)

theorem step234 : No 2 6 19895105120 :=
  branch 4 5 2184240 5444100 case44 case31 (by decide +kernel)

theorem step235 : No 2 6 28485039712 :=
  branch 3 5 5509920 5517840 step228 step234 (by decide +kernel)

theorem step236 : No 2 6 28619257440 :=
  branch 3 4 5517840 5517840 step233 step235 (by decide +kernel)

theorem step237 : No 2 6 32914224736 :=
  branch 2 5 5517840 5517840 step230 step236 (by decide +kernel)

theorem step238 : No 2 6 32981333600 :=
  branch 2 4 5517840 5517840 step223 step237 (by decide +kernel)

theorem step239 : No 2 6 32908883552 :=
  branch 3 5 5509920 5509920 step108 step134 (by decide +kernel)

theorem step240 : No 2 6 32913077856 :=
  branch 3 4 5517840 5456400 step239 step239 (by decide +kernel)

theorem step241 : No 2 6 28614047328 :=
  branch 3 5 5509920 5509920 step109 step135 (by decide +kernel)

theorem step242 : No 2 6 28618241632 :=
  branch 3 4 5517840 5456400 step241 step241 (by decide +kernel)

theorem step243 : No 2 6 32913208928 :=
  branch 2 5 5517840 5517840 step240 step242 (by decide +kernel)

theorem step244 : No 2 6 32980317792 :=
  branch 2 4 5456400 5517840 step237 step243 (by decide +kernel)

theorem step245 : No 2 6 32981366368 :=
  branch 2 3 5517840 5517840 step238 step244 (by decide +kernel)

theorem step246 : No 2 6 30821072480 :=
  branch 4 5 4399440 3416400 case22 case32 (by decide +kernel)

theorem step247 : No 2 6 22239526496 :=
  branch 4 5 2371920 1323090 case45 case42 (by decide +kernel)

theorem step248 : No 2 6 30829461088 :=
  branch 3 5 5517840 5517840 step246 step247 (by decide +kernel)

theorem step249 : No 2 6 30833655392 :=
  branch 3 4 5517840 5456400 step248 step248 (by decide +kernel)

theorem step250 : No 2 6 26526236256 :=
  branch 4 5 2298960 271185 case49 case44 (by decide +kernel)

theorem step251 : No 2 6 17944690272 :=
  branch 4 5 275025 275025 case20 case2 (by decide +kernel)

theorem step252 : No 2 6 26534624864 :=
  branch 3 5 5517840 5517840 step250 step251 (by decide +kernel)

theorem step253 : No 2 6 26538819168 :=
  branch 3 4 5517840 5456400 step252 step252 (by decide +kernel)

theorem step254 : No 2 6 30833786464 :=
  branch 2 5 5517840 5517840 step249 step253 (by decide +kernel)

theorem step255 : No 2 6 30754029152 :=
  branch 4 5 4330320 3416145 case25 case47 (by decide +kernel)

theorem step256 : No 2 6 22172483168 :=
  branch 4 5 2179920 205905 case48 case21 (by decide +kernel)

theorem step257 : No 2 6 30762417760 :=
  branch 3 5 5517840 5517840 step255 step256 (by decide +kernel)

theorem step258 : No 2 6 30632394336 :=
  branch 3 5 5513520 5513520 step228 step234 (by decide +kernel)

theorem step259 : No 2 6 30766612064 :=
  branch 3 4 5517840 5517840 step257 step258 (by decide +kernel)

theorem step260 : No 2 6 26459192928 :=
  branch 4 5 3282240 1246530 case32 case42 (by decide +kernel)

theorem step261 : No 2 6 17877646944 :=
  branch 4 5 144705 206145 case44 case2 (by decide +kernel)

theorem step262 : No 2 6 26467581536 :=
  branch 3 5 5517840 5517840 step260 step261 (by decide +kernel)

theorem step263 : No 2 6 17747623520 :=
  branch 4 5 2184240 152625 case41 case1 (by decide +kernel)

theorem step264 : No 2 6 26337558112 :=
  branch 3 5 5509920 5517840 step234 step263 (by decide +kernel)

theorem step265 : No 2 6 26471775840 :=
  branch 3 4 5517840 5517840 step262 step264 (by decide +kernel)

theorem step266 : No 2 6 30766743136 :=
  branch 2 5 5517840 5517840 step259 step265 (by decide +kernel)

theorem step267 : No 2 6 30833852000 :=
  branch 2 4 5517840 5517840 step254 step266 (by decide +kernel)

theorem step268 : No 2 6 30761401952 :=
  branch 3 5 5509920 5509920 step115 step141 (by decide +kernel)

theorem step269 : No 2 6 30765596256 :=
  branch 3 4 5517840 5456400 step268 step268 (by decide +kernel)

theorem step270 : No 2 6 26466565728 :=
  branch 3 5 5509920 5509920 step116 step142 (by decide +kernel)

theorem step271 : No 2 6 26470760032 :=
  branch 3 4 5517840 5456400 step270 step270 (by decide +kernel)

theorem step272 : No 2 6 30765727328 :=
  branch 2 5 5517840 5517840 step269 step271 (by decide +kernel)

theorem step273 : No 2 6 30832836192 :=
  branch 2 4 5456400 5517840 step266 step272 (by decide +kernel)

theorem step274 : No 2 6 30833884768 :=
  branch 2 3 5517840 5517840 step267 step273 (by decide +kernel)

theorem step275 : No 2 6 32981368416 :=
  branch 1 5 5517840 5517840 step245 step274 (by decide +kernel)

theorem step276 : No 2 6 33014922848 :=
  branch 1 4 5456400 5517840 step213 step275 (by decide +kernel)

theorem step277 : No 2 6 33015447136 :=
  branch 1 3 5517840 5517840 step214 step276 (by decide +kernel)

theorem step278 : No 2 6 33015447392 :=
  branch 1 2 5517840 5517600 step277 step277 (by decide +kernel)

theorem step279 : No 2 6 34089189216 :=
  branch 0 5 5517840 5517840 step95 step278 (by decide +kernel)

theorem step280 : No 2 6 32985854064 :=
  branch 4 5 5517570 4534530 case50 case50 (by decide +kernel)

theorem step281 : No 2 6 24404308080 :=
  branch 4 5 2298960 2441475 case51 case34 (by decide +kernel)

theorem step282 : No 2 6 32994242672 :=
  branch 3 5 5517840 5517840 step280 step281 (by decide +kernel)

theorem step283 : No 2 6 24274284656 :=
  branch 4 5 4346115 2380035 case35 case35 (by decide +kernel)

theorem step284 : No 2 6 32864219248 :=
  branch 3 5 4534800 5517840 step281 step283 (by decide +kernel)

theorem step285 : No 2 6 32998436976 :=
  branch 3 4 5517840 5517840 step282 step284 (by decide +kernel)

theorem step286 : No 2 6 28691017840 :=
  branch 4 5 5517825 1393410 case55 case46 (by decide +kernel)

theorem step287 : No 2 6 20109471856 :=
  branch 4 5 2118675 2442000 case47 case42 (by decide +kernel)

theorem step288 : No 2 6 28699406448 :=
  branch 3 5 5517840 5517840 step286 step287 (by decide +kernel)

theorem step289 : No 2 6 28560994416 :=
  branch 4 5 3232770 1331970 case48 case45 (by decide +kernel)

theorem step290 : No 2 6 19979448432 :=
  branch 4 5 2184195 1331970 case33 case43 (by decide +kernel)

theorem step291 : No 2 6 28569383024 :=
  branch 3 5 5517840 5517840 step289 step290 (by decide +kernel)

theorem step292 : No 2 6 28703600752 :=
  branch 3 4 5517840 5517840 step288 step291 (by decide +kernel)

theorem step293 : No 2 6 32998568048 :=
  branch 2 5 5517840 5517840 step285 step292 (by decide +kernel)

theorem step294 : No 2 6 28623974512 :=
  branch 4 5 3228930 1262850 case49 case49 (by decide +kernel)

theorem step295 : No 2 6 20042428528 :=
  branch 4 5 2184195 1266690 case32 case44 (by decide +kernel)

theorem step296 : No 2 6 28632363120 :=
  branch 3 5 5517840 5517840 step294 step295 (by decide +kernel)

theorem step297 : No 2 6 19912405104 :=
  branch 4 5 2184195 1201155 case30 case30 (by decide +kernel)

theorem step298 : No 2 6 28502339696 :=
  branch 3 5 4534800 5517840 step295 step297 (by decide +kernel)

theorem step299 : No 2 6 28636557424 :=
  branch 3 4 5517840 5517840 step296 step298 (by decide +kernel)

theorem step300 : No 2 6 32931524720 :=
  branch 2 5 4534800 5517840 step292 step299 (by decide +kernel)

theorem step301 : No 2 6 32998633584 :=
  branch 2 4 5517840 5517840 step293 step300 (by decide +kernel)

theorem step302 : No 2 6 32998666352 :=
  branch 2 3 5517840 5514000 step301 step301 (by decide +kernel)

theorem step303 : No 2 6 30838372464 :=
  branch 4 5 5517840 3490320 case27 case37 (by decide +kernel)

theorem step304 : No 2 6 22256826480 :=
  branch 4 5 283425 344865 case39 case32 (by decide +kernel)

theorem step305 : No 2 6 30846761072 :=
  branch 3 5 5517840 5517840 step303 step304 (by decide +kernel)

theorem step306 : No 2 6 30708349040 :=
  branch 4 5 4411920 283425 case39 case36 (by decide +kernel)

theorem step307 : No 2 6 22126803056 :=
  branch 4 5 4411920 283425 case38 case33 (by decide +kernel)

theorem step308 : No 2 6 30716737648 :=
  branch 3 5 5517840 5517840 step306 step307 (by decide +kernel)

theorem step309 : No 2 6 30850955376 :=
  branch 3 4 5517840 5517840 step305 step308 (by decide +kernel)

theorem step310 : No 2 6 26543536240 :=
  branch 4 5 344865 344865 case27 case22 (by decide +kernel)

theorem step311 : No 2 6 17961990256 :=
  branch 4 5 283425 344865 case23 case4 (by decide +kernel)

theorem step312 : No 2 6 26551924848 :=
  branch 3 5 5517840 5517840 step310 step311 (by decide +kernel)

theorem step313 : No 2 6 26413512816 :=
  branch 4 5 218145 283425 case37 case15 (by decide +kernel)

theorem step314 : No 2 6 17831966832 :=
  branch 4 5 218145 283425 case35 case6 (by decide +kernel)

theorem step315 : No 2 6 26421901424 :=
  branch 3 5 5517840 5517840 step313 step314 (by decide +kernel)

theorem step316 : No 2 6 26556119152 :=
  branch 3 4 5517840 5517840 step312 step315 (by decide +kernel)

theorem step317 : No 2 6 30851086448 :=
  branch 2 5 5517840 5517840 step309 step316 (by decide +kernel)

theorem step318 : No 2 6 30771329136 :=
  branch 4 5 5391120 218145 case52 case29 (by decide +kernel)

theorem step319 : No 2 6 22189783152 :=
  branch 4 5 1070130 218145 case36 case25 (by decide +kernel)

theorem step320 : No 2 6 30779717744 :=
  branch 3 5 5517840 5517840 step318 step319 (by decide +kernel)

theorem step321 : No 2 6 30641305712 :=
  branch 4 5 87090 218145 case47 case28 (by decide +kernel)

theorem step322 : No 2 6 22059759728 :=
  branch 4 5 1070130 218145 case33 case24 (by decide +kernel)

theorem step323 : No 2 6 30649694320 :=
  branch 3 5 5517840 5517840 step321 step322 (by decide +kernel)

theorem step324 : No 2 6 30783912048 :=
  branch 3 4 5517840 5517840 step320 step323 (by decide +kernel)

theorem step325 : No 2 6 26476492912 :=
  branch 4 5 1066290 214305 case39 case26 (by decide +kernel)

theorem step326 : No 2 6 17894946928 :=
  branch 4 5 218145 218145 case34 case11 (by decide +kernel)

theorem step327 : No 2 6 26484881520 :=
  branch 3 5 5517840 5517840 step325 step326 (by decide +kernel)

theorem step328 : No 2 6 26346469488 :=
  branch 4 5 1070130 218145 case32 case18 (by decide +kernel)

theorem step329 : No 2 6 17764923504 :=
  branch 4 5 1070130 218145 case30 case10 (by decide +kernel)

theorem step330 : No 2 6 26354858096 :=
  branch 3 5 5517840 5517840 step328 step329 (by decide +kernel)

theorem step331 : No 2 6 26489075824 :=
  branch 3 4 5517840 5517840 step327 step330 (by decide +kernel)

theorem step332 : No 2 6 30784043120 :=
  branch 2 5 5517840 5517840 step324 step331 (by decide +kernel)

theorem step333 : No 2 6 30851151984 :=
  branch 2 4 5517840 5517840 step317 step332 (by decide +kernel)

theorem step334 : No 2 6 30851184752 :=
  branch 2 3 5517840 5514000 step333 step333 (by decide +kernel)

theorem step335 : No 2 6 32998668400 :=
  branch 1 5 5517840 5517840 step302 step334 (by decide +kernel)

theorem step336 : No 2 6 30804819056 :=
  branch 4 5 5386560 2437440 case54 case54 (by decide +kernel)

theorem step337 : No 2 6 22223273072 :=
  branch 4 5 1069890 283185 case37 case49 (by decide +kernel)

theorem step338 : No 2 6 30813207664 :=
  branch 3 5 5517840 5517840 step336 step337 (by decide +kernel)

theorem step339 : No 2 6 22093249648 :=
  branch 4 5 1069890 86850 case35 case35 (by decide +kernel)

theorem step340 : No 2 6 30683184240 :=
  branch 3 5 4534800 5517840 step337 step339 (by decide +kernel)

theorem step341 : No 2 6 30817401968 :=
  branch 3 4 5517840 5517840 step338 step340 (by decide +kernel)

theorem step342 : No 2 6 26509982832 :=
  branch 4 5 1070130 283425 case27 case17 (by decide +kernel)

theorem step343 : No 2 6 17928436848 :=
  branch 4 5 152625 283425 case50 case8 (by decide +kernel)

theorem step344 : No 2 6 26518371440 :=
  branch 3 5 5517840 5517840 step342 step343 (by decide +kernel)

theorem step345 : No 2 6 26379959408 :=
  branch 4 5 1070130 87090 case22 case15 (by decide +kernel)

theorem step346 : No 2 6 17798413424 :=
  branch 4 5 1070130 87090 case19 case6 (by decide +kernel)

theorem step347 : No 2 6 26388348016 :=
  branch 3 5 5517840 5517840 step345 step346 (by decide +kernel)

theorem step348 : No 2 6 26522565744 :=
  branch 3 4 5517840 5517840 step344 step347 (by decide +kernel)

theorem step349 : No 2 6 30817533040 :=
  branch 2 5 5517840 5517840 step341 step348 (by decide +kernel)

theorem step350 : No 2 6 26442939504 :=
  branch 4 5 1066290 83250 case23 case23 (by decide +kernel)

theorem step351 : No 2 6 17861393520 :=
  branch 4 5 1070130 87090 case12 case4 (by decide +kernel)

theorem step352 : No 2 6 26451328112 :=
  branch 3 5 5517840 5517840 step350 step351 (by decide +kernel)

theorem step353 : No 2 6 17731370096 :=
  branch 4 5 1070130 87090 case0 case0 (by decide +kernel)

theorem step354 : No 2 6 26321304688 :=
  branch 3 5 4534800 5517840 step351 step353 (by decide +kernel)

theorem step355 : No 2 6 26455522416 :=
  branch 3 4 5517840 5517840 step352 step354 (by decide +kernel)

theorem step356 : No 2 6 30750489712 :=
  branch 2 5 4534800 5517840 step348 step355 (by decide +kernel)

theorem step357 : No 2 6 30817598576 :=
  branch 2 4 5517840 5517840 step349 step356 (by decide +kernel)

theorem step358 : No 2 6 30817631344 :=
  branch 2 3 5517840 5514000 step357 step357 (by decide +kernel)

theorem step359 : No 2 6 32965114992 :=
  branch 1 5 4534800 5517840 step334 step358 (by decide +kernel)

theorem step360 : No 2 6 32998669424 :=
  branch 1 4 5517840 5517840 step335 step359 (by decide +kernel)

theorem step361 : No 2 6 32985330288 :=
  branch 4 5 5517840 4534800 case28 case28 (by decide +kernel)

theorem step362 : No 2 6 24403784304 :=
  branch 4 5 5517840 3490320 case29 case36 (by decide +kernel)

theorem step363 : No 2 6 32993718896 :=
  branch 3 5 5517840 5517840 step361 step362 (by decide +kernel)

theorem step364 : No 2 6 24273760880 :=
  branch 4 5 4346115 2380035 case37 case37 (by decide +kernel)

theorem step365 : No 2 6 32863695472 :=
  branch 3 5 4534800 5517840 step362 step364 (by decide +kernel)

theorem step366 : No 2 6 32997913200 :=
  branch 3 4 5517840 5517840 step363 step365 (by decide +kernel)

theorem step367 : No 2 6 20108948080 :=
  branch 4 5 344865 344865 case52 case45 (by decide +kernel)

theorem step368 : No 2 6 28698882672 :=
  branch 3 5 5509920 5517840 step362 step367 (by decide +kernel)

theorem step369 : No 2 6 28560470640 :=
  branch 4 5 5391120 1331970 case53 case52 (by decide +kernel)

theorem step370 : No 2 6 19978924656 :=
  branch 4 5 2184195 283425 case36 case46 (by decide +kernel)

theorem step371 : No 2 6 28568859248 :=
  branch 3 5 5517840 5517840 step369 step370 (by decide +kernel)

theorem step372 : No 2 6 28703076976 :=
  branch 3 4 5517840 5517840 step368 step371 (by decide +kernel)

theorem step373 : No 2 6 32998044272 :=
  branch 2 5 5517840 5517840 step366 step372 (by decide +kernel)

theorem step374 : No 2 6 20041904752 :=
  branch 4 5 2180355 275745 case39 case48 (by decide +kernel)

theorem step375 : No 2 6 28631839344 :=
  branch 3 5 5509920 5517840 step364 step374 (by decide +kernel)

theorem step376 : No 2 6 19911881328 :=
  branch 4 5 1070130 87090 case34 case34 (by decide +kernel)

theorem step377 : No 2 6 28501815920 :=
  branch 3 5 4534800 5517840 step374 step376 (by decide +kernel)

theorem step378 : No 2 6 28636033648 :=
  branch 3 4 5517840 5517840 step375 step377 (by decide +kernel)

theorem step379 : No 2 6 32931000944 :=
  branch 2 5 4534800 5517840 step372 step378 (by decide +kernel)

theorem step380 : No 2 6 32998109808 :=
  branch 2 4 5517840 5517840 step373 step379 (by decide +kernel)

theorem step381 : No 2 6 32992703088 :=
  branch 3 5 5509920 5509920 step280 step303 (by decide +kernel)

theorem step382 : No 2 6 32862679664 :=
  branch 3 5 4526880 5509920 step303 step336 (by decide +kernel)

theorem step383 : No 2 6 32996897392 :=
  branch 3 4 5517840 5517840 step381 step382 (by decide +kernel)

theorem step384 : No 2 6 28697866864 :=
  branch 3 5 5509920 5509920 step281 step304 (by decide +kernel)

theorem step385 : No 2 6 28567843440 :=
  branch 3 5 4526880 5509920 step306 step337 (by decide +kernel)

theorem step386 : No 2 6 28702061168 :=
  branch 3 4 5517840 5517840 step384 step385 (by decide +kernel)

theorem step387 : No 2 6 32997028464 :=
  branch 2 5 5517840 5517840 step383 step386 (by decide +kernel)

theorem step388 : No 2 6 28630823536 :=
  branch 3 5 5509920 5509920 step283 step307 (by decide +kernel)

theorem step389 : No 2 6 28500800112 :=
  branch 3 5 4526880 5509920 step307 step339 (by decide +kernel)

theorem step390 : No 2 6 28635017840 :=
  branch 3 4 5517840 5517840 step388 step389 (by decide +kernel)

theorem step391 : No 2 6 32929985136 :=
  branch 2 5 4534800 5517840 step386 step390 (by decide +kernel)

theorem step392 : No 2 6 32997094000 :=
  branch 2 4 5517840 5517840 step387 step391 (by decide +kernel)

theorem step393 : No 2 6 32998142576 :=
  branch 2 3 5517840 5517840 step380 step392 (by decide +kernel)

theorem step394 : No 2 6 30846237296 :=
  branch 3 5 5513520 5513520 step362 step367 (by decide +kernel)

theorem step395 : No 2 6 30716213872 :=
  branch 3 5 4530480 5513520 step369 step374 (by decide +kernel)

theorem step396 : No 2 6 30850431600 :=
  branch 3 4 5517840 5517840 step394 step395 (by decide +kernel)

theorem step397 : No 2 6 17961466480 :=
  branch 4 5 344865 344865 case14 case5 (by decide +kernel)

theorem step398 : No 2 6 26551401072 :=
  branch 3 5 5509920 5517840 step367 step397 (by decide +kernel)

theorem step399 : No 2 6 26412989040 :=
  branch 4 5 1062210 283425 case29 case16 (by decide +kernel)

theorem step400 : No 2 6 17831443056 :=
  branch 4 5 5247540 283425 case51 case7 (by decide +kernel)

theorem step401 : No 2 6 26421377648 :=
  branch 3 5 5517840 5517840 step399 step400 (by decide +kernel)

theorem step402 : No 2 6 26555595376 :=
  branch 3 4 5517840 5517840 step398 step401 (by decide +kernel)

theorem step403 : No 2 6 30850562672 :=
  branch 2 5 5517840 5517840 step396 step402 (by decide +kernel)

theorem step404 : No 2 6 30779193968 :=
  branch 3 5 5509920 5509920 step369 step399 (by decide +kernel)

theorem step405 : No 2 6 22059235952 :=
  branch 4 5 1069890 87090 case26 case25 (by decide +kernel)

theorem step406 : No 2 6 30649170544 :=
  branch 3 5 4530480 5517840 step399 step405 (by decide +kernel)

theorem step407 : No 2 6 30783388272 :=
  branch 3 4 5517840 5517840 step404 step406 (by decide +kernel)

theorem step408 : No 2 6 26484357744 :=
  branch 3 5 5509920 5509920 step370 step400 (by decide +kernel)

theorem step409 : No 2 6 17764399728 :=
  branch 4 5 4526595 87090 case31 case11 (by decide +kernel)

theorem step410 : No 2 6 26354334320 :=
  branch 3 5 4526880 5517840 step405 step409 (by decide +kernel)

theorem step411 : No 2 6 26488552048 :=
  branch 3 4 5517840 5517840 step408 step410 (by decide +kernel)

theorem step412 : No 2 6 30783519344 :=
  branch 2 5 5517840 5517840 step407 step411 (by decide +kernel)

theorem step413 : No 2 6 30850628208 :=
  branch 2 4 5517840 5517840 step403 step412 (by decide +kernel)

theorem step414 : No 2 6 30845221488 :=
  branch 3 5 5509920 5509920 step286 step310 (by decide +kernel)

theorem step415 : No 2 6 30715198064 :=
  branch 3 5 4526880 5509920 step318 step342 (by decide +kernel)

theorem step416 : No 2 6 30849415792 :=
  branch 3 4 5517840 5517840 step414 step415 (by decide +kernel)

theorem step417 : No 2 6 26550385264 :=
  branch 3 5 5509920 5509920 step287 step311 (by decide +kernel)

theorem step418 : No 2 6 26420361840 :=
  branch 3 5 4526880 5509920 step321 step343 (by decide +kernel)

theorem step419 : No 2 6 26554579568 :=
  branch 3 4 5517840 5517840 step417 step418 (by decide +kernel)

theorem step420 : No 2 6 30849546864 :=
  branch 2 5 5517840 5517840 step416 step419 (by decide +kernel)

theorem step421 : No 2 6 30778178160 :=
  branch 3 5 5509920 5509920 step289 step313 (by decide +kernel)

theorem step422 : No 2 6 30648154736 :=
  branch 3 5 4526880 5509920 step319 step345 (by decide +kernel)

theorem step423 : No 2 6 30782372464 :=
  branch 3 4 5517840 5517840 step421 step422 (by decide +kernel)

theorem step424 : No 2 6 26483341936 :=
  branch 3 5 5509920 5509920 step290 step314 (by decide +kernel)

theorem step425 : No 2 6 26353318512 :=
  branch 3 5 4526880 5509920 step322 step346 (by decide +kernel)

theorem step426 : No 2 6 26487536240 :=
  branch 3 4 5517840 5517840 step424 step425 (by decide +kernel)

theorem step427 : No 2 6 30782503536 :=
  branch 2 5 5517840 5517840 step423 step426 (by decide +kernel)

theorem step428 : No 2 6 30849612400 :=
  branch 2 4 5517840 5517840 step420 step427 (by decide +kernel)

theorem step429 : No 2 6 30850660976 :=
  branch 2 3 5517840 5517840 step413 step428 (by decide +kernel)

theorem step430 : No 2 6 32998144624 :=
  branch 1 5 5517840 5517840 step393 step429 (by decide +kernel)

theorem step431 : No 2 6 30812683888 :=
  branch 3 5 5513520 5513520 step364 step370 (by decide +kernel)

theorem step432 : No 2 6 30682660464 :=
  branch 3 5 4530480 5513520 step370 step376 (by decide +kernel)

theorem step433 : No 2 6 30816878192 :=
  branch 3 4 5517840 5517840 step431 step432 (by decide +kernel)

theorem step434 : No 2 6 26517847664 :=
  branch 3 5 5509920 5513520 step374 step400 (by decide +kernel)

theorem step435 : No 2 6 26387824240 :=
  branch 3 5 5513520 5513520 step405 step409 (by decide +kernel)

theorem step436 : No 2 6 26522041968 :=
  branch 3 4 5517840 5517840 step434 step435 (by decide +kernel)

theorem step437 : No 2 6 30817009264 :=
  branch 2 5 5517840 5517840 step433 step436 (by decide +kernel)

theorem step438 : No 2 6 26450804336 :=
  branch 3 5 5509920 5509920 step376 step409 (by decide +kernel)

theorem step439 : No 2 6 17730846320 :=
  branch 4 5 1070130 87090 case1 case1 (by decide +kernel)

theorem step440 : No 2 6 26320780912 :=
  branch 3 5 4526880 5517840 step409 step439 (by decide +kernel)

theorem step441 : No 2 6 26454998640 :=
  branch 3 4 5517840 5517840 step438 step440 (by decide +kernel)

theorem step442 : No 2 6 30749965936 :=
  branch 2 5 4534800 5517840 step436 step441 (by decide +kernel)

theorem step443 : No 2 6 30817074800 :=
  branch 2 4 5517840 5517840 step437 step442 (by decide +kernel)

theorem step444 : No 2 6 30811668080 :=
  branch 3 5 5509920 5509920 step294 step325 (by decide +kernel)

theorem step445 : No 2 6 30681644656 :=
  branch 3 5 4526880 5509920 step325 step350 (by decide +kernel)

theorem step446 : No 2 6 30815862384 :=
  branch 3 4 5517840 5517840 step444 step445 (by decide +kernel)

theorem step447 : No 2 6 26516831856 :=
  branch 3 5 5509920 5509920 step295 step326 (by decide +kernel)

theorem step448 : No 2 6 26386808432 :=
  branch 3 5 4526880 5509920 step328 step351 (by decide +kernel)

theorem step449 : No 2 6 26521026160 :=
  branch 3 4 5517840 5517840 step447 step448 (by decide +kernel)

theorem step450 : No 2 6 30815993456 :=
  branch 2 5 5517840 5517840 step446 step449 (by decide +kernel)

theorem step451 : No 2 6 26449788528 :=
  branch 3 5 5509920 5509920 step297 step329 (by decide +kernel)

theorem step452 : No 2 6 26319765104 :=
  branch 3 5 4526880 5509920 step329 step353 (by decide +kernel)

theorem step453 : No 2 6 26453982832 :=
  branch 3 4 5517840 5517840 step451 step452 (by decide +kernel)

theorem step454 : No 2 6 30748950128 :=
  branch 2 5 4534800 5517840 step449 step453 (by decide +kernel)

theorem step455 : No 2 6 30816058992 :=
  branch 2 4 5517840 5517840 step450 step454 (by decide +kernel)

theorem step456 : No 2 6 30817107568 :=
  branch 2 3 5517840 5517840 step443 step455 (by decide +kernel)

theorem step457 : No 2 6 32964591216 :=
  branch 1 5 4534800 5517840 step429 step456 (by decide +kernel)

theorem step458 : No 2 6 32998145648 :=
  branch 1 4 5517840 5517840 step430 step457 (by decide +kernel)

theorem step459 : No 2 6 32998669936 :=
  branch 1 3 5517840 5517840 step360 step458 (by decide +kernel)

theorem step460 : No 2 6 32998670192 :=
  branch 1 2 5517840 5517600 step459 step459 (by decide +kernel)

theorem step461 : No 2 6 34072412016 :=
  branch 0 5 4534800 5517840 step278 step460 (by decide +kernel)

theorem step462 : No 2 6 34089189232 :=
  branch 0 4 5517840 5517840 step279 step461 (by decide +kernel)

theorem step463 : No 2 6 32985591928 :=
  branch 4 5 5447940 3481860 case23 case23 (by decide +kernel)

theorem step464 : No 2 6 24404045944 :=
  branch 4 5 4399365 2437380 case14 case23 (by decide +kernel)

theorem step465 : No 2 6 32993980536 :=
  branch 3 5 5517840 5517840 step463 step464 (by decide +kernel)

theorem step466 : No 2 6 32998174840 :=
  branch 3 4 5517840 5456400 step465 step465 (by decide +kernel)

theorem step467 : No 2 6 28690755704 :=
  branch 4 5 3281925 2429700 case17 case26 (by decide +kernel)

theorem step468 : No 2 6 20109209720 :=
  branch 4 5 1323525 1389060 case16 case21 (by decide +kernel)

theorem step469 : No 2 6 28699144312 :=
  branch 3 5 5517840 5517840 step467 step468 (by decide +kernel)

theorem step470 : No 2 6 28703338616 :=
  branch 3 4 5517840 5456400 step469 step469 (by decide +kernel)

theorem step471 : No 2 6 32998305912 :=
  branch 2 5 5517840 5517840 step466 step470 (by decide +kernel)

theorem step472 : No 2 6 28623712376 :=
  branch 4 5 3282180 2299140 case22 case22 (by decide +kernel)

theorem step473 : No 2 6 20042166392 :=
  branch 4 5 2176260 1254660 case25 case20 (by decide +kernel)

theorem step474 : No 2 6 28632100984 :=
  branch 3 5 5517840 5517840 step472 step473 (by decide +kernel)

theorem step475 : No 2 6 19912142968 :=
  branch 4 5 3412560 4395600 case31 case31 (by decide +kernel)

theorem step476 : No 2 6 28502077560 :=
  branch 3 5 4534800 5517840 step473 step475 (by decide +kernel)

theorem step477 : No 2 6 28636295288 :=
  branch 3 4 5517840 5517840 step474 step476 (by decide +kernel)

theorem step478 : No 2 6 32931262584 :=
  branch 2 5 4534800 5517840 step470 step477 (by decide +kernel)

theorem step479 : No 2 6 32998371448 :=
  branch 2 4 5517840 5517840 step471 step478 (by decide +kernel)

theorem step480 : No 2 6 28622696568 :=
  branch 4 5 3282180 2299140 case19 case19 (by decide +kernel)

theorem step481 : No 2 6 20041150584 :=
  branch 4 5 3282180 1254660 case24 case19 (by decide +kernel)

theorem step482 : No 2 6 28631085176 :=
  branch 3 5 5517840 5517840 step480 step481 (by decide +kernel)

theorem step483 : No 2 6 28635279480 :=
  branch 3 4 5517840 5456400 step482 step482 (by decide +kernel)

theorem step484 : No 2 6 32930246776 :=
  branch 2 5 3490320 5517840 step477 step483 (by decide +kernel)

theorem step485 : No 2 6 32997355640 :=
  branch 2 4 5456400 5517840 step478 step484 (by decide +kernel)

theorem step486 : No 2 6 32998404216 :=
  branch 2 3 5517840 5517840 step479 step485 (by decide +kernel)

theorem step487 : No 2 6 30838110328 :=
  branch 4 5 4399365 3481860 case27 case39 (by decide +kernel)

theorem step488 : No 2 6 22256564344 :=
  branch 4 5 2371845 1393440 case52 case47 (by decide +kernel)

theorem step489 : No 2 6 30846498936 :=
  branch 3 5 5517840 5517840 step487 step488 (by decide +kernel)

theorem step490 : No 2 6 30850693240 :=
  branch 3 4 5517840 5456400 step489 step489 (by decide +kernel)

theorem step491 : No 2 6 26543274104 :=
  branch 4 5 2298885 336660 case54 case49 (by decide +kernel)

theorem step492 : No 2 6 17961728120 :=
  branch 4 5 340500 340500 case17 case8 (by decide +kernel)

theorem step493 : No 2 6 26551662712 :=
  branch 3 5 5517840 5517840 step491 step492 (by decide +kernel)

theorem step494 : No 2 6 26555857016 :=
  branch 3 4 5517840 5456400 step493 step493 (by decide +kernel)

theorem step495 : No 2 6 30850824312 :=
  branch 2 5 5517840 5517840 step490 step494 (by decide +kernel)

theorem step496 : No 2 6 30771067000 :=
  branch 4 5 4330245 1246500 case29 case52 (by decide +kernel)

theorem step497 : No 2 6 22189521016 :=
  branch 4 5 2179845 206100 case53 case16 (by decide +kernel)

theorem step498 : No 2 6 30779455608 :=
  branch 3 5 5517840 5517840 step496 step497 (by decide +kernel)

theorem step499 : No 2 6 30641043576 :=
  branch 4 5 4207125 152595 case55 case29 (by decide +kernel)

theorem step500 : No 2 6 22059497592 :=
  branch 4 5 1070115 152595 case48 case25 (by decide +kernel)

theorem step501 : No 2 6 30649432184 :=
  branch 3 5 5517840 5517840 step499 step500 (by decide +kernel)

theorem step502 : No 2 6 30783649912 :=
  branch 3 4 5517840 5517840 step498 step501 (by decide +kernel)

theorem step503 : No 2 6 26476230776 :=
  branch 4 5 2164020 206100 case37 case46 (by decide +kernel)

theorem step504 : No 2 6 17894684792 :=
  branch 4 5 144660 206100 case48 case7 (by decide +kernel)

theorem step505 : No 2 6 26484619384 :=
  branch 3 5 5517840 5517840 step503 step504 (by decide +kernel)

theorem step506 : No 2 6 26346207352 :=
  branch 4 5 1066275 148755 case49 case26 (by decide +kernel)

theorem step507 : No 2 6 17764661368 :=
  branch 4 5 1070115 152595 case44 case11 (by decide +kernel)

theorem step508 : No 2 6 26354595960 :=
  branch 3 5 5517840 5517840 step506 step507 (by decide +kernel)

theorem step509 : No 2 6 26488813688 :=
  branch 3 4 5517840 5517840 step505 step508 (by decide +kernel)

theorem step510 : No 2 6 30783780984 :=
  branch 2 5 5517840 5517840 step502 step509 (by decide +kernel)

theorem step511 : No 2 6 30850889848 :=
  branch 2 4 5517840 5517840 step495 step510 (by decide +kernel)

theorem step512 : No 2 6 30770051192 :=
  branch 4 5 3428610 1246500 case51 case45 (by decide +kernel)

theorem step513 : No 2 6 22188505208 :=
  branch 4 5 206100 206100 case36 case15 (by decide +kernel)

theorem step514 : No 2 6 30778439800 :=
  branch 3 5 5517840 5517840 step512 step513 (by decide +kernel)

theorem step515 : No 2 6 30782634104 :=
  branch 3 4 5517840 5456400 step514 step514 (by decide +kernel)

theorem step516 : No 2 6 26475214968 :=
  branch 4 5 2164020 1246500 case35 case43 (by decide +kernel)

theorem step517 : No 2 6 17893668984 :=
  branch 4 5 206100 206100 case33 case6 (by decide +kernel)

theorem step518 : No 2 6 26483603576 :=
  branch 3 5 5517840 5517840 step516 step517 (by decide +kernel)

theorem step519 : No 2 6 26487797880 :=
  branch 3 4 5517840 5456400 step518 step518 (by decide +kernel)

theorem step520 : No 2 6 30782765176 :=
  branch 2 5 5517840 5517840 step515 step519 (by decide +kernel)

theorem step521 : No 2 6 30849874040 :=
  branch 2 4 5456400 5517840 step510 step520 (by decide +kernel)

theorem step522 : No 2 6 30850922616 :=
  branch 2 3 5517840 5517840 step511 step521 (by decide +kernel)

theorem step523 : No 2 6 32998406264 :=
  branch 1 5 5517840 5517840 step486 step522 (by decide +kernel)

theorem step524 : No 2 6 30804556920 :=
  branch 4 5 3280980 2297940 case27 case27 (by decide +kernel)

theorem step525 : No 2 6 22223010936 :=
  branch 4 5 2175060 205140 case29 case55 (by decide +kernel)

theorem step526 : No 2 6 30812945528 :=
  branch 3 5 5517840 5517840 step524 step525 (by decide +kernel)

theorem step527 : No 2 6 22092987512 :=
  branch 4 5 4526115 5509155 case51 case51 (by decide +kernel)

theorem step528 : No 2 6 30682922104 :=
  branch 3 5 4534800 5517840 step525 step527 (by decide +kernel)

theorem step529 : No 2 6 30817139832 :=
  branch 3 4 5517840 5517840 step526 step528 (by decide +kernel)

theorem step530 : No 2 6 26509720696 :=
  branch 4 5 2164035 136515 case27 case55 (by decide +kernel)

theorem step531 : No 2 6 17928174712 :=
  branch 4 5 87090 344865 case55 case9 (by decide +kernel)

theorem step532 : No 2 6 26518109304 :=
  branch 3 5 5517840 5517840 step530 step531 (by decide +kernel)

theorem step533 : No 2 6 26379697272 :=
  branch 4 5 1066290 87090 case17 case16 (by decide +kernel)

theorem step534 : No 2 6 17798151288 :=
  branch 4 5 1070130 87090 case20 case7 (by decide +kernel)

theorem step535 : No 2 6 26388085880 :=
  branch 3 5 5517840 5517840 step533 step534 (by decide +kernel)

theorem step536 : No 2 6 26522303608 :=
  branch 3 4 5517840 5517840 step532 step535 (by decide +kernel)

theorem step537 : No 2 6 30817270904 :=
  branch 2 5 5517840 5517840 step529 step536 (by decide +kernel)

theorem step538 : No 2 6 26442677368 :=
  branch 4 5 1058115 75075 case50 case50 (by decide +kernel)

theorem step539 : No 2 6 17861131384 :=
  branch 4 5 1066290 83250 case21 case8 (by decide +kernel)

theorem step540 : No 2 6 26451065976 :=
  branch 3 5 5517840 5517840 step538 step539 (by decide +kernel)

theorem step541 : No 2 6 17731107960 :=
  branch 4 5 1070130 87090 case2 case2 (by decide +kernel)

theorem step542 : No 2 6 26321042552 :=
  branch 3 5 4534800 5517840 step539 step541 (by decide +kernel)

theorem step543 : No 2 6 26455260280 :=
  branch 3 4 5517840 5517840 step540 step542 (by decide +kernel)

theorem step544 : No 2 6 30750227576 :=
  branch 2 5 4534800 5517840 step536 step543 (by decide +kernel)

theorem step545 : No 2 6 30817336440 :=
  branch 2 4 5517840 5517840 step537 step544 (by decide +kernel)

theorem step546 : No 2 6 30803541112 :=
  branch 4 5 2163795 1180755 case17 case17 (by decide +kernel)

theorem step547 : No 2 6 22221995128 :=
  branch 4 5 1058115 136515 case52 case16 (by decide +kernel)

theorem step548 : No 2 6 30811929720 :=
  branch 3 5 5517840 5517840 step546 step547 (by decide +kernel)

theorem step549 : No 2 6 22091971704 :=
  branch 4 5 1066290 83250 case14 case14 (by decide +kernel)

theorem step550 : No 2 6 30681906296 :=
  branch 3 5 4534800 5517840 step547 step549 (by decide +kernel)

theorem step551 : No 2 6 30816124024 :=
  branch 3 4 5517840 5517840 step548 step550 (by decide +kernel)

theorem step552 : No 2 6 26508704888 :=
  branch 4 5 2164035 1180995 case22 case20 (by decide +kernel)

theorem step553 : No 2 6 17927158904 :=
  branch 4 5 136515 136515 case46 case7 (by decide +kernel)

theorem step554 : No 2 6 26517093496 :=
  branch 3 5 5517840 5517840 step552 step553 (by decide +kernel)

theorem step555 : No 2 6 26378681464 :=
  branch 4 5 2102595 75075 case15 case45 (by decide +kernel)

theorem step556 : No 2 6 17797135480 :=
  branch 4 5 1066290 83250 case13 case5 (by decide +kernel)

theorem step557 : No 2 6 26387070072 :=
  branch 3 5 5517840 5517840 step555 step556 (by decide +kernel)

theorem step558 : No 2 6 26521287800 :=
  branch 3 4 5517840 5517840 step554 step557 (by decide +kernel)

theorem step559 : No 2 6 30816255096 :=
  branch 2 5 5517840 5517840 step551 step558 (by decide +kernel)

theorem step560 : No 2 6 26441661560 :=
  branch 4 5 2164035 1180995 case19 case19 (by decide +kernel)

theorem step561 : No 2 6 17860115576 :=
  branch 4 5 1058115 136515 case43 case6 (by decide +kernel)

theorem step562 : No 2 6 26450050168 :=
  branch 3 5 5517840 5517840 step560 step561 (by decide +kernel)

theorem step563 : No 2 6 17730092152 :=
  branch 4 5 1066290 83250 case3 case3 (by decide +kernel)

theorem step564 : No 2 6 26320026744 :=
  branch 3 5 4534800 5517840 step561 step563 (by decide +kernel)

theorem step565 : No 2 6 26454244472 :=
  branch 3 4 5517840 5517840 step562 step564 (by decide +kernel)

theorem step566 : No 2 6 30749211768 :=
  branch 2 5 4534800 5517840 step558 step565 (by decide +kernel)

theorem step567 : No 2 6 30816320632 :=
  branch 2 4 5517840 5517840 step559 step566 (by decide +kernel)

theorem step568 : No 2 6 30817369208 :=
  branch 2 3 5517840 5517840 step545 step567 (by decide +kernel)

theorem step569 : No 2 6 32964852856 :=
  branch 1 5 4534800 5517840 step522 step568 (by decide +kernel)

theorem step570 : No 2 6 32998407288 :=
  branch 1 4 5517840 5517840 step523 step569 (by decide +kernel)

theorem step571 : No 2 6 30804033144 :=
  branch 4 5 3211860 1245780 case50 case50 (by decide +kernel)

theorem step572 : No 2 6 22222487160 :=
  branch 4 5 3280980 201300 case28 case50 (by decide +kernel)

theorem step573 : No 2 6 30812421752 :=
  branch 3 5 5517840 5517840 step571 step572 (by decide +kernel)

theorem step574 : No 2 6 30816616056 :=
  branch 3 4 5517840 5456400 step573 step573 (by decide +kernel)

theorem step575 : No 2 6 26509196920 :=
  branch 4 5 2163795 1180755 case23 case21 (by decide +kernel)

theorem step576 : No 2 6 17927650936 :=
  branch 4 5 1253460 136275 case47 case8 (by decide +kernel)

theorem step577 : No 2 6 26517585528 :=
  branch 3 5 5517840 5517840 step575 step576 (by decide +kernel)

theorem step578 : No 2 6 26521779832 :=
  branch 3 4 5517840 5456400 step577 step577 (by decide +kernel)

theorem step579 : No 2 6 30816747128 :=
  branch 2 5 5517840 5517840 step574 step578 (by decide +kernel)

theorem step580 : No 2 6 26442153592 :=
  branch 4 5 2164035 1180995 case12 case12 (by decide +kernel)

theorem step581 : No 2 6 17860607608 :=
  branch 4 5 2164035 136515 case42 case4 (by decide +kernel)

theorem step582 : No 2 6 26450542200 :=
  branch 3 5 5517840 5517840 step580 step581 (by decide +kernel)

theorem step583 : No 2 6 26320518776 :=
  branch 3 5 4534800 5505825 step581 step541 (by decide +kernel)

theorem step584 : No 2 6 26454736504 :=
  branch 3 4 5517840 5517840 step582 step583 (by decide +kernel)

theorem step585 : No 2 6 30749703800 :=
  branch 2 5 4534800 5517840 step578 step584 (by decide +kernel)

theorem step586 : No 2 6 30816812664 :=
  branch 2 4 5517840 5517840 step579 step585 (by decide +kernel)

theorem step587 : No 2 6 26449526392 :=
  branch 3 5 5505825 5505825 step62 step207 (by decide +kernel)

theorem step588 : No 2 6 26453720696 :=
  branch 3 4 5517840 5456400 step587 step587 (by decide +kernel)

theorem step589 : No 2 6 30748687992 :=
  branch 2 5 3490320 5517840 step584 step588 (by decide +kernel)

theorem step590 : No 2 6 30815796856 :=
  branch 2 4 5456400 5517840 step585 step589 (by decide +kernel)

theorem step591 : No 2 6 30816845432 :=
  branch 2 3 5517840 5517840 step586 step590 (by decide +kernel)

theorem step592 : No 2 6 32964329080 :=
  branch 1 5 3490320 5517840 step568 step591 (by decide +kernel)

theorem step593 : No 2 6 32997883512 :=
  branch 1 4 5456400 5517840 step569 step592 (by decide +kernel)

theorem step594 : No 2 6 32998407800 :=
  branch 1 3 5517840 5517840 step570 step593 (by decide +kernel)

theorem step595 : No 2 6 32998408056 :=
  branch 1 2 5517840 5517600 step594 step594 (by decide +kernel)

theorem step596 : No 2 6 34072149880 :=
  branch 0 5 3490320 5517840 step460 step595 (by decide +kernel)

theorem step597 : No 2 6 34088927096 :=
  branch 0 4 5456400 5517840 step461 step596 (by decide +kernel)

theorem step598 : No 2 6 34089189240 :=
  branch 0 3 5517840 5517840 step462 step597 (by decide +kernel)

theorem step599 : No 2 6 32985587836 :=
  branch 4 5 4399365 3416325 case12 case12 (by decide +kernel)

theorem step600 : No 2 6 24404041852 :=
  branch 4 5 4399365 2371845 case13 case12 (by decide +kernel)

theorem step601 : No 2 6 32993976444 :=
  branch 3 5 5517840 5517840 step599 step600 (by decide +kernel)

theorem step602 : No 2 6 32998170748 :=
  branch 3 4 5517840 5456400 step601 step601 (by decide +kernel)

theorem step603 : No 2 6 28690751612 :=
  branch 4 5 4399365 3416325 case15 case18 (by decide +kernel)

theorem step604 : No 2 6 20109205628 :=
  branch 4 5 1323525 1323525 case15 case12 (by decide +kernel)

theorem step605 : No 2 6 28699140220 :=
  branch 3 5 5517840 5517840 step603 step604 (by decide +kernel)

theorem step606 : No 2 6 28703334524 :=
  branch 3 4 5517840 5456400 step605 step605 (by decide +kernel)

theorem step607 : No 2 6 32998301820 :=
  branch 2 5 5517840 5517840 step602 step606 (by decide +kernel)

theorem step608 : No 2 6 28623708284 :=
  branch 4 5 3281925 2298885 case15 case15 (by decide +kernel)

theorem step609 : No 2 6 20042162300 :=
  branch 4 5 2179845 1323525 case15 case13 (by decide +kernel)

theorem step610 : No 2 6 28632096892 :=
  branch 3 5 5517840 5517840 step608 step609 (by decide +kernel)

theorem step611 : No 2 6 28502073468 :=
  branch 3 5 4534800 5509170 step609 step580 (by decide +kernel)

theorem step612 : No 2 6 28636291196 :=
  branch 3 4 5517840 5517840 step610 step611 (by decide +kernel)

theorem step613 : No 2 6 32931258492 :=
  branch 2 5 4534800 5517840 step606 step612 (by decide +kernel)

theorem step614 : No 2 6 32998367356 :=
  branch 2 4 5517840 5517840 step607 step613 (by decide +kernel)

theorem step615 : No 2 6 32998400124 :=
  branch 2 3 5517840 5514000 step614 step614 (by decide +kernel)

theorem step616 : No 2 6 30838106236 :=
  branch 4 5 4395045 2363445 case50 case34 (by decide +kernel)

theorem step617 : No 2 6 22256560252 :=
  branch 4 5 1323045 2371845 case46 case42 (by decide +kernel)

theorem step618 : No 2 6 30846494844 :=
  branch 3 5 5517840 5517840 step616 step617 (by decide +kernel)

theorem step619 : No 2 6 30850689148 :=
  branch 3 4 5517840 5456400 step618 step618 (by decide +kernel)

theorem step620 : No 2 6 26543270012 :=
  branch 4 5 3416325 274965 case37 case32 (by decide +kernel)

theorem step621 : No 2 6 17961724028 :=
  branch 4 5 274965 274965 case22 case4 (by decide +kernel)

theorem step622 : No 2 6 26551658620 :=
  branch 3 5 5517840 5517840 step620 step621 (by decide +kernel)

theorem step623 : No 2 6 26555852924 :=
  branch 3 4 5517840 5456400 step622 step622 (by decide +kernel)

theorem step624 : No 2 6 30850820220 :=
  branch 2 5 5517840 5517840 step619 step623 (by decide +kernel)

theorem step625 : No 2 6 30771062908 :=
  branch 4 5 4399365 3416325 case28 case36 (by decide +kernel)

theorem step626 : No 2 6 22189516924 :=
  branch 4 5 3228165 274965 case36 case45 (by decide +kernel)

theorem step627 : No 2 6 30779451516 :=
  branch 3 5 5517840 5517840 step625 step626 (by decide +kernel)

theorem step628 : No 2 6 30641039484 :=
  branch 4 5 4206885 3228165 case50 case37 (by decide +kernel)

theorem step629 : No 2 6 22059493500 :=
  branch 4 5 2113845 148245 case34 case32 (by decide +kernel)

theorem step630 : No 2 6 30649428092 :=
  branch 3 5 5517840 5517840 step628 step629 (by decide +kernel)

theorem step631 : No 2 6 30783645820 :=
  branch 3 4 5517840 5517840 step627 step630 (by decide +kernel)

theorem step632 : No 2 6 26476226684 :=
  branch 4 5 3281925 205845 case36 case45 (by decide +kernel)

theorem step633 : No 2 6 17894680700 :=
  branch 4 5 148245 274965 case45 case5 (by decide +kernel)

theorem step634 : No 2 6 26484615292 :=
  branch 3 5 5517840 5517840 step632 step633 (by decide +kernel)

theorem step635 : No 2 6 26346203260 :=
  branch 4 5 1065765 148245 case46 case22 (by decide +kernel)

theorem step636 : No 2 6 26354591868 :=
  branch 3 5 5517840 5509170 step635 step581 (by decide +kernel)

theorem step637 : No 2 6 26488809596 :=
  branch 3 4 5517840 5517840 step634 step636 (by decide +kernel)

theorem step638 : No 2 6 30783776892 :=
  branch 2 5 5517840 5517840 step631 step637 (by decide +kernel)

theorem step639 : No 2 6 30850885756 :=
  branch 2 4 5517840 5517840 step624 step638 (by decide +kernel)

theorem step640 : No 2 6 30850918524 :=
  branch 2 3 5517840 5514000 step639 step639 (by decide +kernel)

theorem step641 : No 2 6 32998402172 :=
  branch 1 5 5517840 5517840 step615 step640 (by decide +kernel)

theorem step642 : No 2 6 30804552828 :=
  branch 4 5 3280965 2297925 case23 case23 (by decide +kernel)

theorem step643 : No 2 6 22223006844 :=
  branch 4 5 2175045 1253445 case26 case21 (by decide +kernel)

theorem step644 : No 2 6 30812941436 :=
  branch 3 5 5517840 5517840 step642 step643 (by decide +kernel)

theorem step645 : No 2 6 30682918012 :=
  branch 3 5 4534800 5513475 step643 step475 (by decide +kernel)

theorem step646 : No 2 6 30817135740 :=
  branch 3 4 5517840 5517840 step644 step645 (by decide +kernel)

theorem step647 : No 2 6 26509716604 :=
  branch 4 5 3280965 1323525 case39 case47 (by decide +kernel)

theorem step648 : No 2 6 17928170620 :=
  branch 4 5 143685 205125 case49 case8 (by decide +kernel)

theorem step649 : No 2 6 26518105212 :=
  branch 3 5 5517840 5517840 step647 step648 (by decide +kernel)

theorem step650 : No 2 6 26388081788 :=
  branch 3 5 5513475 5513475 step500 step507 (by decide +kernel)

theorem step651 : No 2 6 26522299516 :=
  branch 3 4 5517840 5517840 step649 step650 (by decide +kernel)

theorem step652 : No 2 6 30817266812 :=
  branch 2 5 5517840 5517840 step646 step651 (by decide +kernel)

theorem step653 : No 2 6 26451061884 :=
  branch 3 5 5513475 5513475 step527 step534 (by decide +kernel)

theorem step654 : No 2 6 26321038460 :=
  branch 3 5 4530435 5513475 step534 step541 (by decide +kernel)

theorem step655 : No 2 6 26455256188 :=
  branch 3 4 5517840 5517840 step653 step654 (by decide +kernel)

theorem step656 : No 2 6 30750223484 :=
  branch 2 5 4534800 5517840 step651 step655 (by decide +kernel)

theorem step657 : No 2 6 30817332348 :=
  branch 2 4 5517840 5517840 step652 step656 (by decide +kernel)

theorem step658 : No 2 6 30817365116 :=
  branch 2 3 5517840 5514000 step657 step657 (by decide +kernel)

theorem step659 : No 2 6 32964848764 :=
  branch 1 5 4534800 5517840 step640 step658 (by decide +kernel)

theorem step660 : No 2 6 32998403196 :=
  branch 1 4 5517840 5517840 step641 step659 (by decide +kernel)

theorem step661 : No 2 6 30804029052 :=
  branch 4 5 3280980 2297940 case12 case12 (by decide +kernel)

theorem step662 : No 2 6 22222483068 :=
  branch 4 5 3280980 1253460 case18 case12 (by decide +kernel)

theorem step663 : No 2 6 30812417660 :=
  branch 3 5 5517840 5517840 step661 step662 (by decide +kernel)

theorem step664 : No 2 6 30816611964 :=
  branch 3 4 5517840 5456400 step663 step663 (by decide +kernel)

theorem step665 : No 2 6 26509192828 :=
  branch 4 5 2163540 2297940 case34 case42 (by decide +kernel)

theorem step666 : No 2 6 17927646844 :=
  branch 4 5 205140 205140 case32 case4 (by decide +kernel)

theorem step667 : No 2 6 26517581436 :=
  branch 3 5 5517840 5517840 step665 step666 (by decide +kernel)

theorem step668 : No 2 6 26521775740 :=
  branch 3 4 5517840 5456400 step667 step667 (by decide +kernel)

theorem step669 : No 2 6 30816743036 :=
  branch 2 5 5517840 5517840 step664 step668 (by decide +kernel)

theorem step670 : No 2 6 26450538108 :=
  branch 3 5 5509170 5509170 step475 step507 (by decide +kernel)

theorem step671 : No 2 6 26320514684 :=
  branch 3 5 4526130 5509170 step507 step541 (by decide +kernel)

theorem step672 : No 2 6 26454732412 :=
  branch 3 4 5517840 5517840 step670 step671 (by decide +kernel)

theorem step673 : No 2 6 30749699708 :=
  branch 2 5 4534800 5517840 step668 step672 (by decide +kernel)

theorem step674 : No 2 6 30816808572 :=
  branch 2 4 5517840 5517840 step669 step673 (by decide +kernel)

theorem step675 : No 2 6 26449522300 :=
  branch 3 5 5505825 5505825 step82 step263 (by decide +kernel)

theorem step676 : No 2 6 26453716604 :=
  branch 3 4 5517840 5456400 step675 step675 (by decide +kernel)

theorem step677 : No 2 6 30748683900 :=
  branch 2 5 3490320 5517840 step672 step676 (by decide +kernel)

theorem step678 : No 2 6 30815792764 :=
  branch 2 4 5456400 5517840 step673 step677 (by decide +kernel)

theorem step679 : No 2 6 30816841340 :=
  branch 2 3 5517840 5517840 step674 step678 (by decide +kernel)

theorem step680 : No 2 6 32964324988 :=
  branch 1 5 3490320 5517840 step658 step679 (by decide +kernel)

theorem step681 : No 2 6 32997879420 :=
  branch 1 4 5456400 5517840 step659 step680 (by decide +kernel)

theorem step682 : No 2 6 32998403708 :=
  branch 1 3 5517840 5517840 step660 step681 (by decide +kernel)

theorem step683 : No 2 6 30816735100 :=
  branch 2 5 5517345 5517345 step88 step271 (by decide +kernel)

theorem step684 : No 2 6 30749691772 :=
  branch 2 5 4534305 5517345 step271 step453 (by decide +kernel)

theorem step685 : No 2 6 30816800636 :=
  branch 2 4 5517840 5517840 step683 step684 (by decide +kernel)

theorem step686 : No 2 6 30816833404 :=
  branch 2 3 5517840 5514000 step685 step685 (by decide +kernel)

theorem step687 : No 2 6 32964317052 :=
  branch 1 5 2442000 5517840 step679 step686 (by decide +kernel)

theorem step688 : No 2 6 32997871484 :=
  branch 1 4 5391120 5517840 step680 step687 (by decide +kernel)

theorem step689 : No 2 6 32998395772 :=
  branch 1 3 5514000 5517840 step681 step688 (by decide +kernel)

theorem step690 : No 2 6 32998403964 :=
  branch 1 2 5517840 5517840 step682 step689 (by decide +kernel)

theorem step691 : No 2 6 34072145788 :=
  branch 0 5 2442000 5517840 step595 step690 (by decide +kernel)

theorem step692 : No 2 6 34088923004 :=
  branch 0 4 5391120 5517840 step596 step691 (by decide +kernel)

theorem step693 : No 2 6 34089185148 :=
  branch 0 3 5514000 5517840 step597 step692 (by decide +kernel)

theorem step694 : No 2 6 34089189244 :=
  branch 0 2 5517840 5517840 step598 step693 (by decide +kernel)

theorem step695 : No 2 6 34089189246 :=
  branch 0 1 5517840 5517825 step694 step694 (by decide +kernel)

end OrientedLatticeShift.Six

namespace OrientedLatticeShift

end OrientedLatticeShift

open OrientedLatticeShift

theorem solution (k : ℕ) (hc : HasContinuous 2 k) : 7 ≤ k :=
  Check.exclude Six.step695 (by decide +kernel) hc
