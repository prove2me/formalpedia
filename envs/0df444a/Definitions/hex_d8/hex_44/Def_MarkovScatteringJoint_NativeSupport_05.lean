-- Prove2me | Definitions.hex_d8.hex_44.Def_MarkovScatteringJoint_NativeSupport_05
-- name    : MarkovScatteringJoint_NativeSupport_05
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:58:54.376264+00:00
-- url     : https://prove2.me/theorems/d844e482-e9c5-57ba-834a-bb88dfad6583
-- title:
--   Native electron–photon support from ParticleFamilyProductWalk
-- statement:
--   Source context for the measured electron–photon line, carrying these native mathematical modules and their certified helper results: ParticleFamilyProductWalk, ParticleFamilyE8Branching, ParticleFamilySupport.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/ParticleFamilyProductWalk.lean

import Definitions.hex_c7.hex_1c.Def_MarkovScatteringJoint_NativeSupport_01
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Definitions.hex_f0.hex_34.Def_MarkovScatteringJoint_NativeSupport_04

section

/-! Disjoint sets of reflection generators acting independently on matter and
family. The joint walk mixes the two single-coordinate kernels. -/

namespace MarkovScattering.ParticleFamily

open ParticleWalk
open scoped BigOperators

variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

/-- Each step chooses a generator of one of the two factors. -/
def productWalk (U : Walk X I) (V : Walk Y J) : Walk (X × Y) (I ⊕ J) where
  reflection
    | .inl i => (U.reflection i).prodCongr (Equiv.refl Y)
    | .inr j => (Equiv.refl X).prodCongr (V.reflection j)
  involutive := by
    intro ij x
    cases ij with
    | inl i => exact Prod.ext (U.involutive i x.1) rfl
    | inr j => exact Prod.ext rfl (V.involutive j x.2)
  rate := Sum.elim U.rate V.rate
  nonneg := by intro ij; cases ij; exact U.nonneg _; exact V.nonneg _
  total_pos := by
    rw [Fintype.sum_sum_type]
    exact add_pos U.total_pos V.total_pos

private theorem reaches_append_generator (W : Walk X I) (x : X) (i : I) (hi : 0 < W.rate i) :
    W.Reaches x (W.reflection i x) :=
  W.reaches_append (W.reaches_self x) ((W.kernel_pos_iff _ _).2 ⟨i, hi, rfl⟩)

private theorem word_left_lifts (U : Walk X I) (V : Walk Y J) (x x' : X) (y : Y)
    (h : U.Reaches x x') : (productWalk U V).Reaches (x,y) (x',y) := by
  obtain ⟨word, hw, rfl⟩ := (reaches_iff_word U x x').1 h
  clear h
  induction word generalizing x with
  | nil => exact (productWalk U V).reaches_self _
  | cons i word ih =>
    apply (productWalk U V).reaches_trans
      (y := (U.reflection i x,y))
    · exact reaches_append_generator (productWalk U V) (x,y) (.inl i) (hw i (List.mem_cons_self ..))
    · exact ih _ (fun j hj => hw j (List.mem_cons_of_mem i hj))

private theorem word_right_lifts (U : Walk X I) (V : Walk Y J) (x : X) (y y' : Y)
    (h : V.Reaches y y') : (productWalk U V).Reaches (x,y) (x,y') := by
  obtain ⟨word, hw, rfl⟩ := (reaches_iff_word V y y').1 h
  clear h
  induction word generalizing y with
  | nil => exact (productWalk U V).reaches_self _
  | cons j word ih =>
    apply (productWalk U V).reaches_trans
      (y := (x,V.reflection j y))
    · exact reaches_append_generator (productWalk U V) (x,y) (.inr j) (hw j (List.mem_cons_self ..))
    · exact ih _ (fun i hi => hw i (List.mem_cons_of_mem j hi))

theorem product_reaches_iff (U : Walk X I) (V : Walk Y J) (x x' : X × Y) :
    (productWalk U V).Reaches x x' ↔ U.Reaches x.1 x'.1 ∧ V.Reaches x.2 x'.2 := by
  constructor
  · intro h
    obtain ⟨word, hw, rfl⟩ := (reaches_iff_word (productWalk U V) x x').1 h
    clear h
    induction word generalizing x with
    | nil => exact ⟨U.reaches_self _, V.reaches_self _⟩
    | cons ij word ih =>
      have H := ih ((productWalk U V).reflection ij x)
        (fun i hi => hw i (List.mem_cons_of_mem ij hi))
      have hpos := hw ij (List.mem_cons_self ..)
      cases ij with
      | inl i => exact ⟨U.reaches_trans (reaches_append_generator U x.1 i hpos) H.1, H.2⟩
      | inr j => exact ⟨H.1, V.reaches_trans (reaches_append_generator V x.2 j hpos) H.2⟩
  · rintro ⟨hx,hy⟩
    exact (productWalk U V).reaches_trans (word_left_lifts U V _ _ _ hx)
      (word_right_lifts U V _ _ _ hy)

theorem product_communicates_iff (U : Walk X I) (V : Walk Y J) (x x' : X × Y) :
    (productWalk U V).Communicates x x' ↔
      U.Communicates x.1 x'.1 ∧ V.Communicates x.2 x'.2 := by
  rw [(productWalk U V).communicates_iff_reaches, U.communicates_iff_reaches,
    V.communicates_iff_reaches]
  exact product_reaches_iff U V x x'

omit [Fintype X] [Fintype Y] in
/-- The transition probabilities are the convex combination of the
two kernels acting on separate coordinates. -/
theorem product_kernel [DecidableEq X] [DecidableEq Y] (U : Walk X I) (V : Walk Y J) (x y : X × Y) :
    (productWalk U V).kernel x y =
      ((∑ i, U.rate i) * (if x.2 = y.2 then U.kernel x.1 y.1 else 0) +
        (∑ j, V.rate j) * (if x.1 = y.1 then V.kernel x.2 y.2 else 0)) /
        ((∑ i, U.rate i) + ∑ j, V.rate j) := by
  classical
  rcases x with ⟨x₁,x₂⟩
  rcases y with ⟨y₁,y₂⟩
  simp only [Walk.kernel, Fintype.sum_sum_type, productWalk, Sum.elim_inl, Sum.elim_inr,
    Equiv.prodCongr_apply]
  have hc (a b : ℝ) (hb : b ≠ 0) : b * (a/b) = a := by
    rw [mul_comm, div_mul_cancel₀ _ hb]
  by_cases hx : x₁ = y₁ <;> by_cases hy : x₂ = y₂ <;>
    simp [hx, hy, hc _ _ U.total_pos.ne', hc _ _ V.total_pos.ne']
  all_goals
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> rfl

end MarkovScattering.ParticleFamily

end

section

/-! Switching on A2 joins each of the three fixed-family D5 branches across
the three family coordinates. The factorization is at the kernel level. -/

namespace MarkovScattering.ParticleFamily.E8

open scoped BigOperators

/-- The three A2 root reflections are two simple reflections and their
conjugate, acting as all three transpositions of the family labels. -/
def a2Action (hand : Bool) (i : Fin 3) (x : Fin 3) : Fin 3 :=
  let a := familyAction hand 6
  let b := familyAction hand 7
  if i = 0 then a x
  else if i = 1 then b x
  else a (b (a x))

private theorem a2_involutive (hand : Bool) (i : Fin 3) :
    Function.Involutive (a2Action hand i) := by
  have h (b : Bool) : ∀ (j : Fin 3) (v : Fin 3),
      a2Action b j (a2Action b j v) = v := by cases b <;> decide
  exact h hand i

theorem a2_unique_move (hand : Bool) (x y : Fin 3) (h : x ≠ y) :
    ∃! i : Fin 3, a2Action hand i x = y := by
  have hc : ∀ (b : Bool) (u v : Fin 3), u ≠ v →
      ∃ i : Fin 3, a2Action b i u = v ∧
        ∀ j : Fin 3, a2Action b j u = v → j = i := by decide
  exact hc hand x y h

def a2Walk (hand : Bool) (rate : Fin 3 → ℝ) (pos : ∀ i, 0 < rate i) :
    ParticleWalk.Walk (Fin 3) (Fin 3) where
  reflection i := ⟨a2Action hand i, a2Action hand i, a2_involutive hand i, a2_involutive hand i⟩
  involutive := a2_involutive hand
  rate := rate
  nonneg i := (pos i).le
  total_pos := Finset.sum_pos (fun i _ => pos i) Finset.univ_nonempty

theorem family_communicates (hand : Bool) (rate : Fin 3 → ℝ) (pos : ∀ i, 0 < rate i)
    (x y : Fin 3) : (a2Walk hand rate pos).Communicates x y := by
  let W := a2Walk hand rate pos
  apply (W.communicates_iff_reaches _ _).2
  by_cases h : x = y
  · rw [h]
    exact W.reaches_self y
  · obtain ⟨i, hi, _⟩ := a2_unique_move hand x y h
    exact W.reaches_append (W.reaches_self x) ((W.kernel_pos_iff _ _).2 ⟨i, pos i, hi⟩)

def d5A2Walk (hand : Bool) (rateD : Fin 5 → ℝ) (posD : ∀ i, 0 < rateD i)
    (rateA : Fin 3 → ℝ) (posA : ∀ i, 0 < rateA i) :=
  productWalk (d5Walk hand rateD posD) (a2Walk hand rateA posA)

/-- The A2 moves act only on the family label even before passing to
communication classes. This definition applies the actual E8 reflections. -/
def a2SectorAction (hand : Bool) (i : Fin 3) (x : MatterSector hand) : MatterSector hand :=
  let a := sectorAction hand 6
  let b := sectorAction hand 7
  if i = 0 then a x else if i = 1 then b x else a (b (a x))

private theorem e6_projection (hand : Bool) (x : MatterSector hand) (i : Fin 5) :
    matterProduct hand (sectorAction hand (d5Generator i) x) =
      (d5Action hand i (matterProduct hand x).1, (matterProduct hand x).2) := by
  have h : (d5Generator i).val < 6 := by
    change i.val + 1 < 6
    omega
  rw [product_action, if_pos h]
  rfl

private theorem a2_projection (hand : Bool) (x : MatterSector hand) (i : Fin 3) :
    matterProduct hand (a2SectorAction hand i x) =
      ((matterProduct hand x).1, a2Action hand i (matterProduct hand x).2) := by
  have ha (y : MatterSector hand) :
      matterProduct hand (sectorAction hand 6 y) =
        ((matterProduct hand y).1, familyAction hand 6 (matterProduct hand y).2) := by
    rw [product_action, if_neg (by decide)]
  have hb (y : MatterSector hand) :
      matterProduct hand (sectorAction hand 7 y) =
        ((matterProduct hand y).1, familyAction hand 7 (matterProduct hand y).2) := by
    rw [product_action, if_neg (by decide)]
  unfold a2SectorAction a2Action
  split
  · exact ha x
  · split
    · exact hb x
    · rw [ha, hb, ha]

/-- The product kernel uses genuine D5 × A2 reflections of the E8 roots. -/
theorem d5A2_intertwines (hand : Bool) (rateD : Fin 5 → ℝ) (posD : ∀ i, 0 < rateD i)
    (rateA : Fin 3 → ℝ) (posA : ∀ i, 0 < rateA i) (i : Fin 5 ⊕ Fin 3) (x : MatterSector hand) :
    (d5A2Walk hand rateD posD rateA posA).reflection i (matterProduct hand x) =
      matterProduct hand (match i with
        | .inl j => sectorAction hand (d5Generator j) x
        | .inr j => a2SectorAction hand j x) := by
  cases i with
  | inl i => exact (e6_projection hand x i).symm
  | inr i => exact (a2_projection hand x i).symm

/-- Within one 81, positive D5 and A2 rates leave exactly the three D5
branch labels as communication invariants. -/
theorem d5A2_communicates_iff (hand : Bool) (rateD : Fin 5 → ℝ) (posD : ∀ i, 0 < rateD i)
    (rateA : Fin 3 → ℝ) (posA : ∀ i, 0 < rateA i) (x y : Fin 27 × Fin 3) :
    (d5A2Walk hand rateD posD rateA posA).Communicates x y ↔
      branch hand x.1 = branch hand y.1 := by
  rw [d5A2Walk, product_communicates_iff, d5_communicates_iff]
  exact ⟨And.left, fun h => ⟨h, family_communicates hand rateA posA _ _⟩⟩

abbrev PhysicalBranch (hand : Bool) (c : Fin 3) :=
  {x : MatterSector hand // branch hand (matterProduct hand x).1 = c}

def physicalBranchProduct (hand : Bool) (c : Fin 3) :
    PhysicalBranch hand c ≃ {u : Fin 27 // branch hand u = c} × Fin 3 where
  toFun x := (⟨(matterProduct hand x.1).1, x.2⟩, (matterProduct hand x.1).2)
  invFun p := ⟨(matterProduct hand).symm (p.1.1,p.2), by simp [p.1.2]⟩
  left_inv x := by
    apply Subtype.ext
    simp
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      simp
    · simp

/-- The 48-state physical spin branch is one old spinor for each family. -/
def physicalSpinEquiv (hand : Bool) : PhysicalBranch hand 2 ≃ ParticleD5.Spinor × Fin 3 :=
  (physicalBranchProduct hand 2).trans ((spinEquiv hand).prodCongr (Equiv.refl _))

theorem d5A2_branch_sizes : ∀ (hand : Bool) (c : Fin 3),
    Fintype.card ({u : Fin 27 // branch hand u = c} × Fin 3) =
      (![3,30,48] : Fin 3 → ℕ) c := by decide

end MarkovScattering.ParticleFamily.E8

end

section

/-! The communicating classes depend on the active generated reflection
action. Adding moves which are already reachable cannot join classes. -/

namespace MarkovScattering.ParticleFamily

open ParticleWalk

variable {X I J : Type*} [Fintype X] [Fintype I] [Fintype J]

/-- A walk is simulated for purposes of reachability whenever each of its
active moves can be made by a path in the second walk. -/
theorem reaches_mono_of_updates (W : Walk X I) (V : Walk X J)
    (h : ∀ i, 0 < W.rate i → ∀ x, V.Reaches x (W.reflection i x)) {x y : X}
    (hxy : W.Reaches x y) : V.Reaches x y := by
  obtain ⟨word, hw, rfl⟩ := (reaches_iff_word W x y).1 hxy
  clear hxy
  induction word generalizing x with
  | nil => exact V.reaches_self x
  | cons i word ih =>
    have hi := h i (hw i (List.mem_cons_self ..)) x
    exact V.reaches_trans hi (ih (x := W.reflection i x) (fun j hj => hw j (List.mem_cons_of_mem i hj)))

/-- Active generators may be replaced or expanded by words in one another
with exactly the same communication classes. -/
theorem communicates_iff_of_mutual_simulation (W : Walk X I) (V : Walk X J)
    (h : ∀ i, 0 < W.rate i → ∀ x, V.Reaches x (W.reflection i x))
    (g : ∀ j, 0 < V.rate j → ∀ x, W.Reaches x (V.reflection j x)) (x y : X) :
    W.Communicates x y ↔ V.Communicates x y := by
  rw [W.communicates_iff_reaches, V.communicates_iff_reaches]
  exact ⟨reaches_mono_of_updates W V h, reaches_mono_of_updates V W g⟩

end MarkovScattering.ParticleFamily

end


