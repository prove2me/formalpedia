-- Prove2me | Definitions.hex_ba.hex_cb.Def_MarkovScatteringJoint_NativeSupport_06
-- name    : MarkovScatteringJoint_NativeSupport_06
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T05:00:08.955915+00:00
-- url     : https://prove2.me/theorems/bacb5740-8b0d-5fd3-93b1-709974cca4a9
-- title:
--   Native electron–photon support from ParticleFamilyE8Matter
-- statement:
--   Source context for the measured electron–photon line, carrying these native mathematical modules and their certified helper results: ParticleFamilyE8Matter, ParticleFamilyE8Geometry, ParticleFamilyE8Readout, ParticlePhoton.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/ParticleFamilyE8Matter.lean

import Definitions.hex_f0.hex_34.Def_MarkovScatteringJoint_NativeSupport_04
import Definitions.hex_d8.hex_44.Def_MarkovScatteringJoint_NativeSupport_05
import Mathlib.Data.Nat.Choose.Basic

section

/-! The 16-sector of every E8 family carries the same colour/weak reflection
kernel as the established D5 table, with charge conjugation on the opposite sector. -/

namespace MarkovScattering.ParticleFamily.E8

open scoped BigOperators

/-- The Euclidean port swaps (0 1), (1 2), (0 2), (3 4), expressed as
words in the five Bourbaki D5 generators. -/
def leviAction (hand : Bool) (i : Fin 4) (x : Fin 27) : Fin 27 :=
  let r := d5Action hand
  if i = 0 then r 4 x
  else if i = 1 then r 3 x
  else if i = 2 then r 4 (r 3 (r 4 x))
  else r 1 x

private theorem levi_preserves (b : Bool) (i : Fin 4) (x : Fin 27) :
    branch b (leviAction b i x) = branch b x := by
  have h (hand : Bool) : ∀ (j : Fin 4) (u : Fin 27),
      branch hand (leviAction hand j u) = branch hand u := by
    cases hand <;> decide
  exact h b i x

def leviReflect (hand : Bool) (i : Fin 4) (x : SpinBranch hand) : SpinBranch hand :=
  ⟨leviAction hand i x, (levi_preserves hand i x).trans x.2⟩

/-- Actual restriction of the E8 reflections and the D5 even-spinor model
are intertwined by the Cartesian chart for each colour and weak reflection. -/
theorem levi_intertwines (hand : Bool) (i : Fin 4) (x : SpinBranch hand) :
    spinEquiv hand (leviReflect hand i x) = ParticleD5.reflect i (spinEquiv hand x) := by
  have h (b : Bool) : ∀ (j : Fin 4) (u : SpinBranch b),
      spinEquiv b (leviReflect b j u) = ParticleD5.reflect j (spinEquiv b u) := by
    cases b <;> decide
  exact h hand i x

private theorem levi_involutive (hand : Bool) (i : Fin 4) :
    Function.Involutive (leviReflect hand i) := by
  intro x
  apply (spinEquiv hand).injective
  rw [levi_intertwines, levi_intertwines]
  exact (ParticleD5.walk (fun _ => 1) (fun _ => zero_lt_one)).involutive i _

def leviWalk (hand : Bool) (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i) :
    ParticleWalk.Walk (SpinBranch hand) (Fin 4) where
  reflection i := ⟨leviReflect hand i, leviReflect hand i,
    levi_involutive hand i, levi_involutive hand i⟩
  involutive := levi_involutive hand
  rate := rate
  nonneg i := (pos i).le
  total_pos := Finset.sum_pos (fun i _ => pos i) Finset.univ_nonempty

/-- The conjugacy preserves actual probabilities, including holding rates,
for any assignment of positive colour and weak rates. -/
theorem levi_kernel (hand : Bool) (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i)
    (x y : SpinBranch hand) :
    (leviWalk hand rate pos).kernel x y =
      (ParticleD5.walk rate pos).kernel (spinEquiv hand x) (spinEquiv hand y) := by
  classical
  unfold ParticleWalk.Walk.kernel
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hi : leviReflect hand i x = y ↔
      ParticleD5.reflect i (spinEquiv hand x) = spinEquiv hand y := by
    rw [← levi_intertwines]
    exact ⟨congrArg (spinEquiv hand), fun h => (spinEquiv hand).injective h⟩
  have he : (leviWalk hand rate pos).reflection i x = y ↔
      (ParticleD5.walk rate pos).reflection i (spinEquiv hand x) = spinEquiv hand y := hi
  by_cases h : (leviWalk hand rate pos).reflection i x = y
  · rw [if_pos h, if_pos (he.mp h)]
    rfl
  · rw [if_neg h, if_neg (fun hh => h (he.mpr hh))]

def matterLabel (hand : Bool) (x : SpinBranch hand) : ParticleD5.Matter :=
  ParticleD5.label (spinEquiv hand x)

theorem levi_communicates_iff (hand : Bool) (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i)
    (x y : SpinBranch hand) :
    (leviWalk hand rate pos).Communicates x y ↔ matterLabel hand x = matterLabel hand y := by
  let W := leviWalk hand rate pos
  let V := ParticleD5.walk rate pos
  have hword (word : List (Fin 4)) (z : SpinBranch hand) :
      spinEquiv hand (word.foldl (fun u i => W.reflection i u) z) =
        word.foldl (fun u i => V.reflection i u) (spinEquiv hand z) := by
    induction word generalizing z with
    | nil => rfl
    | cons i word ih =>
      simp only [List.foldl_cons]
      rw [ih (W.reflection i z)]
      change _ = word.foldl _ (ParticleD5.reflect i (spinEquiv hand z))
      rw [show spinEquiv hand (W.reflection i z) = _ from levi_intertwines hand i z]
  have he : W.Reaches x y ↔ V.Reaches (spinEquiv hand x) (spinEquiv hand y) := by
    rw [reaches_iff_word, reaches_iff_word]
    constructor
    · rintro ⟨word, hw, h⟩
      exact ⟨word, hw, (hword word x).symm.trans (congrArg (spinEquiv hand) h)⟩
    · rintro ⟨word, hw, h⟩
      exact ⟨word, hw, (spinEquiv hand).injective ((hword word x).trans h)⟩
  rw [W.communicates_iff_reaches, he, ← V.communicates_iff_reaches]
  exact ParticleD5.communicates_iff_label rate pos _ _

set_option backward.isDefEq.respectTransparency false in
theorem levi_class_size (hand : Bool) (label : ParticleD5.Matter) :
    (Finset.univ.filter fun x : SpinBranch hand => matterLabel hand x = label).card =
      ParticleD5.classSize label := by
  classical
  rw [← ParticleD5.class_sizes]
  apply Finset.card_bij (fun x _ => spinEquiv hand x)
  · intro x hx
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, matterLabel] using hx
  · intro x _ y _
    exact fun h => (spinEquiv hand).injective h
  · intro y hy
    refine ⟨(spinEquiv hand).symm y, ?_, (spinEquiv hand).apply_symm_apply y⟩
    simpa [matterLabel] using hy

/-- Physical integral charge coordinates are the old table multiplied by
the conjugation sign. This statement uses the original E8 Cartesian signs. -/
theorem levi_charge_table (hand : Bool) (x : SpinBranch hand) :
    let w := d5Cartesian hand x
    let c := w 0 + w 1 + w 2
    let u := w 3 + w 4
    (2*c - 3*u, c) =
      (2*spinGrad hand*(ParticleD5.classCharges (matterLabel hand x)).1,
        spinGrad hand*(ParticleD5.classCharges (matterLabel hand x)).2) := by
  have h (b : Bool) : ∀ x : SpinBranch b,
    let w := d5Cartesian b x
    let c := w 0 + w 1 + w 2
    let u := w 3 + w 4
    (2*c - 3*u, c) =
      (2*spinGrad b*(ParticleD5.classCharges (matterLabel b x)).1,
        spinGrad b*(ParticleD5.classCharges (matterLabel b x)).2) := by
    cases b <;> decide
  exact h hand x

end MarkovScattering.ParticleFamily.E8

end

section

/-! Geometric recognition of the two gauge classes of the E8 restriction. -/

namespace MarkovScattering.ParticleFamily.E8

open E8Data

/-- The selected basis has Cartan type E6 × A2, with zero mixed pairings. -/
theorem subsystem_cartan : ∀ (i j : Generator),
    pairing (subsystemSimple i) (subsystemSimple j) =
      if i = j then 2 else if
        ((i.val < 6 ∧ j.val < 6) ∧ ((i,j) ∈ bonds ∨ (j,i) ∈ bonds)) ∨
        (6 ≤ i.val ∧ 6 ≤ j.val) then -1 else 0 := by
  decide

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
/-- The 72-state class consists exactly of the E8 roots in the span of the
six E6 simple roots. -/
theorem e6_gauge_component (x : Root) :
    component x = 1 ↔ root x 6 = 0 ∧ root x 7 = 0 := by
  have h : (List.finRange 240).all (fun x => decide
    (component x = 1 ↔ root x 6 = 0 ∧ root x 7 = 0)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp h) x (by simp))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
/-- The six-state class consists exactly of the E8 roots orthogonal to E6. -/
theorem a2_gauge_component (x : Root) :
    component x = 0 ↔ ∀ i : Fin 6, pairing (root x) (simple (Fin.castLE (by decide) i)) = 0 := by
  have h : (List.finRange 240).all (fun x => decide (component x = 0 ↔
    ∀ i : Fin 6, pairing (root x) (simple (Fin.castLE (by decide) i)) = 0)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp h) x (by simp))

end MarkovScattering.ParticleFamily.E8

end

section

/-! Read off the six established D5 multiplets in each of the three families
of one E8 spin branch. Family changes can be independently enabled. -/

namespace MarkovScattering.ParticleFamily.E8

open scoped BigOperators

abbrev SpinWithFamily (hand : Bool) := SpinBranch hand × Fin 3

/-- Each of the 48 actual E8 roots has a D5 branch coordinate and a family
coordinate. This is the chart before charge conjugation to the old table. -/
def spinWithFamilyEquiv (hand : Bool) : PhysicalBranch hand 2 ≃ SpinWithFamily hand :=
  physicalBranchProduct hand 2

def spinWithFamilyLabel (hand : Bool) (x : SpinWithFamily hand) : ParticleD5.Matter × Fin 3 :=
  (matterLabel hand x.1, x.2)

/-- Family coordinate frozen: only the four colour/weak moves are active. -/
def familyLocked (hand : Bool) (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i) :
    ParticleWalk.Walk (SpinWithFamily hand) (Fin 4) where
  reflection i := ((leviWalk hand rate pos).reflection i).prodCongr (Equiv.refl _)
  involutive i x := Prod.ext ((leviWalk hand rate pos).involutive i x.1) rfl
  rate := rate
  nonneg i := (pos i).le
  total_pos := (leviWalk hand rate pos).total_pos

theorem locked_communicates_iff (hand : Bool) (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i)
    (x y : SpinWithFamily hand) :
    (familyLocked hand rate pos).Communicates x y ↔
      spinWithFamilyLabel hand x = spinWithFamilyLabel hand y := by
  let W := familyLocked hand rate pos
  let V := leviWalk hand rate pos
  have hfold (word : List (Fin 4)) (z : SpinWithFamily hand) :
      word.foldl (fun u i => W.reflection i u) z =
        (word.foldl (fun u i => V.reflection i u) z.1, z.2) := by
    induction word generalizing z with
    | nil => rfl
    | cons i word ih => exact ih (W.reflection i z)
  rw [W.communicates_iff_reaches, reaches_iff_word]
  constructor
  · rintro ⟨word, hw, h⟩
    have h' := (hfold word x).symm.trans h
    have hx : V.Reaches x.1 y.1 := (reaches_iff_word V _ _).2
      ⟨word, hw, congrArg Prod.fst h'⟩
    have hs := congrArg (fun p : SpinWithFamily hand => p.2) h'
    change x.2 = y.2 at hs
    exact Prod.ext ((levi_communicates_iff hand rate pos _ _).1
      ((V.communicates_iff_reaches _ _).2 hx)) hs
  · intro h
    have hx : V.Communicates x.1 y.1 :=
      (levi_communicates_iff hand rate pos _ _).2 (congrArg Prod.fst h)
    obtain ⟨word, hw, he⟩ := (reaches_iff_word V _ _).1 hx.1
    exact ⟨word, hw, (hfold word x).trans (Prod.ext he (congrArg (fun p : ParticleD5.Matter × Fin 3 => p.2) h))⟩

/-- Family-active: the same matter label runs across one connected A2 orbit. -/
def leviFamily (hand : Bool) (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i)
    (ratesA : Fin 3 → ℝ) (posA : ∀ i, 0 < ratesA i) :=
  productWalk (leviWalk hand rate pos) (a2Walk hand ratesA posA)

theorem leviFamily_communicates_iff (hand : Bool) (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i)
    (ratesA : Fin 3 → ℝ) (posA : ∀ i, 0 < ratesA i) (x y : SpinWithFamily hand) :
    (leviFamily hand rate pos ratesA posA).Communicates x y ↔
      matterLabel hand x.1 = matterLabel hand y.1 := by
  rw [leviFamily, product_communicates_iff, levi_communicates_iff]
  exact ⟨And.left, fun h => ⟨h, family_communicates hand ratesA posA _ _⟩⟩

/-- The exact cell sizes of the family-locked model, six nonempty cells per
family. Each cell carries the single-family D5 charge pair. -/
theorem spinWithFamily_cell_sizes (hand : Bool) (m : ParticleD5.Matter) (f : Fin 3) :
    (Finset.univ.filter fun x : SpinWithFamily hand => spinWithFamilyLabel hand x = (m,f)).card =
      ParticleD5.classSize m := by
  classical
  rw [← levi_class_size hand m]
  apply Finset.card_bij (fun x _ => x.1)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact congrArg Prod.fst hx
  · intro x hx y hy h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact Prod.ext h ((congrArg Prod.snd hx).trans (congrArg Prod.snd hy).symm)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨(x,f), by simp [spinWithFamilyLabel, hx], rfl⟩

end MarkovScattering.ParticleFamily.E8

end

section

/-!
The real electric-charge observer on the (D_5) spinor keeps the three
colour transpositions. The fourth Levi reflection, the weak transposition,
is omitted. These are classes of the resulting restricted chain.
-/

open scoped BigOperators

namespace MarkovScattering.ParticleD5

/-- The electric charge in units of (1/6), obtained from
(Q=(x_0+x_1+x_2)/3-x_4) in the unscaled coordinates. -/
def sixElectricCharge (x : Spinor) : ℤ :=
  twiceWeight x.1 0 + twiceWeight x.1 1 + twiceWeight x.1 2 - 3 * twiceWeight x.1 4

def photonCounts (x : Spinor) : ℕ × Bool × Bool := (colour x.1, x.1 3, x.1 4)

private theorem photonCounts_reflect : ∀ (i : Fin 4) (x : Spinor), i ≠ 3 →
    photonCounts (reflect i x) = photonCounts x := by
  decide

theorem photonCounts_iff_matter_and_charge : ∀ x y : Spinor,
    photonCounts x = photonCounts y ↔ label x = label y ∧ sixElectricCharge x = sixElectricCharge y := by
  decide

theorem colour_reflections_preserve_electric_charge (i : Fin 4) (hi : i ≠ 3) (x : Spinor) :
    sixElectricCharge (reflect i x) = sixElectricCharge x :=
  ((photonCounts_iff_matter_and_charge _ _).1 (photonCounts_reflect i x hi)).2

def photonRate (rate : Fin 4 → ℝ) (i : Fin 4) : ℝ := if i = 3 then 0 else rate i

noncomputable def photonWalk (rate : Fin 4 → ℝ) (pos : ∀ i, i ≠ 3 → 0 < rate i) :
    ParticleWalk.Walk Spinor (Fin 4) := by
  have nonneg (i : Fin 4) : 0 ≤ photonRate rate i := by
    unfold photonRate
    split
    · exact le_refl 0
    · exact (pos _ (by assumption)).le
  have total_pos : 0 < ∑ i, photonRate rate i :=
    (Finset.sum_pos_iff_of_nonneg (fun i _ => nonneg i)).2
      ⟨0, Finset.mem_univ _, by simpa [photonRate] using pos 0 (by decide)⟩
  exact weightedWalk (photonRate rate) nonneg total_pos

private theorem photonCounts_complete : ∀ x y : Spinor, photonCounts x = photonCounts y →
    ∃ i : Fin 4, changeColour i x = y := by
  decide

theorem photon_communicates_iff_counts (rate : Fin 4 → ℝ) (pos : ∀ i, i ≠ 3 → 0 < rate i)
    (x y : Spinor) : (photonWalk rate pos).Communicates x y ↔ photonCounts x = photonCounts y := by
  let W := photonWalk rate pos
  rw [W.communicates_iff_reaches]
  constructor
  · apply W.reaches_preserves
    intro i hi z
    have h : i ≠ 3 := by
      intro he
      change 0 < photonRate rate i at hi
      simp [photonRate, he] at hi
    exact photonCounts_reflect i z h
  · intro h
    obtain ⟨i, rfl⟩ := photonCounts_complete x y h
    unfold changeColour
    split
    next => exact W.reaches_self x
    next hi =>
      exact W.reaches_append (W.reaches_self x) ((W.kernel_pos_iff _ _).2
        ⟨i, by change 0 < photonRate rate i; simpa [photonRate, hi] using pos i hi, rfl⟩)

theorem photon_communicates_iff_matter_and_charge
    (rate : Fin 4 → ℝ) (pos : ∀ i, i ≠ 3 → 0 < rate i) (x y : Spinor) :
    (photonWalk rate pos).Communicates x y ↔ label x = label y ∧ sixElectricCharge x = sixElectricCharge y :=
  (photon_communicates_iff_counts rate pos x y).trans (photonCounts_iff_matter_and_charge x y)

theorem photon_class_keys :
    (Finset.univ.image photonCounts : Finset (ℕ × Bool × Bool)) =
      {(0, false, false), (0, true, true), (1, false, true), (1, true, false),
        (2, false, false), (2, true, true), (3, false, true), (3, true, false)} := by
  decide

theorem photon_class_sizes : ∀ x : Spinor,
    (Finset.univ.filter fun y : Spinor => photonCounts y = photonCounts x).card =
      Nat.choose 3 (colour x.1) := by
  decide

def neutralLepton : Spinor := ⟨fun i => i ≠ 3, by decide⟩

def neutralPartner : Spinor := ⟨fun _ => false, by decide⟩

theorem electric_charge_levels :
    (Finset.univ.image sixElectricCharge : Finset ℤ) = {-6, -4, -2, 0, 2, 4, 6} := by
  decide

theorem electric_charge_level_sizes : ∀ q ∈ (Finset.univ.image sixElectricCharge : Finset ℤ),
    (Finset.univ.filter fun x : Spinor => sixElectricCharge x = q).card =
      if q = 0 then 2 else if q = -6 ∨ q = 6 then 1 else 3 := by
  intro q h
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
  exact (show ∀ x : Spinor,
    (Finset.univ.filter fun y : Spinor => sixElectricCharge y = sixElectricCharge x).card =
      if sixElectricCharge x = 0 then 2
      else if sixElectricCharge x = -6 ∨ sixElectricCharge x = 6 then 1 else 3 by decide) x

theorem neutral_level :
    (Finset.univ.filter fun x : Spinor => sixElectricCharge x = 0) =
      {neutralLepton, neutralPartner} := by
  decide

/-- The real photon observer identifies a shared neutral level, which
contains two distinct restricted communication classes. -/
theorem neutral_level_has_two_restricted_classes
    (rate : Fin 4 → ℝ) (pos : ∀ i, i ≠ 3 → 0 < rate i) :
    ∃ x y : Spinor, label x = .leptonDoublet ∧ label y = .neutrinoPartner ∧
      sixElectricCharge x = 0 ∧ sixElectricCharge y = 0 ∧
      ¬ (photonWalk rate pos).Communicates x y := by
  refine ⟨neutralLepton, neutralPartner, by decide, by decide, by decide, by decide, ?_⟩
  rw [photon_communicates_iff_counts]
  decide

end MarkovScattering.ParticleD5

end


