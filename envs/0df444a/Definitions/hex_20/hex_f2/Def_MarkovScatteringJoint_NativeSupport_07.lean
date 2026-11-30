-- Prove2me | Definitions.hex_20.hex_f2.Def_MarkovScatteringJoint_NativeSupport_07
-- name    : MarkovScatteringJoint_NativeSupport_07
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T05:05:34.208205+00:00
-- url     : https://prove2.me/theorems/20f2a28e-d6d9-5d2e-860b-5a80448ee14c
-- title:
--   Native electron–photon support from ParticleRootMassPorts
-- statement:
--   Source context for the measured electron–photon line, carrying these native mathematical modules and their certified helper results: ParticleRootMassPorts, ParticleFamilyObservation, ParticleFamilyE8Observer.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/ParticleRootMassPorts.lean

import Definitions.hex_ba.hex_cb.Def_MarkovScatteringJoint_NativeSupport_06
import Mathlib.Tactic.Ring
import Definitions.hex_d8.hex_44.Def_MarkovScatteringJoint_NativeSupport_05
import Mathlib.Tactic.Linarith

section

/-! A neutral weak-port mass insertion on the two actual E8 half-spin branches.
It exchanges a doublet component and the conjugate of its singlet partner.
Spatial chirality is assigned separately by the Dirac hopping rule. -/

set_option backward.isDefEq.respectTransparency false

namespace MarkovScattering.ParticleRootMass

open ParticleD5 ParticleFamily.E8

/-- Keep the edited weak port and complement its four spectators. Port 3 is
electrically neutral in the existing sixElectricCharge convention. -/
def partnerSigns (x : Signs) : Signs := fun i => if i = 3 then x i else !(x i)

private theorem partner_even : ∀ x : Spinor, EvenSigns (partnerSigns x.1) := by decide

def partner (x : Spinor) : Spinor := ⟨partnerSigns x.1, partner_even x⟩

theorem partner_involutive : Function.Involutive partner := by
  change ∀ x : Spinor, partner (partner x) = x
  decide

theorem partner_reverses_charge : ∀ x : Spinor,
    sixElectricCharge (partner x) = -sixElectricCharge x ∧
    threeBaryonMinusLepton (partner x) = -threeBaryonMinusLepton x := by decide

theorem partner_exchanges_weak_sectors : ∀ x : Spinor,
    (weak (partner x).1 = 1 ↔ weak x.1 ≠ 1) := by decide

def doubletEnd (x : Spinor) : Spinor := if weak x.1 = 1 then x else partner x

theorem doubletEnd_agrees : ∀ x : Spinor,
    doubletEnd (partner x) = doubletEnd x ∧ weak (doubletEnd x).1 = 1 := by decide

/-- Colour count and electric charge determine the four neutral-Higgs
pair supports without passing a species name to the gate. -/
inductive Channel where
  | up | down | chargedLepton | neutralLepton
  deriving DecidableEq, Repr

def channel (x : Spinor) : Channel :=
  let d := doubletEnd x
  if colour d.1 = 3 then
    if sixElectricCharge d = 0 then .neutralLepton else .chargedLepton
  else
    if 0 < sixElectricCharge d then .up else .down

def chargeSix : Channel → ℤ
  | .up => 4
  | .down => -2
  | .chargedLepton => -6
  | .neutralLepton => 0

theorem channel_charge : ∀ x : Spinor,
    sixElectricCharge (doubletEnd x) = chargeSix (channel x) ∧
    channel (partner x) = channel x := by decide

def colourMultiplicity : Channel → ℕ
  | .up | .down => 3
  | .chargedLepton | .neutralLepton => 1

theorem doublet_multiplicity (c : Channel) :
    (Finset.univ.filter fun x : Spinor => weak x.1 = 1 ∧ channel x = c).card =
      colourMultiplicity c := by cases c <;> decide

abbrev RootPair := (b : Bool) × PhysicalBranch b 2

def rootBits (r : RootPair) : Spinor := spinEquiv r.1 ((spinWithFamilyEquiv r.1) r.2).1

def rootFamily (r : RootPair) : Fin 3 := ((spinWithFamilyEquiv r.1) r.2).2

def atRoot (b : Bool) (x : Spinor) (u : Fin 3) : RootPair :=
  ⟨b, (spinWithFamilyEquiv b).symm ((spinEquiv b).symm x, u)⟩

@[simp] theorem rootBits_at (b : Bool) (x : Spinor) (u : Fin 3) :
    rootBits (atRoot b x u) = x := by simp [rootBits, atRoot]

@[simp] theorem rootFamily_at (b : Bool) (x : Spinor) (u : Fin 3) :
    rootFamily (atRoot b x u) = u := by simp [rootFamily, atRoot]

theorem atRoot_coordinates (r : RootPair) : atRoot r.1 (rootBits r) (rootFamily r) = r := by
  obtain ⟨b,r⟩ := r
  simp [atRoot, rootBits, rootFamily]

/-- Signed charge on the E8 weight itself, in units of 1/6. -/
def rootCharge (r : RootPair) : ℤ := spinGrad r.1 * sixElectricCharge (rootBits r)

theorem rootCharge_cartesian (r : RootPair) :
    let w := d5Cartesian r.1 (((spinWithFamilyEquiv r.1) r.2).1)
    rootCharge r = w 0 + w 1 + w 2 - 3 * w 4 := by
  obtain ⟨b,r⟩ := r
  change spinGrad b * sixElectricCharge (spinEquiv b ((spinWithFamilyEquiv b) r).1) = _
  unfold sixElectricCharge
  simp_rw [spinEquiv_coordinates]
  cases b <;> simp [spinGrad, ParticleFamily.E8D5Data.spinSign2, ParticleFamily.E8D5Data.spinSign3]
  ring

/-- Local mass flip. A family reflection may be selected at the same event. -/
def rootFlip (r : RootPair) (v : Fin 3) : RootPair := atRoot (!r.1) (partner (rootBits r)) v

theorem flip_observations (r : RootPair) (v : Fin 3) :
    rootCharge (rootFlip r v) = rootCharge r ∧
    channel (rootBits (rootFlip r v)) = channel (rootBits r) ∧
    rootFamily (rootFlip r v) = v := by
  have hs : ∀ b : Bool, spinGrad (!b) = -spinGrad b := by decide
  simp [rootCharge, rootFlip, hs, (partner_reverses_charge _).1, (channel_charge _).2, atRoot,
    rootBits, rootFamily]

theorem two_flips (r : RootPair) (v : Fin 3) :
    rootFlip (rootFlip r v) (rootFamily r) = r := by
  change atRoot (!!r.1) (partner (rootBits (atRoot (!r.1) (partner (rootBits r)) v))) _ = r
  rw [rootBits_at, partner_involutive, Bool.not_not, atRoot_coordinates]

end MarkovScattering.ParticleRootMass

end

section

/-! Deterministic sensors of one factor of a product reflection walk. The
other factor is hidden even when the whole finite sensor record is retained. -/

namespace MarkovScattering.ParticleFamily

open ParticleWalk
open scoped BigOperators

variable {X Y I J S : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

/-- Probability of a specified finite observation record, starting at the
current state. The record includes the label at time zero. -/
noncomputable def historyProbability [DecidableEq S] (W : Walk X I) (sensor : X → S) :
    List S → X → ℝ
  | [], _ => 1
  | a :: as, x =>
    if sensor x = a then ∑ y, W.kernel x y * historyProbability W sensor as y else 0

omit [Fintype X] [Fintype Y] in
theorem product_expect_left (U : Walk X I) (V : Walk Y J) [Fintype X] [Fintype Y]
    (g : X → ℝ) (x : X) (v : Y) :
    ∑ z, (productWalk U V).kernel (x,v) z * g z.1 =
      ((∑ i, U.rate i * g (U.reflection i x)) + (∑ j, V.rate j) * g x) /
        ((∑ i, U.rate i) + ∑ j, V.rate j) := by
  rw [(productWalk U V).kernel_apply_eq_reflection_sum, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Finset.sum_mul]
  rfl

omit [Fintype X] [Fintype Y] in
theorem product_expect_right (U : Walk X I) (V : Walk Y J) [Fintype X] [Fintype Y]
    (g : Y → ℝ) (x : X) (v : Y) :
    ∑ z, (productWalk U V).kernel (x,v) z * g z.2 =
      ((∑ i, U.rate i) * g v + ∑ j, V.rate j * g (V.reflection j v)) /
        ((∑ i, U.rate i) + ∑ j, V.rate j) := by
  rw [(productWalk U V).kernel_apply_eq_reflection_sum, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Finset.sum_mul]
  rfl

/-- No finite matter-only record distinguishes the second coordinates of a
fixed initial matter state, for arbitrary rates of both factors. -/
theorem matter_history_independent [DecidableEq S] (U : Walk X I) (V : Walk Y J)
    (sensor : X → S) (word : List S) (x : X) (u v : Y) :
    historyProbability (productWalk U V) (sensor ∘ Prod.fst) word (x,u) =
      historyProbability (productWalk U V) (sensor ∘ Prod.fst) word (x,v) := by
  induction word generalizing x u v with
  | nil => rfl
  | cons a as ih =>
    let h := historyProbability (productWalk U V) (sensor ∘ Prod.fst) as
    let g : X → ℝ := fun y => h (y,v)
    have hz (z : X × Y) : h z = g z.1 := ih z.1 z.2 v
    have eq (w : Y) :
        ∑ z, (productWalk U V).kernel (x,w) z * h z =
          ∑ z, (productWalk U V).kernel (x,w) z * g z.1 := by
      exact Finset.sum_congr rfl (fun z _ => congrArg (_ * ·) (hz z))
    simp only [historyProbability, Function.comp_apply]
    change (if sensor x = a then ∑ z, (productWalk U V).kernel (x,u) z * h z else 0) =
      if sensor x = a then ∑ z, (productWalk U V).kernel (x,v) z * h z else 0
    rw [eq u, eq v, product_expect_left, product_expect_left]


/-- Dually, a family-only record depends on no initial matter coordinate. -/
theorem family_history_independent [DecidableEq S] (U : Walk X I) (V : Walk Y J)
    (sensor : Y → S) (word : List S) (x y : X) (v : Y) :
    historyProbability (productWalk U V) (sensor ∘ Prod.snd) word (x,v) =
      historyProbability (productWalk U V) (sensor ∘ Prod.snd) word (y,v) := by
  induction word generalizing x y v with
  | nil => rfl
  | cons a as ih =>
    let h := historyProbability (productWalk U V) (sensor ∘ Prod.snd) as
    let g : Y → ℝ := fun w => h (y,w)
    have hz (z : X × Y) : h z = g z.2 := ih z.1 y z.2
    have eq (w : X) :
        ∑ z, (productWalk U V).kernel (w,v) z * h z =
          ∑ z, (productWalk U V).kernel (w,v) z * g z.2 := by
      exact Finset.sum_congr rfl (fun z _ => congrArg (_ * ·) (hz z))
    simp only [historyProbability, Function.comp_apply]
    change (if sensor v = a then ∑ z, (productWalk U V).kernel (x,v) z * h z else 0) =
      if sensor v = a then ∑ z, (productWalk U V).kernel (y,v) z * h z else 0
    rw [eq x, eq y, product_expect_right, product_expect_right]

end MarkovScattering.ParticleFamily

end

section

/-! An observer criterion on the E8 root-state model. All finite histories
of matter-only readings agree across the three family copies. A calibrated
one-step family window resolves them unless the rates have a precise alias.

The ambient 240 are root states. The eight neutral Cartan directions of the
248-dimensional adjoint representation are not additional root states here.
These model labels are projections onto A2 weights. Assigning them to measured
physical generations requires a separate identification. -/

namespace MarkovScattering.ParticleFamily.E8

open scoped BigOperators

/-- All matter-only finite histories, including the six-class sensor, coincide
between initial states with the same matter coordinates. -/
theorem e8_matter_history {S : Type*} [DecidableEq S] (hand : Bool) (ratesD : Fin 5 → ℝ)
    (posD : ∀ i, 0 < ratesD i) (ratesA : Fin 3 → ℝ) (posA : ∀ i, 0 < ratesA i)
    (sensor : Fin 27 → S) (word : List S) (x : Fin 27) (u v : Fin 3) :
    historyProbability (d5A2Walk hand ratesD posD ratesA posA) (sensor ∘ Prod.fst) word (x,u) =
      historyProbability (d5A2Walk hand ratesD posD ratesA posA) (sensor ∘ Prod.fst) word (x,v) :=
  matter_history_independent _ _ sensor word x u v

/-- The unused label of a pair of distinct family weights. -/
def thirdFamily (u v : Fin 3) : Fin 3 := Fin.ofNat 3 (3-u.val-v.val)

/-- The A2 reflection fixing a specified family label. -/
def fixedGenerator (hand : Bool) (v : Fin 3) : Fin 3 :=
  (if hand then ![1,0,2] else ![2,0,1]) v

/-- Rates indexed by the fixed family, rather than by a chosen simple root. -/
def fixedRate (hand : Bool) (r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  r ∘ fixedGenerator hand

private theorem unique_for_target : ∀ (b : Bool) (u v i : Fin 3),
    a2Action b i u = v ↔ i = fixedGenerator b (if u=v then u else thirdFamily u v) := by
  decide

private theorem family_sum (b : Bool) (r : Fin 3 → ℝ) (u v : Fin 3) :
    ∑ i, r i * (if a2Action b i u = v then 1 else 0) =
      if u = v then fixedRate b r u else fixedRate b r (thirdFamily u v) := by
  simp_rw [unique_for_target]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split <;> rfl

/-- One-step probability of a binary detector for one target family, summing
over the outgoing matter coordinate. -/
noncomputable def familyProbe (hand : Bool) (rD : Fin 5 → ℝ) (pD : ∀ i, 0 < rD i)
    (rA : Fin 3 → ℝ) (pA : ∀ i, 0 < rA i) (x : Fin 27) (u target : Fin 3) : ℝ :=
  ∑ z, (d5A2Walk hand rD pD rA pA).kernel (x,u) z * (if z.2 = target then 1 else 0)

def familyNumerator (M : ℝ) (β : Fin 3 → ℝ) (u v : Fin 3) : ℝ :=
  if u = v then M + β u else β (thirdFamily u v)

/-- Family probes need no matter readout. Their exact likelihoods depend only
on the total matter rate and the three family rates. -/
theorem familyProbe_formula (hand : Bool) (rD : Fin 5 → ℝ) (pD : ∀ i, 0 < rD i)
    (rA : Fin 3 → ℝ) (pA : ∀ i, 0 < rA i) (x : Fin 27) (u target : Fin 3) :
    familyProbe hand rD pD rA pA x u target =
      familyNumerator (∑ i, rD i) (fixedRate hand rA) u target /
        ((∑ i, rD i) + ∑ j, rA j) := by
  unfold familyProbe d5A2Walk
  rw [product_expect_right (g := fun y => if y = target then 1 else 0)]
  change ((∑ i, rD i) * (if u = target then 1 else 0) +
    ∑ j, rA j * (if a2Action hand j u = target then 1 else 0)) / _ = _
  rw [family_sum]
  by_cases h : u = target <;> simp [familyNumerator, h, d5Walk, a2Walk]

private theorem third_comm : ∀ u v : Fin 3, thirdFamily u v = thirdFamily v u := by decide

private theorem third_other : ∀ u v z : Fin 3,
    u ≠ v → z ≠ u → z ≠ v → thirdFamily u z = v ∧ thirdFamily v z = u := by decide

private theorem numerator_alias (M : ℝ) (β : Fin 3 → ℝ) (u v : Fin 3) (huv : u ≠ v) :
    (∀ z, familyNumerator M β u z = familyNumerator M β v z) ↔
      β u = β v ∧ β (thirdFamily u v) = M+β u := by
  constructor
  · intro h
    have hu := h u
    have hv := h v
    simp [familyNumerator, huv, Ne.symm huv, third_comm v u] at hu hv
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨he,hb⟩ z
    by_cases hzu : z=u
    · subst z
      simp [familyNumerator, Ne.symm huv, third_comm v u, hb]
    by_cases hzv : z=v
    · subst z
      simp [familyNumerator, huv, hb, he]
    obtain ⟨h₁,h₂⟩ := third_other u v z huv hzu hzv
    simp [familyNumerator, Ne.symm hzu, Ne.symm hzv, h₁, h₂, he]

/-- Exact alias criterion for the one-step family survey. If two starts
differ, their three detector probabilities coincide precisely when the
two fixed-family rates agree and the remaining rate exceeds these by the
total matter rate. -/
theorem familyProbe_alias_iff (hand : Bool) (rD : Fin 5 → ℝ) (pD : ∀ i, 0 < rD i)
    (rA : Fin 3 → ℝ) (pA : ∀ i, 0 < rA i) (x : Fin 27) (u v : Fin 3) (huv : u ≠ v) :
    (∀ z, familyProbe hand rD pD rA pA x u z = familyProbe hand rD pD rA pA x v z) ↔
      fixedRate hand rA u = fixedRate hand rA v ∧
      fixedRate hand rA (thirdFamily u v) = (∑ i, rD i) + fixedRate hand rA u := by
  have hd : (∑ i, rD i) + ∑ j, rA j ≠ 0 :=
    (add_pos (Finset.sum_pos (fun i _ => pD i) Finset.univ_nonempty)
      (Finset.sum_pos (fun j _ => pA j) Finset.univ_nonempty)).ne'
  simp only [familyProbe_formula, div_left_inj' hd]
  exact numerator_alias _ _ u v huv

/-- Equal family rates give distinct one-step family records, provided the
matter updates have positive total rate. The matter-only record still agrees. -/
theorem equal_rate_family_separates (hand : Bool) (rD : Fin 5 → ℝ) (pD : ∀ i, 0 < rD i)
    (r : ℝ) (hr : 0 < r) (x : Fin 27) (u v : Fin 3) (huv : u ≠ v) :
    ∃ z, familyProbe hand rD pD (fun _ => r) (fun _ => hr) x u z ≠
      familyProbe hand rD pD (fun _ => r) (fun _ => hr) x v z := by
  by_contra! h
  have he := (familyProbe_alias_iff hand rD pD (fun _ => r) (fun _ => hr) x u v huv).1 h
  have hp : 0 < ∑ i, rD i := Finset.sum_pos (fun i _ => pD i) Finset.univ_nonempty
  simp only [fixedRate, Function.comp_apply] at he
  linarith [he.2]

end MarkovScattering.ParticleFamily.E8

end


