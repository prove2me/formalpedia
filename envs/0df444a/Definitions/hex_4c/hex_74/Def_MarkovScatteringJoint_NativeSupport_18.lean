-- Prove2me | Definitions.hex_4c.hex_74.Def_MarkovScatteringJoint_NativeSupport_18
-- name    : MarkovScatteringJoint_NativeSupport_18
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T05:21:26.959038+00:00
-- url     : https://prove2.me/theorems/4c74e9fa-7269-5c78-9885-e71024b6d599
-- title:
--   Native electron–photon support from ParticleDiracLineExternal
-- statement:
--   Source context for the measured electron–photon line, carrying these native mathematical modules and their certified helper results: ParticleDiracLineExternal.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/ParticleDiracLineExternal.lean

import Definitions.hex_7e.hex_f6.Def_MarkovScatteringJoint_NativeSupport_16
import Definitions.hex_81.hex_13.Def_MarkovScatteringJoint_NativeSupport_17

section

/-! Independent finite photon histories can be used as external sensors.
Each insertion samples the sum over copies of a single photon field.
At degree `n`, the centered sensor on each of `n` copies forces every copy
to occur exactly once. This works for repeated field or sensor coordinates. -/

namespace MarkovScattering.ParticleDiracLine

open scoped BigOperators Matrix
open MarkovScattering.ParticlePhoton

noncomputable section

variable {I B : Type*} [Fintype I] [Fintype B] [DecidableEq I]

/-- Independent draws of a finite photon history with law `μ`. -/
def externalLaw (μ : B → ℝ) (x : I → B) : ℝ := ∏ i, μ (x i)

theorem externalLaw_probability (μ : B → ℝ) (hμ : ∀ b, 0 ≤ μ b)
    (h₁ : ∑ b, μ b = 1) :
    (∀ x : I → B, 0 ≤ externalLaw μ x) ∧ (∑ x : I → B, externalLaw μ x) = 1 := by
  constructor
  · intro x
    exact Finset.prod_nonneg fun i _ => hμ (x i)
  · unfold externalLaw
    rw [← Fintype.prod_sum]
    simp [h₁]

private theorem external_factor (μ : B → ℝ) (g : I → B → ℂ) :
    (∑ x : I → B, (externalLaw μ x : ℂ) * ∏ i, g i (x i)) =
      ∏ i, ∑ b, (μ b : ℂ) * g i b := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp [externalLaw, Finset.prod_mul_distrib]

/-- A labelled earlier sensor on each independent replica and one later field
coordinate per insertion slot. The coordinates need not be independent within
any one replica. -/
theorem external_replica_assignments
    (μ : B → ℝ) (sensor field : I → B → ℂ)
    (hcenter : ∀ i, (∑ b, (μ b : ℂ) * sensor i b) = 0) (assign : I → I) :
    (∑ x : I → B, (externalLaw μ x : ℂ) *
      ((∏ i, sensor i (x i)) * ∏ j, field j (x (assign j)))) =
      if Function.Bijective assign then
        ∏ j, ∑ b, (μ b : ℂ) * sensor (assign j) b * field j b
      else 0 := by
  classical
  by_cases ha : Function.Bijective assign
  · rw [if_pos ha]
    let e : I ≃ I := Equiv.ofBijective assign ha
    calc
      _ = ∑ x : I → B, (externalLaw μ x : ℂ) *
          ∏ i, (sensor i (x i) * field (e.symm i) (x i)) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.prod_mul_distrib]
          congr 2
          refine Fintype.prod_bijective e ha _ _ fun j => ?_
          simp [e]
      _ = _ := by
        rw [external_factor μ (fun i b => sensor i b * field (e.symm i) b)]
        apply (Fintype.prod_bijective e ha _ _ fun j => ?_).symm
        simp [e, mul_assoc]
  · rw [if_neg ha]
    have hs : ¬ Function.Surjective assign :=
      fun h => ha ((Fintype.bijective_iff_surjective_and_card assign).2 ⟨h,rfl⟩)
    unfold Function.Surjective at hs
    push_neg at hs
    obtain ⟨i₀, hi₀⟩ := hs
    calc
      _ = ∑ x : I → B, (externalLaw μ x : ℂ) *
          ∏ i, (sensor i (x i) * ∏ j ∈ Finset.univ.filter (fun j => assign j = i), field j (x i)) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.prod_mul_distrib, ← Finset.prod_fiberwise Finset.univ assign (fun j => field j (x (assign j)))]
          congr 2
          apply Finset.prod_congr rfl
          intro i _
          apply Finset.prod_congr rfl
          intro j hj
          rw [(Finset.mem_filter.mp hj).2]
      _ = _ := by
        rw [external_factor μ (fun i b => sensor i b * ∏ j ∈ Finset.univ.filter (fun j => assign j = i), field j b)]
        apply Finset.prod_eq_zero (Finset.mem_univ i₀)
        have he : Finset.univ.filter (fun j => assign j = i₀) = ∅ := by
          simp [hi₀]
        simp [he, hcenter i₀]

/-- The degree-`card I` product of aggregate fields is read out by the product
of earlier sensors. Each surviving term joins the insertion slots bijectively
to the sensors, with one actual two-point function per external leg. -/
theorem external_replica_product
    (μ : B → ℝ) (sensor field : I → B → ℂ)
    (hcenter : ∀ i, (∑ b, (μ b : ℂ) * sensor i b) = 0) :
    (∑ x : I → B, (externalLaw μ x : ℂ) *
      ((∏ i, sensor i (x i)) * ∏ j, ∑ i, field j (x i))) =
      ∑ assign : I → I, if Function.Bijective assign then
        ∏ j, ∑ b, (μ b : ℂ) * sensor (assign j) b * field j b
      else 0 := by
  classical
  simp_rw [Fintype.prod_sum (fun j i => field j _), Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun assign _ => external_replica_assignments μ sensor field hcenter assign)


/-- Extension to any homogeneous field polynomial represented as a finite linear
combination of products, with repeated coordinates allowed both across slots
and across sensors. The weights are arbitrary and may be computed by local
kinetic and vertex operators. -/
theorem external_replica_homogeneous {A : Type*} [Fintype A]
    (μ : B → ℝ) (sensor : I → B → ℂ) (field : A → I → B → ℂ) (c : A → ℂ)
    (hcenter : ∀ i, (∑ b, (μ b : ℂ) * sensor i b) = 0) :
    (∑ x : I → B, (externalLaw μ x : ℂ) *
      ((∏ i, sensor i (x i)) * ∑ a, c a * ∏ j, ∑ i, field a j (x i))) =
      ∑ a, c a * ∑ assign : I → I, if Function.Bijective assign then
        ∏ j, ∑ b, (μ b : ℂ) * sensor (assign j) b * field a j b
      else 0 := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_sum, ← external_replica_product μ sensor (field a) hcenter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- For resolved external modes, off-mode correlations vanish and the surviving
joint reading is the product of measured gains. -/
theorem external_replica_resolved
    (μ : B → ℝ) (sensor field : I → B → ℂ) (gain : I → ℂ)
    (hcenter : ∀ i, (∑ b, (μ b : ℂ) * sensor i b) = 0)
    (hcov : ∀ i j, (∑ b, (μ b : ℂ) * sensor i b * field j b) =
      if i = j then gain j else 0) :
    (∑ x : I → B, (externalLaw μ x : ℂ) *
      ((∏ i, sensor i (x i)) * ∏ j, ∑ i, field j (x i))) = ∏ j, gain j := by
  rw [external_replica_product μ sensor field hcenter]
  classical
  rw [Finset.sum_eq_single id]
  · simp [hcov]
  · intro a _ ha
    split_ifs with hb
    · have hex : ∃ j, a j ≠ j := by
        by_contra! h
        exact ha (funext h)
      obtain ⟨j, hj⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hcov, hj])
    · rfl
  · simp

/-- The scalar projection of the amputated sourced electron line, evaluated
at the supplied external field coordinates. -/
def externalLineReading (D : Finset I → SpinMatrix) (V : I → SpinMatrix)
    (u v : Spinor) (z : I → ℂ) : ℂ :=
  v ⬝ᵥ fun i => ((sourcedKinetic D (affineSource (fun j => z j • V j)))⁻¹ *ᵥ
    sourceBoundary u) (i,Finset.univ)

theorem externalLineReading_scaled (D G : Finset I → SpinMatrix) (V : I → SpinMatrix)
    (u v : Spinor) (z : I → ℂ) (hDG : ∀ T, D T * G T = 1) (h₀ : D ∅ = 1) :
    externalLineReading D V u v z =
      (∏ j, z j) * externalLineReading D V u v (fun _ => 1) := by
  unfold externalLineReading
  simp only [one_smul]
  rw [affineSourcedInverse_scaled D G V u z hDG h₀, dotProduct_smul]
  rfl

private theorem affine_step_grade (G : Finset I → SpinMatrix) (V : I → SpinMatrix)
    (t s : SourceRegister I) (h : t.2.card ≠ s.2.card + 1) :
    weightedSource G (affineSource V) t s = 0 := by
  rw [weightedSource_entry]
  have hz : affineSource V t.2 s.2 = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg]
    intro he
    apply h
    rw [← he, Finset.card_erase_of_mem hj]
    have hp : 0 < t.2.card := Finset.card_pos.mpr ⟨j,hj⟩
    omega
  simp [hz]

private theorem affine_power_grade (G : Finset I → SpinMatrix) (V : I → SpinMatrix)
    (k : ℕ) (t s : SourceRegister I) (h : t.2.card ≠ s.2.card + k) :
    ((weightedSource G (affineSource V))^k) t s = 0 := by
  induction k generalizing t s with
  | zero =>
    have he : t ≠ s := by rintro rfl; simp at h
    simp [he]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ht : t.2.card = a.2.card + 1
    · rw [ih _ _ (by omega), mul_zero]
    · rw [affine_step_grade G V _ _ ht, zero_mul]

/-- The complete degree-`card I` square-free response from the finite
resolvent expansion. The local gate is formed directly from the field and
the photon vertices, so evaluation needs no supplied list of amplitudes. -/
theorem externalLineReading_eq_power (D G : Finset I → SpinMatrix) (V : I → SpinMatrix)
    (u v : Spinor) (z : I → ℂ) (hDG : ∀ S, D S * G S = 1) (h₀ : D ∅ = 1) :
    externalLineReading D V u v z = v ⬝ᵥ fun i =>
      ((weightedSource G (affineSource (fun j => z j • V j))) ^ Fintype.card I *ᵥ
        sourceBoundary u) (i,Finset.univ) := by
  unfold externalLineReading
  rw [sourcedKinetic_inv D G _ hDG]
  have hg : G ∅ = 1 := by simpa [h₀] using hDG ∅
  have he : Matrix.blockDiagonal G *ᵥ sourceBoundary u = sourceBoundary u := by
    funext x
    rcases x with ⟨i,T⟩
    by_cases hT : T = ∅
    · subst T
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply,
        sourceBoundary, hg, Matrix.one_apply, eq_comm]
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply,
        sourceBoundary, hT]
  unfold finiteResponse
  rw [← Matrix.mulVec_mulVec,he]
  congr 1
  funext i
  simp only [Matrix.sum_mulVec, Finset.sum_apply]
  apply Finset.sum_eq_single (Fintype.card I)
  · intro k _ hk
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : a.2 = ∅
    · dsimp only
      rw [affine_power_grade G (fun j => z j • V j) k (i, Finset.univ) a
        (by simpa [ha] using Ne.symm hk), zero_mul]
    · simp [sourceBoundary, ha]
  · simp

/-- A genuine joint external history observation of the electron line. The
later aggregate field is supplied to one sourced inverse and the earlier
sensor product is recorded on the same histories. Dividing by the nonzero
measured external gains recovers the amputated multilinear line coefficient. -/
theorem externalLineReading_joint (D G : Finset I → SpinMatrix) (V : I → SpinMatrix)
    (u v : Spinor) (hDG : ∀ T, D T * G T = 1) (h₀ : D ∅ = 1)
    (μ : B → ℝ) (sensor field : I → B → ℂ) (gain : I → ℂ)
    (hcenter : ∀ i, (∑ b, (μ b : ℂ) * sensor i b) = 0)
    (hcov : ∀ i j, (∑ b, (μ b : ℂ) * sensor i b * field j b) =
      if i = j then gain j else 0) (hg : ∀ i, gain i ≠ 0) :
    (∑ x : I → B, (externalLaw μ x : ℂ) *
      ((∏ i, sensor i (x i)) * externalLineReading D V u v (fun j => ∑ i, field j (x i)))) /
      (∏ i, gain i) = externalLineReading D V u v (fun _ => 1) := by
  have he : (∑ x : I → B, (externalLaw μ x : ℂ) *
      ((∏ i, sensor i (x i)) * externalLineReading D V u v (fun j => ∑ i, field j (x i)))) =
      (∑ x : I → B, (externalLaw μ x : ℂ) *
        ((∏ i, sensor i (x i)) * ∏ j, ∑ i, field j (x i))) *
          externalLineReading D V u v (fun _ => 1) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [externalLineReading_scaled D G V u v (fun j => ∑ i, field j (x i)) hDG h₀]
    simp only [mul_assoc]
  rw [he, external_replica_resolved μ sensor field gain hcenter hcov, mul_comm,
    mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.mpr (fun i _ => hg i))]


/-- The sampled sign at lag `lag` is obtained by actually iterating the
binary transfer for that many steps. -/
def externalBitEvolution (ρ : ℝ) : ℕ → Bool → Bool → ℝ
  | 0, s, t => if s = t then 1 else 0
  | n + 1, s, t => ∑ u, bitTransfer ρ s u * externalBitEvolution ρ n u t

theorem externalBitEvolution_eq (ρ : ℝ) (lag : ℕ) (s t : Bool) :
    externalBitEvolution ρ lag s t = bitTransfer (ρ ^ lag) s t := by
  induction lag generalizing s t with
  | zero => cases s <;> cases t <;> norm_num [externalBitEvolution, bitTransfer]
  | succ k ih =>
    rw [externalBitEvolution, Fintype.sum_bool]
    simp only [ih]
    cases s <;> cases t <;> simp [bitTransfer, pow_succ] <;> ring

/-- Uniform stationary earlier sign followed by the binary transfer. -/
def externalBitPair (ρ : ℝ) (b : Bool × Bool) : ℝ :=
  bitTransfer ρ b.1 b.2 / 2

theorem externalBitPair_sum (ρ : ℝ) : ∑ b, externalBitPair ρ b = 1 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [externalBitPair, bitTransfer]
  ring

theorem externalBitPair_center (ρ : ℝ) :
    (∑ b : Bool × Bool, (externalBitPair ρ b : ℂ) * (bitSign b.1 : ℂ)) = 0 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_bool, externalBitPair, bitTransfer, bitSign]
  push_cast
  ring

theorem externalBitPair_covariance (ρ : ℝ) :
    (∑ b : Bool × Bool,
      (externalBitPair ρ b : ℂ) * (bitSign b.1 : ℂ) * (bitSign b.2 : ℂ)) = ρ := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_bool, externalBitPair, bitTransfer, bitSign]
  push_cast
  ring

/-- Resolved modes with independently calibrated binary transfer gains. -/
def resolvedBitLaw (ρ : I → ℝ) (x : I → Bool × Bool) : ℝ :=
  ∏ i, externalBitPair (ρ i) (x i)

theorem resolvedBitLaw_probability (ρ : I → ℝ) (h : ∀ i, 0 ≤ ρ i) (h' : ∀ i, ρ i < 1) :
    (∀ x, 0 < resolvedBitLaw ρ x) ∧ (∑ x, resolvedBitLaw ρ x) = 1 := by
  constructor
  · intro x
    exact Finset.prod_pos (fun i _ => div_pos (bitTransfer_pos _ (h i) (h' i) _ _) (by norm_num))
  · unfold resolvedBitLaw
    rw [← Fintype.prod_sum]
    simp [externalBitPair_sum]

private theorem resolvedBitLaw_factor (ρ : I → ℝ) (g : I → Bool × Bool → ℂ) :
    (∑ x, (resolvedBitLaw ρ x : ℂ) * ∏ i, g i (x i)) =
      ∏ i, ∑ b, (externalBitPair (ρ i) b : ℂ) * g i b := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp [resolvedBitLaw, Finset.prod_mul_distrib]

private theorem bit_expect_one (ρ : ℝ) : (∑ b, (externalBitPair ρ b : ℂ)) = 1 := by
  exact_mod_cast externalBitPair_sum ρ

theorem resolvedBitLaw_center (ρ : I → ℝ) (i : I) :
    (∑ x, (resolvedBitLaw ρ x : ℂ) * (bitSign (x i).1 : ℂ)) = 0 := by
  classical
  calc
    _ = ∑ x, (resolvedBitLaw ρ x : ℂ) *
        ∏ k, (if k = i then (bitSign (x k).1 : ℂ) else 1) := by
      simp
    _ = _ := by
      rw [resolvedBitLaw_factor ρ (fun k b => if k = i then (bitSign b.1 : ℂ) else 1)]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [externalBitPair_center]

theorem resolvedBitLaw_covariance (ρ : I → ℝ) (i j : I) :
    (∑ x, (resolvedBitLaw ρ x : ℂ) * (bitSign (x i).1 : ℂ) * (bitSign (x j).2 : ℂ)) =
      if i = j then (ρ j : ℂ) else 0 := by
  classical
  calc
    _ = ∑ x, (resolvedBitLaw ρ x : ℂ) *
        ∏ k, ((if k = i then (bitSign (x k).1 : ℂ) else 1) *
          (if k = j then (bitSign (x k).2 : ℂ) else 1)) := by
      simp only [Finset.prod_mul_distrib]
      simp [mul_assoc]
    _ = _ := by
      rw [resolvedBitLaw_factor ρ (fun k b => (if k = i then (bitSign b.1 : ℂ) else 1) *
        (if k = j then (bitSign b.2 : ℂ) else 1))]
      by_cases he : i = j
      · subst j
        rw [if_pos rfl, Finset.prod_eq_single i]
        · simp [← mul_assoc, externalBitPair_covariance]
        · intro k _ hk
          simp [hk, bit_expect_one]
        · simp
      · rw [if_neg he]
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [he, externalBitPair_center]


/-- Resolved, positive, calibrated telegraph sensors give the same result as
the local phase transfer with full Dirac propagation in each proper subset. -/
theorem diracExternal_joint (m : ℂ) (p : Momentum) (q e : I → Momentum) (u v : Spinor)
    (h : ∀ S : Finset I, S ≠ ∅ → S ≠ Finset.univ → virtuality (sourceMomentum p q S) m ≠ 0)
    (ρ : I → ℝ) (hρ : ∀ j, 0 < ρ j) :
    let D := amputatedDiagonal (fun S => freeKinetic (sourceMomentum p q S) m)
    let G := amputatedDiagonal (fun S => freePropagator (sourceMomentum p q S) m)
    let V := fun j => slash (e j)
    (∑ x : I → (I → Bool × Bool), (externalLaw (resolvedBitLaw ρ) x : ℂ) *
      ((∏ i, (bitSign (x i i).1 : ℂ)) *
        externalLineReading D V u v (fun j => ∑ i, (bitSign (x i j).2 : ℂ)))) /
      (∏ i, (ρ i : ℂ)) =
        affineResponseObserve G V u v := by
  dsimp only
  let D : Finset I → SpinMatrix := amputatedDiagonal (fun S => freeKinetic (sourceMomentum p q S) m)
  let G : Finset I → SpinMatrix := amputatedDiagonal (fun S => freePropagator (sourceMomentum p q S) m)
  let V : I → SpinMatrix := fun j => slash (e j)
  have hDG : ∀ S, D S * G S = 1 := by
    intro S
    by_cases hs : S = ∅ ∨ S = Finset.univ
    · simp [D, G, amputatedDiagonal, hs]
    · simp only [D, G, amputatedDiagonal, if_neg hs]
      exact (freePropagator_inverse _ _ (h S (fun he => hs (.inl he)) (fun he => hs (.inr he)))).1
  have h₀ : D ∅ = 1 := by simp [D, amputatedDiagonal]
  calc
    _ = externalLineReading D V u v (fun _ => 1) :=
      externalLineReading_joint D G V u v hDG h₀ (resolvedBitLaw ρ)
        (fun i b => bitSign (b i).1) (fun j b => bitSign (b j).2) (fun i => ρ i)
        (resolvedBitLaw_center ρ) (resolvedBitLaw_covariance ρ)
        (fun i => by change (ρ i : ℂ) ≠ 0; exact_mod_cast (hρ i).ne')
    _ = _ := by
      unfold externalLineReading
      simp only [one_smul]
      exact (affineResponseObserve_eq_sourcedInverse D G V u v hDG h₀).symm


end
end MarkovScattering.ParticleDiracLine

end


