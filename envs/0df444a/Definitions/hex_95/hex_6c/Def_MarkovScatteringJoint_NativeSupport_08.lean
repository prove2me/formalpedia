-- Prove2me | Definitions.hex_95.hex_6c.Def_MarkovScatteringJoint_NativeSupport_08
-- name    : MarkovScatteringJoint_NativeSupport_08
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T05:08:14.194525+00:00
-- url     : https://prove2.me/theorems/956cf2af-ac5b-4120-b4cb-b6b9c71b0960
-- title:
--   Native electron–photon support from ParticleRootMassFamily
-- statement:
--   Source context for the measured electron–photon line, carrying these native mathematical modules and their certified helper results: ParticleRootMassFamily, ParticleDiracLine, ParticleDiracLineWard.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/ParticleRootMassFamily.lean

import Definitions.hex_20.hex_f2.Def_MarkovScatteringJoint_NativeSupport_07
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Perm

section

/-! Mass readings on the three actual A2 family weights. On a mass flip,
hold the family index or select one of its three root reflections. In a
two-rate subfamily, two off-diagonal readings invert the complete positive
rest spectrum and every ordered mass triple can be realized. -/

open scoped BigOperators

namespace MarkovScattering.ParticleRootMass

open ParticleFamily.E8

noncomputable section

structure FamilyLaw where
  hold : ℝ
  special : ℝ
  common : ℝ
  hold_nonneg : 0 ≤ hold
  special_nonneg : 0 ≤ special
  common_nonneg : 0 ≤ common
  total : hold + special + 2 * common = 1

/-- The distinguished reflection exchanges 0 and 1. Both remaining
transpositions have the common rate. All are actual E8 family moves. -/
def FamilyLaw.jump (L : FamilyLaw) (b : Bool) (u v : Fin 3) : ℝ :=
  (if u = v then L.hold else 0) +
  ∑ z : Fin 3, if a2Action b (fixedGenerator b z) u = v then
    (if z = 2 then L.special else L.common) else 0

def FamilyLaw.matrix (L : FamilyLaw) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![L.hold+L.common,L.special,L.common;
     L.special,L.hold+L.common,L.common;
     L.common,L.common,L.hold+L.special]

private theorem reflection_chart : ∀ (b : Bool) (z u : Fin 3),
    a2Action b (fixedGenerator b z) u =
    ((![![0,2,1],![2,1,0],![1,0,2]] : Fin 3 → Fin 3 → Fin 3) z u) := by decide

theorem FamilyLaw.jump_eq (L : FamilyLaw) (b : Bool) (u v : Fin 3) :
    L.jump b u v = L.matrix u v := by
  fin_cases u <;> fin_cases v <;>
    simp [FamilyLaw.jump, FamilyLaw.matrix, reflection_chart, Fin.sum_univ_succ]

theorem FamilyLaw.matrix_nonneg (L : FamilyLaw) (u v : Fin 3) : 0 ≤ L.matrix u v := by
  have hh := L.hold_nonneg
  have hs := L.special_nonneg
  have hc := L.common_nonneg
  fin_cases u <;> fin_cases v <;> simp [FamilyLaw.matrix] <;> linarith

theorem FamilyLaw.row_total (L : FamilyLaw) (u : Fin 3) : ∑ v, L.matrix u v = 1 := by
  fin_cases u <;> simp [FamilyLaw.matrix, Fin.sum_univ_succ] <;> linarith [L.total]

def wave : Fin 3 → Fin 3 → ℝ := ![![1,-1,0], ![1,1,-2], ![1,1,1]]

def gain (L : FamilyLaw) : Fin 3 → ℝ :=
  ![L.hold+L.common-L.special, L.hold+L.special-L.common, 1]

theorem FamilyLaw.mode (L : FamilyLaw) (b : Bool) (i u : Fin 3) :
    ∑ v, L.jump b u v * wave i v = gain L i * wave i u := by
  simp_rw [FamilyLaw.jump_eq]
  fin_cases i <;> fin_cases u <;> simp [FamilyLaw.matrix, wave, gain, Fin.sum_univ_succ] <;>
    linarith [L.total]

/-- All functions on the family labels have been accounted for. -/
theorem modes_complete (f : Fin 3 → ℝ) (u : Fin 3) :
    f u = (f 0 - f 1)/2 * wave 0 u +
      (f 0 + f 1 - 2*f 2)/6 * wave 1 u +
      (f 0 + f 1 + f 2)/3 * wave 2 u := by
  fin_cases u <;> simp [wave] <;> ring

/-- Determining both lighter rest-gap ratios requires only two off-diagonal
conditional probabilities in the calibrated, nonnegative-gain chamber. -/
theorem mass_readings (L : FamilyLaw) (b : Bool) :
    gain L 0 = 1-2*L.jump b 0 1-L.jump b 0 2 ∧
    gain L 1 = 1-3*L.jump b 0 2 ∧ gain L 2 = 1 := by
  simp [gain, FamilyLaw.jump_eq, FamilyLaw.matrix]
  constructor <;> linarith [L.total]

def fit (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) : FamilyLaw where
  hold := (u+v)/2
  common := (1-v)/3
  special := (1-v)/3 + (v-u)/2
  hold_nonneg := by linarith
  common_nonneg := by linarith
  special_nonneg := by linarith
  total := by ring

theorem fitted_gains (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    gain (fit u v hu huv hv) = ![u,v,1] := by
  funext i
  fin_cases i <;> simp [fit, gain] <;> ring

/-- A single positive largest gap (the event rate) sets the unit; the
ordered lighter gaps are arbitrary including coincidence and zero. -/
theorem realizes_three (m₀ m₁ m₂ : ℝ) (h₀ : 0 ≤ m₀) (h₁ : m₀ ≤ m₁)
    (h₂ : m₁ ≤ m₂) (hpos : 0 < m₂) :
    ∃ L : FamilyLaw, ∀ i : Fin 3, m₂ * gain L i = (![m₀,m₁,m₂] : Fin 3 → ℝ) i := by
  have hu : 0 ≤ m₀/m₂ := div_nonneg h₀ hpos.le
  have huv := div_le_div_of_nonneg_right h₁ hpos.le
  have hv : m₁/m₂ ≤ 1 := (div_le_one hpos).2 h₂
  refine ⟨fit _ _ hu huv hv, fun i => ?_⟩
  rw [fitted_gains]
  fin_cases i <;> simp <;> field_simp [hpos.ne']

/-- Multiplication by any family-independent probe has zero matrix elements
between different modes, regardless of the two chosen family rates. -/
theorem family_blind_selection (i j : Fin 3) (h : i ≠ j) (a : ℝ) :
    ∑ u, wave i u * (a * wave j u) = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [wave, Fin.sum_univ_succ] <;> ring

/-- Direct action of the complete mass-flip endpoint experiment. -/
def flipRead (L : FamilyLaw) (f : RootPair → ℝ) (r : RootPair) : ℝ :=
  ∑ v, L.jump r.1 (rootFamily r) v * f (rootFlip r v)

theorem same_root_mass_gate (L : FamilyLaw) (f : Bool → ParticleD5.Spinor → ℝ)
    (i : Fin 3) (r : RootPair) :
    flipRead L (fun z => f z.1 (rootBits z) * wave i (rootFamily z)) r =
    f (!r.1) (partner (rootBits r)) * (gain L i * wave i (rootFamily r)) := by
  unfold flipRead
  simp only [rootFlip, rootBits_at, rootFamily_at]
  change (∑ v, L.jump r.1 (rootFamily r) v * (f (!r.1) (partner (rootBits r)) * wave i v)) = _
  rw [← L.mode r.1 i (rootFamily r), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  ring

end
end MarkovScattering.ParticleRootMass

end

section

/-! The explicit massive Dirac kinetic matrix, numerator and inverse in
signature (+---), in the four-component Dirac representation. -/

namespace MarkovScattering.ParticleDiracLine

open Matrix

noncomputable section

abbrev Momentum := Fin 4 → ℂ
abbrev Spinor := Fin 4 → ℂ
abbrev SpinMatrix := Matrix (Fin 4) (Fin 4) ℂ

def minkowskiSquare (p : Momentum) : ℂ := p 0^2-p 1^2-p 2^2-p 3^2

/-- γ⁰ p⁰−γ¹ p¹−γ² p²−γ³ p³ in the Dirac basis. -/
def slash (p : Momentum) : SpinMatrix :=
  !![p 0,0,-p 3,-p 1+Complex.I*p 2;
      0,p 0,-p 1-Complex.I*p 2,p 3;
      p 3,p 1-Complex.I*p 2,-p 0,0;
      p 1+Complex.I*p 2,-p 3,0,-p 0]

theorem slash_add (p k : Momentum) : slash (p+k) = slash p + slash k := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slash,Matrix.add_apply,Pi.add_apply] <;> ring

theorem slash_smul (a : ℂ) (p : Momentum) : slash (a • p) = a • slash p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slash,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem slash_square (p : Momentum) : slash p * slash p = minkowskiSquare p • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [slash,minkowskiSquare,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]
    <;> ring_nf <;> simp [Complex.I_sq] <;> ring

def freeKinetic (p : Momentum) (m : ℂ) : SpinMatrix := slash p-m • 1

def freeNumerator (p : Momentum) (m : ℂ) : SpinMatrix := slash p+m • 1

def virtuality (p : Momentum) (m : ℂ) : ℂ := minkowskiSquare p-m^2

def freePropagator (p : Momentum) (m : ℂ) : SpinMatrix :=
  (virtuality p m)⁻¹ • freeNumerator p m

theorem kinetic_shift (p k : Momentum) (m : ℂ) :
    freeKinetic (p+k) m - freeKinetic p m = slash k := by
  rw [freeKinetic,freeKinetic,slash_add]
  abel

theorem kinetic_mul_numerator (p : Momentum) (m : ℂ) :
    freeKinetic p m * freeNumerator p m = virtuality p m • 1 := by
  simp only [freeKinetic,freeNumerator,virtuality,Matrix.sub_mul,Matrix.mul_add,
    Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul,slash_square,smul_sub,smul_smul,pow_two,sub_smul]
  abel

theorem numerator_mul_kinetic (p : Momentum) (m : ℂ) :
    freeNumerator p m * freeKinetic p m = virtuality p m • 1 := by
  simp only [freeKinetic,freeNumerator,virtuality,Matrix.add_mul,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul,slash_square,smul_add,smul_smul,pow_two,sub_smul]
  abel

/-- The ordinary numerator over the scalar virtuality is a two-sided inverse
at regular internal momenta. -/
theorem freePropagator_inverse (p : Momentum) (m : ℂ) (h : virtuality p m ≠ 0) :
    freeKinetic p m * freePropagator p m = 1 ∧ freePropagator p m * freeKinetic p m = 1 := by
  constructor
  · rw [freePropagator,Matrix.mul_smul,kinetic_mul_numerator,smul_smul,inv_mul_cancel₀ h,one_smul]
  · rw [freePropagator,Matrix.smul_mul,numerator_mul_kinetic,smul_smul,inv_mul_cancel₀ h,one_smul]

/-- On the mass shell, the numerator produces an incoming on-shell spinor.
An outgoing row is obtained by the same numerator on the right. -/
theorem numerator_on_shell (p : Momentum) (m : ℂ) (h : virtuality p m = 0) (u v : Spinor) :
    freeKinetic p m *ᵥ (freeNumerator p m *ᵥ u) = 0 ∧
      (v ᵥ* freeNumerator p m) ᵥ* freeKinetic p m = 0 := by
  rw [Matrix.mulVec_mulVec,Matrix.vecMul_vecMul,kinetic_mul_numerator,numerator_mul_kinetic,h]
  simp

end
end MarkovScattering.ParticleDiracLine

end

section

/-! Fixed-order telescoping of a longitudinal marked photon, followed by
the complete Bose sum over the unmarked photon orders. -/

namespace MarkovScattering.ParticleDiracLine

open Matrix

noncomputable section
variable {n : ℕ}

/-- Products nearest to the incoming column act first. -/
def incoming (G : Fin (n+1) → SpinMatrix) (V : Fin n → SpinMatrix) (u : Spinor) :
    Fin (n+1) → Spinor :=
  Fin.induction u (fun i x => G i.succ *ᵥ (V i *ᵥ x))

/-- The outgoing covector is extended backwards to the specified cut. -/
def outgoing (G : Fin (n+1) → SpinMatrix) (V : Fin n → SpinMatrix) (v : Spinor) :
    Fin (n+1) → Spinor :=
  Fin.reverseInduction v (fun i x => (x ᵥ* V i) ᵥ* G i.castSucc)

@[simp] theorem incoming_zero (G : Fin (n+1) → SpinMatrix) (V : Fin n → SpinMatrix) (u : Spinor) :
    incoming G V u 0 = u := by simp [incoming]

@[simp] theorem outgoing_last (G : Fin (n+1) → SpinMatrix) (V : Fin n → SpinMatrix) (v : Spinor) :
    outgoing G V v (Fin.last n) = v := by simp [outgoing]

theorem incoming_succ (G : Fin (n+1) → SpinMatrix) (V : Fin n → SpinMatrix) (u : Spinor) (i : Fin n) :
    incoming G V u i.succ = G i.succ *ᵥ (V i *ᵥ incoming G V u i.castSucc) := by
  simp only [incoming,Fin.induction_succ]

theorem outgoing_castSucc (G : Fin (n+1) → SpinMatrix) (V : Fin n → SpinMatrix) (v : Spinor) (i : Fin n) :
    outgoing G V v i.castSucc = (outgoing G V v i.succ ᵥ* V i) ᵥ* G i.castSucc := by
  simp only [outgoing,Fin.reverseInduction_castSucc]

/-- On one fixed unmarked order, all marked insertion positions cancel.
Only the two external on-shell equations and the two local inverse
identities are needed. The matrices at different momenta need not commute. -/
theorem ordered_telescoping (A B G H : Fin (n+1) → SpinMatrix)
    (V : Fin n → SpinMatrix) (u v : Spinor)
    (hu : A 0 *ᵥ u = 0) (hv : v ᵥ* B (Fin.last n) = 0)
    (hin : ∀ i : Fin n, A i.succ * G i.succ = 1)
    (hout : ∀ i : Fin n, H i.castSucc * B i.castSucc = 1) :
    ∑ j, outgoing H V v j ⬝ᵥ ((B j-A j) *ᵥ incoming G V u j) = 0 := by
  simp only [Matrix.sub_mulVec,dotProduct_sub,Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc (fun j => outgoing H V v j ⬝ᵥ (B j *ᵥ incoming G V u j)),
    Fin.sum_univ_succ (fun j => outgoing H V v j ⬝ᵥ (A j *ᵥ incoming G V u j))]
  have hfirst : outgoing H V v (Fin.last n) ⬝ᵥ
      (B (Fin.last n) *ᵥ incoming G V u (Fin.last n)) = 0 := by
    rw [Matrix.dotProduct_mulVec,outgoing_last,hv,zero_dotProduct]
  have hlast : outgoing H V v 0 ⬝ᵥ (A 0 *ᵥ incoming G V u 0) = 0 := by
    rw [incoming_zero,hu,dotProduct_zero]
  rw [hfirst,hlast,add_zero,zero_add,sub_eq_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.dotProduct_mulVec,outgoing_castSucc,Matrix.vecMul_vecMul,hout,Matrix.vecMul_one,
    ← Matrix.dotProduct_mulVec,incoming_succ,Matrix.mulVec_mulVec,hin,Matrix.one_mulVec]

/-- Channel momentum after the first j in a fixed ordered sequence. -/
def prefixMomentum (p : Momentum) (q : Fin n → Momentum) (j : Fin (n+1)) : Momentum :=
  p + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j.val), q i

@[simp] theorem prefixMomentum_zero (p : Momentum) (q : Fin n → Momentum) :
    prefixMomentum p q 0 = p := by simp [prefixMomentum]

@[simp] theorem prefixMomentum_last (p : Momentum) (q : Fin n → Momentum) :
    prefixMomentum p q (Fin.last n) = p + ∑ i, q i := by
  rw [prefixMomentum,Finset.filter_true_of_mem (fun i _ => i.isLt)]

def orderedPhotonTerm (m : ℂ) (p k : Momentum) (q e : Fin n → Momentum)
    (ε : Momentum) (u v : Spinor) (j : Fin (n+1)) : ℂ :=
  outgoing (fun i => freePropagator (prefixMomentum p q i+k) m) (fun i => slash (e i)) v j ⬝ᵥ
    (slash ε *ᵥ incoming (fun i => freePropagator (prefixMomentum p q i) m) (fun i => slash (e i)) u j)

theorem orderedPhoton_ward (m : ℂ) (p k : Momentum) (q e : Fin n → Momentum)
    (u v : Spinor) (hu : freeKinetic p m *ᵥ u = 0)
    (hv : v ᵥ* freeKinetic (p + (∑ i, q i) + k) m = 0)
    (hin : ∀ i : Fin n, virtuality (prefixMomentum p q i.succ) m ≠ 0)
    (hout : ∀ i : Fin n, virtuality (prefixMomentum p q i.castSucc + k) m ≠ 0) :
    ∑ j, orderedPhotonTerm m p k q e k u v j = 0 := by
  let A := fun i => freeKinetic (prefixMomentum p q i) m
  let B := fun i => freeKinetic (prefixMomentum p q i+k) m
  let G := fun i => freePropagator (prefixMomentum p q i) m
  let H := fun i => freePropagator (prefixMomentum p q i+k) m
  let V := fun i => slash (e i)
  have h : (∑ j, orderedPhotonTerm m p k q e k u v j) =
      ∑ j, outgoing H V v j ⬝ᵥ ((B j-A j) *ᵥ incoming G V u j) := by
    apply Finset.sum_congr rfl
    intro j _
    simp [orderedPhotonTerm,A,B,G,H,V,kinetic_shift]
  rw [h]
  exact ordered_telescoping A B G H V u v
    (by simpa [A] using hu) (by simpa [B] using hv)
    (fun i => (freePropagator_inverse _ _ (hin i)).1) (fun i => (freePropagator_inverse _ _ (hout i)).2)

/-- The full labelled Bose sum, with every permutation of the unmarked
photons and every position of the marked photon. -/
def photonLine (m : ℂ) (p k : Momentum) (q e : Fin n → Momentum)
    (ε : Momentum) (u v : Spinor) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), ∑ j, orderedPhotonTerm m p k (q ∘ σ) (e ∘ σ) ε u v j

theorem photonLine_ward (m : ℂ) (p k : Momentum) (q e : Fin n → Momentum)
    (u v : Spinor) (hu : freeKinetic p m *ᵥ u = 0)
    (hv : v ᵥ* freeKinetic (p + (∑ i, q i) + k) m = 0)
    (hin : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n), virtuality (prefixMomentum p (q ∘ σ) i.succ) m ≠ 0)
    (hout : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n),
      virtuality (prefixMomentum p (q ∘ σ) i.castSucc + k) m ≠ 0) :
    photonLine m p k q e k u v = 0 := by
  unfold photonLine
  apply Finset.sum_eq_zero
  intro σ _
  apply orderedPhoton_ward m p k (q ∘ σ) (e ∘ σ) u v hu _ (hin σ) (hout σ)
  simpa only [Function.comp_apply,Equiv.sum_comp σ q] using hv

end
end MarkovScattering.ParticleDiracLine

end


