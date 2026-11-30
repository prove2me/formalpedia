-- Prove2me | Definitions.hex_1d.hex_18.Def_MarkovScatteringJoint_NativeSupport_11
-- name    : MarkovScatteringJoint_NativeSupport_11
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T05:09:48.369681+00:00
-- url     : https://prove2.me/theorems/1d188561-f274-54ce-b2a5-91fa84fccd46
-- title:
--   Native electron–photon support from ParticleSpeciesBosonsOrbit
-- statement:
--   Source context for the measured electron–photon line, carrying these native mathematical modules and their certified helper results: ParticleSpeciesBosonsOrbit, ParticleSpeciesBosonsCharge, ParticleRootMassNeutral.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/ParticleSpeciesBosonsOrbit.lean

import Definitions.hex_7a.hex_f5.Def_MarkovScatteringJoint_NativeSupport_10
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Definitions.hex_20.hex_f2.Def_MarkovScatteringJoint_NativeSupport_07
import Mathlib.Data.Real.Sqrt

section

/-! Exact scalar slice for the one-doublet covariant vacuum response. -/

namespace MarkovScattering.ParticleSpecies.Bosons
noncomputable section
open Matrix
open scoped Matrix

def doubletRadiusSq (u : Fin 2 → ℂ) : ℝ :=
  Complex.normSq (u 0) + Complex.normSq (u 1)

/-- A normalized orientation matrix sending the fixed vacuum to the doublet. -/
def doubletOrientation (u : Fin 2 → ℂ) (r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (↑r : ℂ)⁻¹ • !![star (u 1), u 0; -(star (u 0)), u 1]

theorem orientation_applies (u : Fin 2 → ℂ) {r : ℝ} (hr : r ≠ 0) :
    doubletOrientation u r *ᵥ vacuum r = u := by
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  funext i
  fin_cases i <;> simp [doubletOrientation, vacuum, mulVec, dotProduct, Fin.sum_univ_two] <;>
    field_simp [hc]

private theorem radius_cast (u : Fin 2 → ℂ) (r : ℝ)
    (h : doubletRadiusSq u = r^2) :
    u 0 * star (u 0) + u 1 * star (u 1) = (r : ℂ)^2 := by
  have hc := congrArg (fun x : ℝ => (x : ℂ)) h
  simpa only [doubletRadiusSq, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.star_def, Complex.mul_conj] using hc

theorem orientation_det (u : Fin 2 → ℂ) {r : ℝ} (hr : r ≠ 0)
    (h : doubletRadiusSq u = r^2) : (doubletOrientation u r).det = 1 := by
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  rw [det_fin_two]
  simp [doubletOrientation]
  field_simp [hc]
  rw [← radius_cast u r h]
  simp only [Complex.star_def]
  ring

theorem orientation_isometry (u : Fin 2 → ℂ) {r : ℝ} (hr : r ≠ 0)
    (h : doubletRadiusSq u = r^2) :
    (doubletOrientation u r)ᴴ * doubletOrientation u r = 1 := by
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [doubletOrientation, Matrix.mul_apply, Fin.sum_univ_two, Complex.star_def] <;>
    field_simp [hc]
  all_goals
    have hh := radius_cast u r h
    simp only [Complex.star_def] at hh
    rw [← hh]
    ring

/-- The SU(2) slice has just the nonzero radial norm as an orbit coordinate. -/
theorem doublet_aligns_with_radial_vacuum (u : Fin 2 → ℂ) {r : ℝ} (hr : 0 < r)
    (h : doubletRadiusSq u = r^2) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ,
      Uᴴ * U = 1 ∧ U.det = 1 ∧ U *ᵥ vacuum r = u :=
  ⟨doubletOrientation u r, orientation_isometry u hr.ne' h,
    orientation_det u hr.ne' h, orientation_applies u hr.ne'⟩

private theorem radius_dot (u : Fin 2 → ℂ) :
    (doubletRadiusSq u : ℂ) = star u ⬝ᵥ u := by
  simp [doubletRadiusSq, dotProduct, Fin.sum_univ_two, Complex.star_def,
    Complex.normSq_eq_conj_mul_self]

theorem radius_preserved (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1)
    (u : Fin 2 → ℂ) : doubletRadiusSq (U *ᵥ u) = doubletRadiusSq u := by
  apply Complex.ofReal_injective
  rw [radius_dot, radius_dot, Matrix.star_mulVec, dotProduct_mulVec, Matrix.vecMul_vecMul,
    hU, Matrix.vecMul_one]

end
end MarkovScattering.ParticleSpecies.Bosons

end

section

/-! Residual electromagnetic charges and mass-scale identifiability for the
common quadratic doublet response. -/

namespace MarkovScattering.ParticleSpecies.Bosons
noncomputable section
open Matrix
open scoped Matrix

/-- The diagonal SU(2) lift of a residual U(1) transformation. The
hypercharge phase multiplying it on the doublet is q. -/
def residualLift (q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![q,0;0,star q]

def wPlusGenerator : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;0,0]

def wMinusGenerator : Matrix (Fin 2) (Fin 2) ℂ := !![0,0;1,0]

def weakNeutralGenerator : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,-1]

theorem residual_fixes_vacuum (q : ℂ) (r : ℝ) (hq : q*star q = 1) :
    q • (residualLift q *ᵥ vacuum r) = vacuum r := by
  funext i
  fin_cases i
  · simp [residualLift, vacuum]
  · simp [residualLift, vacuum]
    simp only [Complex.star_def] at hq
    calc
      _ = (q * (starRingEnd ℂ) q) * (r : ℂ) := by ring
      _ = _ := by rw [hq, one_mul]

/-- Conjugation by the residual lift gives opposite electromagnetic phases
to the two W directions and leaves the neutral gauge generator fixed. -/
theorem residual_charged_actions (q : ℂ) (hq : q*star q = 1) :
    residualLift q * wPlusGenerator * (residualLift q)ᴴ = q^2 • wPlusGenerator ∧
    residualLift q * wMinusGenerator * (residualLift q)ᴴ = (star q)^2 • wMinusGenerator ∧
    residualLift q * weakNeutralGenerator * (residualLift q)ᴴ = weakNeutralGenerator := by
  have h' : star q * q = 1 := by rwa [mul_comm]
  simp only [Complex.star_def] at hq h'
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [residualLift, wPlusGenerator, wMinusGenerator, weakNeutralGenerator,
      Matrix.mul_apply, Fin.sum_univ_two, pow_two, hq, h']

/-- Once the radial norm is measured, the three massive quadratic responses
recover the three real coupling strengths in the given normalization. -/
theorem recover_squared_couplings (g gp coupling : ℝ) {r : ℝ} (hr : r ≠ 0) :
    (2*chargedMassSq g r/r^2,
      2*(neutralMassSq g gp r-chargedMassSq g r)/r^2,
      radialMassSq coupling r/(4*r^2)) = (g^2,gp^2,coupling) := by
  simp only [chargedMassSq, neutralMassSq, radialMassSq, Prod.mk.injEq]
  constructor
  · field_simp [hr]
  constructor
  · field_simp [hr]
    ring
  · field_simp [hr]

/-- Pole masses alone leave a genuine scale alias. Scaling the vacuum
radius and compensating the couplings preserves all three masses. -/
theorem unmeasured_vacuum_alias (g gp r coupling : ℝ) {t : ℝ} (ht : t ≠ 0) :
    chargedMassSq (g/t) (t*r) = chargedMassSq g r ∧
      neutralMassSq (g/t) (gp/t) (t*r) = neutralMassSq g gp r ∧
      radialMassSq (coupling/t^2) (t*r) = radialMassSq coupling r := by
  unfold chargedMassSq neutralMassSq radialMassSq
  refine ⟨?_,?_,?_⟩ <;> field_simp [ht]

end
end MarkovScattering.ParticleSpecies.Bosons

end

section

/-! The massless direction of the doublet vacuum fixes the charge that the
Dirac root sees. On the two ends of a neutral Higgs flip the photon currents
agree while the massive neutral current can distinguish the spatial hands. -/

namespace MarkovScattering.ParticleRootMass

open ParticleD5 ParticleFamily.E8
open ParticleSpecies.Bosons
noncomputable section

def twiceWeak (x : Spinor) : ℤ := (minus (x.1 4) : ℤ) - (minus (x.1 3) : ℤ)

theorem electric_from_weak : ∀ x : Spinor,
    sixElectricCharge x = 3 * twiceWeak x + sixHypercharge x := by decide

theorem singlet_after_doublet : ∀ x : Spinor, weak x.1 = 1 →
    twiceWeak (partner x) = 0 ∧ (twiceWeak x = 1 ∨ twiceWeak x = -1) := by decide

theorem charged_weak_partner : ∀ x : Spinor,
    (weak x.1 = 1 → sixElectricCharge (reflect 3 x) =
      sixElectricCharge x - 6*twiceWeak x) ∧
    (weak x.1 ≠ 1 → reflect 3 x = x) := by decide

def t3 (r : RootPair) : ℝ := (spinGrad r.1 : ℝ) * (twiceWeak (rootBits r) : ℝ) / 2

def hyper (r : RootPair) : ℝ := (spinGrad r.1 : ℝ) * (sixHypercharge (rootBits r) : ℝ) / 6

def qEM (r : RootPair) : ℝ := (rootCharge r : ℝ) / 6

theorem same_charge_chart (r : RootPair) : qEM r = t3 r + hyper r := by
  simp [qEM, rootCharge, electric_from_weak, t3, hyper]
  ring

def fieldNorm (g gp : ℝ) : ℝ := Real.sqrt (g^2+gp^2)

def emUnit (g gp : ℝ) : ℝ := g*gp/fieldNorm g gp

def neutralCurrent (g gp : ℝ) (r : RootPair) (w : WeakField) : ℝ :=
  g*t3 r*w 2 + gp*hyper r*w 3

theorem photon_reads_root (g gp : ℝ) (r : RootPair) :
    neutralCurrent g gp r (photonAxis g gp) / fieldNorm g gp = emUnit g gp * qEM r := by
  rw [same_charge_chart]
  simp [neutralCurrent, photonAxis, emUnit]
  ring

theorem z_reads_root (g gp : ℝ) (r : RootPair) :
    neutralCurrent g gp r (zAxis g gp) =
      (g^2+gp^2)*t3 r-gp^2*qEM r := by
  rw [same_charge_chart]
  simp [neutralCurrent, zAxis]
  ring

theorem photon_agrees_on_flip (g gp : ℝ) (r : RootPair) (v : Fin 3) :
    neutralCurrent g gp (rootFlip r v) (photonAxis g gp) / fieldNorm g gp =
      neutralCurrent g gp r (photonAxis g gp) / fieldNorm g gp := by
  rw [photon_reads_root, photon_reads_root]
  simp only [qEM, (flip_observations r v).1]

theorem z_separates_hands (g gp : ℝ) (r : RootPair) (v : Fin 3)
    (hd : weak (rootBits r).1 = 1) :
    neutralCurrent g gp r (zAxis g gp) - neutralCurrent g gp (rootFlip r v) (zAxis g gp) =
      (g^2+gp^2)*t3 r := by
  have hz : t3 (rootFlip r v) = 0 := by simp [t3, rootFlip, (singlet_after_doublet _ hd).1]
  simp only [z_reads_root, qEM, hz, (flip_observations r v).1]
  ring

/-- Measure the vacuum norm and both vector gaps in this quadratic model.
Their combination predicts the electromagnetic coupling strength. -/
theorem em_strength_from_poles (g gp r : ℝ) (hr : r ≠ 0) (hg : 0 < g^2+gp^2) :
    (emUnit g gp)^2 = 2*chargedMassSq g r/r^2 *
       (1-chargedMassSq g r/neutralMassSq g gp r) := by
  have hs := Real.sq_sqrt hg.le
  rw [emUnit, div_pow, fieldNorm, hs]
  unfold chargedMassSq neutralMassSq
  field_simp [hr,hg.ne']
  ring

/-- Within a rest gate linear in the neutral radial field, the same gap
calibrates the single radial insertion. The field is r + h/√2. -/
theorem radial_mass_response (r h y : ℝ) (hr : r ≠ 0) :
    (r+h/Real.sqrt 2)*y - r*y = h*(r*y)/(Real.sqrt 2*r) := by
  field_simp [hr, Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)]
  ring

end
end MarkovScattering.ParticleRootMass

end


