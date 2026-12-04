-- Prove2me | Definitions.hex_a3.hex_45.Def_PNPMission_SDP_EllipsoidRoundGeometry
-- name    : PNPMission_SDP_EllipsoidRoundGeometry
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:19:23.118323+00:00
-- url     : https://prove2.me/theorems/a3451b0f-112d-5946-a23e-128ffbd04327
-- title:
--   SDP solver work: Ellipsoid Round Geometry
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/EllipsoidRoundGeometry.lean`).
--
--   Containment and volume bounds from explicit relative rounding errors.
--   No inverse, conditioning invariant, or precision schedule is postulated as
--   an algorithm. The executable certificate checker is in EllipsoidStateRounding.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/EllipsoidRoundGeometry.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/- Containment and volume bounds from explicit relative rounding errors.
No inverse, conditioning invariant, or precision schedule is postulated as
an algorithm. The executable certificate checker is in EllipsoidStateRounding. -/
import Definitions.hex_48.hex_d1.Def_PNPMission_SDP_EllipsoidRoundBounds
import Definitions.hex_69.hex_2b.Def_PNPMission_SDP_EllipsoidMethod

open Matrix MeasureTheory
namespace PNPMission.Ellipsoid

noncomputable def roundGrowth (k : ℕ) (eps : ℝ) : ℝ := 1+2*(k:ℝ)^2*eps

theorem roundGrowth_pos (k : ℕ) (eps : ℝ) (he : 0 ≤ eps) : 0 < roundGrowth k eps := by
  unfold roundGrowth
  positivity

/-- Right-inverse and relative-error certificates imply actual containment
of the old ellipsoid in the enlarged rounded ellipsoid. -/
theorem relative_round_contains {k : ℕ} (hk : 1 ≤ k) (c b : Fin k → ℝ)
    (L M J : Matrix (Fin k) (Fin k) ℝ) (eps : ℝ) (he : 0 ≤ eps)
    (hMJ : M*J=1)
    (hlin : ∀ i j,|(J*L-1) i j|≤eps)
    (hshift : ∀ i,|(J *ᵥ (c-b)) i|≤eps) :
    ell c L ⊆ ell b (roundGrowth k eps • M) := by
  let gamma := roundGrowth k eps
  have hg : 0 < gamma := roundGrowth_pos k eps he
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk
  rintro x ⟨u,hu,rfl⟩
  have hu' : u ⬝ᵥ u ≤ 1 := hu
  have huN : eNorm u ≤ 1 := by
    rw [← eNorm_sq] at hu'
    nlinarith [eNorm_nonneg u]
  let E := J*L-1
  let d := J *ᵥ (c-b)
  let z := u+E *ᵥ u+d
  have hE : eNorm (E *ᵥ u) ≤ (k:ℝ)^2*eps*eNorm u :=
    eNorm_mulVec_entry_bound hk E eps he hlin u
  have hd : eNorm d ≤ (k:ℝ)*eps := eNorm_le_of_entries hk d eps he hshift
  have hz : eNorm z ≤ gamma := by
    have h1 := eNorm_add (u+E *ᵥ u) d
    have h2 := eNorm_add u (E *ᵥ u)
    have h3 := mul_le_mul_of_nonneg_left huN (mul_nonneg (sq_nonneg (k:ℝ)) he)
    have h4 : (k:ℝ)*eps ≤ (k:ℝ)^2*eps := by
      have h := mul_nonneg (by nlinarith : (0:ℝ)≤(k:ℝ)^2-(k:ℝ)) he
      nlinarith
    dsimp [z,gamma,roundGrowth]
    linarith
  have hzJ : z=J *ᵥ (c-b+L *ᵥ u) := by
    dsimp [z,E,d]
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.mulVec_add,← Matrix.mulVec_mulVec]
    abel
  have hMz : M *ᵥ z=c-b+L *ᵥ u := by
    rw [hzJ,Matrix.mulVec_mulVec,hMJ,Matrix.one_mulVec]
  let v := gamma⁻¹ • z
  have hvN : eNorm v ≤ 1 := by
    dsimp [v]
    rw [eNorm_smul,abs_of_pos (inv_pos.mpr hg)]
    calc gamma⁻¹*eNorm z ≤ gamma⁻¹*gamma := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hg.le)
      _ = 1 := inv_mul_cancel₀ hg.ne'
  have hv : v ⬝ᵥ v ≤ 1 := by
    rw [← eNorm_sq]
    have hn := eNorm_nonneg v
    nlinarith [mul_nonneg hn (by linarith : (0:ℝ)≤1-eNorm v)]
  refine ⟨v,hv,?_⟩
  change b+(roundGrowth k eps • M) *ᵥ v=c+L *ᵥ u
  change b+(gamma • M) *ᵥ (gamma⁻¹ • z)=c+L *ᵥ u
  rw [Matrix.smul_mulVec,Matrix.mulVec_smul,smul_smul,mul_inv_cancel₀ hg.ne',one_smul,hMz]
  abel

/-- A left-inverse certificate for L turns a near-identity bound on K*M
into a relative determinant bound without computing a determinant in code. -/
theorem relative_round_det {k : ℕ} (L M K : Matrix (Fin k) (Fin k) ℝ)
    (eps : ℝ) (he : 0 ≤ eps) (hKL : K*L=1)
    (hrel : ∀ i j,|(K*M-1) i j|≤eps) :
    |M.det| ≤ (1+(k:ℝ)*eps)^k*|L.det| := by
  have hdet : K.det*L.det=1 := by rw [← Matrix.det_mul,hKL,Matrix.det_one]
  have heq : M.det=(K*M).det*L.det := by
    rw [Matrix.det_mul]
    linear_combination -M.det*hdet
  rw [heq,abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_det_near_one (K*M) eps he hrel) (abs_nonneg _)

/-- Volume overhead for the enlarged rounded factor. -/
theorem relative_round_volume {k : ℕ} (c b : Fin k → ℝ)
    (L M K : Matrix (Fin k) (Fin k) ℝ) (eps : ℝ) (he : 0 ≤ eps)
    (hKL : K*L=1) (hrel : ∀ i j,|(K*M-1) i j|≤eps) :
    volume (ell b (roundGrowth k eps • M)) ≤
      ENNReal.ofReal ((roundGrowth k eps*(1+(k:ℝ)*eps))^k)*volume (ell c L) := by
  have hg := roundGrowth_pos k eps he
  have hd := relative_round_det L M K eps he hKL hrel
  have hds : |(roundGrowth k eps • M).det| ≤
      (roundGrowth k eps*(1+(k:ℝ)*eps))^k*|L.det| := by
    rw [Matrix.det_smul,Fintype.card_fin,abs_mul,abs_of_nonneg (pow_nonneg hg.le k)]
    have h := mul_le_mul_of_nonneg_left hd (pow_nonneg hg.le k)
    simpa only [mul_pow,mul_assoc] using h
  rw [volume_ell,volume_ell]
  calc ENNReal.ofReal |(roundGrowth k eps • M).det| *volume (unitBall k)
      ≤ ENNReal.ofReal ((roundGrowth k eps*(1+(k:ℝ)*eps))^k*|L.det|)*volume (unitBall k) :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hds) zero_le
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; ring

/-- The explicit relative tolerance leaves half the old volume decrease
available for rounding. -/
theorem round_volume_budget (k : ℕ) (hk : 1 ≤ k) (eps : ℝ) (he : 0 ≤ eps)
    (hbudget : 32*(k:ℝ)^3*((k:ℝ)+1)*eps ≤ 1) :
    (roundGrowth k eps*(1+(k:ℝ)*eps))^k ≤ Real.exp (1/(8*((k:ℝ)+1))) := by
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk
  have h1 : roundGrowth k eps ≤ Real.exp (2*(k:ℝ)^2*eps) := by
    dsimp [roundGrowth]
    linarith [Real.add_one_le_exp (2*(k:ℝ)^2*eps)]
  have h2 : 1+(k:ℝ)*eps ≤ Real.exp ((k:ℝ)*eps) := by
    linarith [Real.add_one_le_exp ((k:ℝ)*eps)]
  have hm := mul_le_mul h1 h2 (by positivity : (0:ℝ)≤1+(k:ℝ)*eps)
    (Real.exp_pos _).le
  rw [← Real.exp_add] at hm
  have hp := pow_le_pow_left₀ (by dsimp [roundGrowth]; positivity) hm k
  rw [← Real.exp_nat_mul] at hp
  have hk23 : (k:ℝ)^2 ≤ (k:ℝ)^3 := by
    nlinarith [mul_nonneg (sq_nonneg (k:ℝ)) (by linarith : (0:ℝ)≤(k:ℝ)-1)]
  have h3 : (k:ℝ)*(2*(k:ℝ)^2*eps+(k:ℝ)*eps) ≤ 3*(k:ℝ)^3*eps := by
    have h := mul_le_mul_of_nonneg_right hk23 he
    nlinarith
  have h4 : 3*(k:ℝ)^3*eps ≤ 1/(8*((k:ℝ)+1)) := by
    rw [le_div_iff₀ (by positivity)]
    have hpos : 0 ≤ ((k:ℝ)+1)*((k:ℝ)^3*eps) := by positivity
    nlinarith
  exact hp.trans (Real.exp_le_exp.mpr (h3.trans h4))

end PNPMission.Ellipsoid


