-- Prove2me | Definitions.hex_4b.hex_f8.Def_PNPMission_SDP_EllipsoidPrecision
-- name    : PNPMission_SDP_EllipsoidPrecision
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:24:24.710433+00:00
-- url     : https://prove2.me/theorems/4bf821ef-6da8-5421-a5cc-723432ef61f0
-- title:
--   SDP solver work: Ellipsoid Precision
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/EllipsoidPrecision.lean`).
--
--   Guaranteed per-state precision from the current rational inverse.
--   This is not a uniform iteration bit bound or a TM2 runtime theorem.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/EllipsoidPrecision.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/- Guaranteed per-state precision from the current rational inverse.
This is not a uniform iteration bit bound or a TM2 runtime theorem. -/
import Definitions.hex_2f.hex_76.Def_PNPMission_SDP_EllipsoidAutoRounding
import Definitions.hex_a9.hex_aa.Def_PNPMission_SDP_RationalMatrixMass

open Matrix MeasureTheory PNPMission.RationalMatrixMass
namespace PNPMission.Ellipsoid

theorem roundTolerance_pos_le_one (k : ℕ) (hk : 2 ≤ k) :
    0 < roundTolerance k ∧ roundTolerance k ≤ 1 := by
  have hk1 : (1:ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hp : (1:ℚ) ≤ (k:ℚ)^3 := one_le_pow₀ hk1
  have hd : (0:ℚ) < 32*(k:ℚ)^3*((k:ℚ)+1) := by positivity
  unfold roundTolerance
  refine ⟨by positivity,(div_le_one hd).mpr ?_⟩
  nlinarith

/-- Common mass-error budget implies every check of the real executable
rounding certificate. The rounded inverse exists by rational perturbation. -/
theorem roundCertificate_of_mass {k : ℕ} (hk : 2 ≤ k) (D : ℕ) (hD : 0 < D)
    (c : Fin k → ℚ) (L K : Matrix (Fin k) (Fin k) ℚ) (B d : ℚ)
    (hKL : K*L=1) (hKB : mMass K ≤ B) (hd : 0 ≤ d)
    (hE : mMass (PNPMission.RationalGrid.roundMatrix D L-L) ≤ d)
    (hc : vMass (c-roundCenter D c) ≤ d) (hbudget : 4*B*d ≤ roundTolerance k) :
    ∃ J,RoundCertificate D c L J K := by
  let M := PNPMission.RationalGrid.roundMatrix D L
  have hB : 0 ≤ B := (mMass_nonneg K).trans hKB
  have heps := (roundTolerance_pos_le_one k hk).2
  have hprod : mMass K*mMass (M-L) ≤ B*d :=
    mul_le_mul hKB hE (mMass_nonneg _) hB
  have hsmall : mMass K*mMass (M-L) ≤ 1/2 := by nlinarith
  obtain ⟨J,hJ⟩ := PNPMission.RationalGaussJordan.inverse_complete M (perturb_isUnit L M K hKL hsmall)
  obtain ⟨hMJ,hJM⟩ := PNPMission.RationalGaussJordan.inverse_some M J hJ
  have hJB : mMass J ≤ 2*B :=
    (inverse_perturb_mass L M K J hKL hJM (by simpa only [mul_comm] using hsmall)).trans (by linarith)
  have hJE : mMass (J*(L-M)) ≤ 2*B*d := by
    calc mMass (J*(L-M)) ≤ mMass J*mMass (L-M) := mMass_mul _ _
      _ ≤ (2*B)*d := mul_le_mul hJB (by simpa only [mMass_sub_comm] using hE) (mMass_nonneg _) (by positivity)
  have hJc : vMass (J *ᵥ (c-roundCenter D c)) ≤ 2*B*d :=
    (vMass_mulVec J _).trans (mul_le_mul hJB hc (vMass_nonneg _) (by positivity))
  have hKE : mMass (K*(M-L)) ≤ B*d := (mMass_mul K (M-L)).trans hprod
  refine ⟨J,hk,hD,hMJ,hKL,?_,?_,?_⟩
  · intro i j
    have he : J*L-1=J*(L-M) := by rw [Matrix.mul_sub,hJM]
    rw [he]
    exact (entry_le_mMass _ i j).trans (hJE.trans (by nlinarith))
  · intro i
    exact (entry_le_vMass _ i).trans (hJc.trans (by nlinarith))
  · intro i j
    have he : K*M-1=K*(M-L) := by rw [Matrix.mul_sub,hKL]
    rw [he]
    exact (entry_le_mMass _ i j).trans (hKE.trans (by nlinarith))

/-- Grid selection is executable; it depends on the computed current inverse,
not on an assumed acceptance result or a supplied precision certificate. -/
def precisionGrid {k : ℕ} (K : Matrix (Fin k) (Fin k) ℚ) : ℕ :=
  Nat.ceil (4*(k:ℚ)^2*(1+mMass K)/roundTolerance k)+1

theorem precisionGrid_pos {k : ℕ} (K : Matrix (Fin k) (Fin k) ℚ) : 0 < precisionGrid K := by
  unfold precisionGrid
  omega

theorem precisionGrid_budget {k : ℕ} (hk : 2 ≤ k) (K : Matrix (Fin k) (Fin k) ℚ) :
    4*(1+mMass K)*((k:ℚ)^2/(precisionGrid K:ℚ)) ≤ roundTolerance k := by
  have he := (roundTolerance_pos_le_one k hk).1
  have hD : (0:ℚ) < precisionGrid K := by exact_mod_cast precisionGrid_pos K
  have hc := Nat.le_ceil (4*(k:ℚ)^2*(1+mMass K)/roundTolerance k)
  have hh : 4*(k:ℚ)^2*(1+mMass K)/roundTolerance k ≤ (precisionGrid K:ℚ) := by
    unfold precisionGrid
    push_cast
    linarith
  have hm := (div_le_iff₀ he).mp hh
  rw [← mul_div_assoc,div_le_iff₀ hD]
  nlinarith

theorem precisionGrid_upper {k : ℕ} (hk : 2 ≤ k) (K : Matrix (Fin k) (Fin k) ℚ) :
    (precisionGrid K:ℚ) < 4*(k:ℚ)^2*(1+mMass K)/roundTolerance k+2 := by
  have he := (roundTolerance_pos_le_one k hk).1
  have hm := mMass_nonneg K
  have hh := Nat.ceil_lt_add_one (show (0:ℚ) ≤ 4*(k:ℚ)^2*(1+mMass K)/roundTolerance k by positivity)
  unfold precisionGrid
  push_cast
  linarith

theorem precisionGrid_certificate {k : ℕ} (hk : 2 ≤ k) (c : Fin k → ℚ)
    (L K : Matrix (Fin k) (Fin k) ℚ) (hKL : K*L=1) :
    ∃ J,RoundCertificate (precisionGrid K) c L J K := by
  let D := precisionGrid K
  have hD : 0 < D := precisionGrid_pos K
  have hDQ : (0:ℚ) < D := by exact_mod_cast hD
  have hkQ : (1:ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  apply roundCertificate_of_mass hk D hD c L K (1+mMass K) ((k:ℚ)^2/D) hKL (by linarith) (by positivity)
  · have h := mMass_entry_bound (PNPMission.RationalGrid.roundMatrix D L-L) (1/(D:ℚ))
      (fun i j => PNPMission.RationalGrid.round_abs_error D hD (L i j))
    simpa only [mul_one_div] using h
  · have h := vMass_entry_bound (c-roundCenter D c) (1/(D:ℚ)) (by
      intro i
      simpa only [Pi.sub_apply,roundCenter,abs_sub_comm] using
        PNPMission.RationalGrid.round_abs_error D hD (c i))
    have hh : (k:ℚ)/(D:ℚ) ≤ (k:ℚ)^2/(D:ℚ) := div_le_div_of_nonneg_right (by nlinarith) hDQ.le
    have hv : vMass (c-roundCenter D c) ≤ (k:ℚ)/(D:ℚ) := by simpa only [mul_one_div] using h
    exact hv.trans hh
  · exact precisionGrid_budget hk K

theorem autoRoundState_precisionGrid {k : ℕ} (hk : 2 ≤ k) (c : Fin k → ℚ)
    (L K : Matrix (Fin k) (Fin k) ℚ) (hKL : K*L=1) :
    autoRoundState (precisionGrid K) c L=some (roundCenter (precisionGrid K) c,
      roundGrowthQ k • PNPMission.RationalGrid.roundMatrix (precisionGrid K) L) := by
  obtain ⟨J,hJ⟩ := precisionGrid_certificate hk c L K hKL
  apply (autoRoundState_eq_some_iff _ _ _ _ _).mpr
  exact ⟨J,K,by simp only [roundState,if_pos hJ]⟩

/-- Total successful rounding for nonsingular states of dimension at least 2.
The chosen denominator is included in the result for verification. -/
def precisionRoundState {k : ℕ} (c : Fin k → ℚ) (L : Matrix (Fin k) (Fin k) ℚ) :
    Option (ℕ × ((Fin k → ℚ) × Matrix (Fin k) (Fin k) ℚ)) :=
  if 2 ≤ k then
    match PNPMission.RationalGaussJordan.inverse L with
    | none => none
    | some K =>
      let D := precisionGrid K
      match autoRoundState D c L with
      | none => none
      | some s => some (D,s)
  else none

theorem precisionRoundState_complete {k : ℕ} (hk : 2 ≤ k) (c : Fin k → ℚ)
    (L : Matrix (Fin k) (Fin k) ℚ) (hL : IsUnit L) :
    ∃ D b N,precisionRoundState c L=some (D,(b,N)) := by
  obtain ⟨K,hK⟩ := PNPMission.RationalGaussJordan.inverse_complete L hL
  have ha := autoRoundState_precisionGrid hk c L K (PNPMission.RationalGaussJordan.inverse_some L K hK).2
  refine ⟨precisionGrid K,roundCenter (precisionGrid K) c,
    roundGrowthQ k • PNPMission.RationalGrid.roundMatrix (precisionGrid K) L,?_⟩
  simp only [precisionRoundState,if_pos hk,hK,ha]

theorem precisionRoundState_some {k : ℕ} (c b : Fin k → ℚ)
    (L N : Matrix (Fin k) (Fin k) ℚ) (D : ℕ) (h : precisionRoundState c L=some (D,(b,N))) :
    0 < D ∧ autoRoundState D c L=some (b,N) := by
  unfold precisionRoundState at h
  split_ifs at h with hk
  cases hK : PNPMission.RationalGaussJordan.inverse L with
  | none => simp [hK] at h
  | some K =>
    simp only [hK] at h
    cases ha : autoRoundState (precisionGrid K) c L with
    | none => simp [ha] at h
    | some s =>
      simp only [ha,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨hD,hs⟩ := h
      subst D
      subst s
      exact ⟨precisionGrid_pos K,ha⟩

theorem precisionRoundState_contains {k : ℕ} (c b : Fin k → ℚ)
    (L N : Matrix (Fin k) (Fin k) ℚ) (D : ℕ) (h : precisionRoundState c L=some (D,(b,N))) :
    ell (castVector c) (castMatrix L) ⊆ ell (castVector b) (castMatrix N) :=
  autoRoundState_contains D c b L N (precisionRoundState_some c b L N D h).2

theorem precisionRoundState_volume {k : ℕ} (c b : Fin k → ℚ)
    (L N : Matrix (Fin k) (Fin k) ℚ) (D : ℕ) (h : precisionRoundState c L=some (D,(b,N))) :
    volume (ell (castVector b) (castMatrix N)) ≤
      ENNReal.ofReal (Real.exp (1/(8*((k:ℝ)+1))))*volume (ell (castVector c) (castMatrix L)) :=
  autoRoundState_volume D c b L N (precisionRoundState_some c b L N D h).2

theorem precisionRoundState_isUnit {k : ℕ} (c b : Fin k → ℚ)
    (L N : Matrix (Fin k) (Fin k) ℚ) (D : ℕ) (h : precisionRoundState c L=some (D,(b,N))) :
    IsUnit N := by
  obtain ⟨J,K,_,_,hr⟩ := autoRoundState_some D c b L N (precisionRoundState_some c b L N D h).2
  obtain ⟨hc,_,hN⟩ := roundState_some D c b L J K N hr
  have he := (roundTolerance_pos_le_one k hc.1).1
  have hg : roundGrowthQ k ≠ 0 := by
    have hp : 0 < roundGrowthQ k := by unfold roundGrowthQ; positivity
    exact hp.ne'
  rw [hN]
  apply isUnit_iff_exists_inv.mpr
  refine ⟨(roundGrowthQ k)⁻¹ • J,?_⟩
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hc.2.2.1,mul_inv_cancel₀ hg,one_smul]

/-- Nonsingularity of the existing actual rational cut transition, transported
from its already proved positive determinant. Determinants occur only in proofs. -/
theorem rationalNext_isUnit {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℚ)
    (L : Matrix (Fin k) (Fin k) ℚ) (hL : IsUnit L) (hg : a ᵥ* L ≠ 0) :
    IsUnit (rationalNextMatrix a L) := by
  have hp := rationalStep_det_pos hk (a ᵥ* L) hg
  rw [← Rat.cast_det] at hp
  have hq : 0 < (rationalStepMatrix (a ᵥ* L)).det := by exact_mod_cast hp
  have hu : IsUnit (rationalStepMatrix (a ᵥ* L)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hq.ne')
  exact hL.mul hu

def precisionRoundAfterStep {k : ℕ} (c a : Fin k → ℚ)
    (L : Matrix (Fin k) (Fin k) ℚ) :=
  precisionRoundState (rationalNextCenter c a L) (rationalNextMatrix a L)

theorem precisionRoundAfterStep_complete {k : ℕ} (hk : 2 ≤ k) (c a : Fin k → ℚ)
    (L : Matrix (Fin k) (Fin k) ℚ) (hL : IsUnit L) (hg : a ᵥ* L ≠ 0) :
    ∃ D b N,precisionRoundAfterStep c a L=some (D,(b,N)) :=
  precisionRoundState_complete hk _ _ (rationalNext_isUnit hk a L hL hg)

theorem precisionRoundAfterStep_contains {k : ℕ} (hk : 2 ≤ k) (c a b : Fin k → ℚ)
    (L N : Matrix (Fin k) (Fin k) ℚ) (D : ℕ) (hg : a ᵥ* L ≠ 0)
    (h : precisionRoundAfterStep c a L=some (D,(b,N))) :
    ell (castVector c) (castMatrix L) ∩ {x | castVector a ⬝ᵥ (x-castVector c) ≤ 0} ⊆
      ell (castVector b) (castMatrix N) :=
  (rationalNext_contains hk c a L hg).trans (precisionRoundState_contains _ b _ N D h)

theorem precisionRoundAfterStep_volume {k : ℕ} (hk : 2 ≤ k) (c a b : Fin k → ℚ)
    (L N : Matrix (Fin k) (Fin k) ℚ) (D : ℕ) (hg : a ᵥ* L ≠ 0)
    (h : precisionRoundAfterStep c a L=some (D,(b,N))) :
    volume (ell (castVector b) (castMatrix N)) ≤
      ENNReal.ofReal (Real.exp (-1/(8*((k:ℝ)+1))))*volume (ell (castVector c) (castMatrix L)) :=
  autoRoundAfterStep_volume hk D c a b L N hg (precisionRoundState_some _ b _ N D h).2

end PNPMission.Ellipsoid


