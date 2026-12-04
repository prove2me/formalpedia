-- Prove2me | Definitions.hex_2f.hex_76.Def_PNPMission_SDP_EllipsoidAutoRounding
-- name    : PNPMission_SDP_EllipsoidAutoRounding
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:22:29.579054+00:00
-- url     : https://prove2.me/theorems/2f761436-24ed-528b-944c-c67c200d88eb
-- title:
--   SDP solver work: Ellipsoid Auto Rounding
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/EllipsoidAutoRounding.lean`).
--
--   Automatic inverse-certificate construction for the existing rounding checker.
--   Every success has the same proved geometry as the certificate-input interface.
--   A uniform acceptance/precision theorem and a bit-level runtime theorem remain open.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/EllipsoidAutoRounding.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/- Automatic inverse-certificate construction for the existing rounding checker.
Every success has the same proved geometry as the certificate-input interface.
A uniform acceptance/precision theorem and a bit-level runtime theorem remain open. -/
import Definitions.hex_12.hex_3b.Def_PNPMission_SDP_RationalGaussJordanComplete
import Definitions.hex_9b.hex_82.Def_PNPMission_SDP_EllipsoidStateRounding

open Matrix MeasureTheory
namespace PNPMission.Ellipsoid

/-- Store the returned state as data before it is used by another cut. -/
structure RoundedStateData (k : ℕ) where
  centerData : Vector ℚ k
  factorData : Vector (Vector ℚ k) k

@[noinline] def storeRoundedState {k : ℕ} (b : Fin k → ℚ)
    (N : Matrix (Fin k) (Fin k) ℚ) : RoundedStateData k :=
  ⟨Vector.ofFn b,PNPMission.RationalPsd.materialize N⟩

@[noinline] def readRoundedState {k : ℕ} (s : RoundedStateData k) :
    (Fin k → ℚ) × Matrix (Fin k) (Fin k) ℚ :=
  (fun i => s.centerData[i.val],PNPMission.RationalPsd.matrixOfRows s.factorData)

@[simp] theorem read_storeRoundedState {k : ℕ} (b : Fin k → ℚ)
    (N : Matrix (Fin k) (Fin k) ℚ) : readRoundedState (storeRoundedState b N)=(b,N) := by
  apply Prod.ext
  · funext i
    simp [readRoundedState,storeRoundedState]
  · exact PNPMission.RationalPsd.matrixOfRows_materialize N

def materializeRoundResult {k : ℕ}
    (r : Option ((Fin k → ℚ) × Matrix (Fin k) (Fin k) ℚ)) :=
  match r with
  | none => none
  | some (b,N) =>
    let data := storeRoundedState b N
    some (readRoundedState data)

@[simp] theorem materializeRoundResult_eq {k : ℕ}
    (r : Option ((Fin k → ℚ) × Matrix (Fin k) (Fin k) ℚ)) : materializeRoundResult r=r := by
  cases r with
  | none => rfl
  | some s => rcases s with ⟨b,N⟩; simp [materializeRoundResult]

/-- Generate both inverses with pivoted rational row elimination. Failure is
not an infeasibility verdict and is never passed to the SDP level decision. -/
def autoRoundState {k : ℕ} (D : ℕ) (c : Fin k → ℚ)
    (L : Matrix (Fin k) (Fin k) ℚ) :
    Option ((Fin k → ℚ) × Matrix (Fin k) (Fin k) ℚ) :=
  match PNPMission.RationalGaussJordan.inverse L with
  | none => none
  | some K =>
    match PNPMission.RationalGaussJordan.inverse (PNPMission.RationalGrid.roundMatrix D L) with
    | none => none
    | some J => materializeRoundResult (roundState D c L J K)

theorem autoRoundState_some {k : ℕ} (D : ℕ) (c b : Fin k → ℚ)
    (L N : Matrix (Fin k) (Fin k) ℚ) (h : autoRoundState D c L=some (b,N)) :
    ∃ J K, PNPMission.RationalGaussJordan.inverse (PNPMission.RationalGrid.roundMatrix D L)=some J ∧
      PNPMission.RationalGaussJordan.inverse L=some K ∧ roundState D c L J K=some (b,N) := by
  unfold autoRoundState at h
  simp only [materializeRoundResult_eq] at h
  cases hK : PNPMission.RationalGaussJordan.inverse L with
  | none => simp [hK] at h
  | some K =>
    cases hJ : PNPMission.RationalGaussJordan.inverse (PNPMission.RationalGrid.roundMatrix D L) with
    | none => simp [hK,hJ] at h
    | some J => exact ⟨J,K,rfl,rfl,by simpa [hK,hJ] using h⟩

/-- Automatic generation loses no successful result of the explicit
certificate interface. Both inverse computations are complete. -/
theorem autoRoundState_eq_some_iff {k : ℕ} (D : ℕ) (c b : Fin k → ℚ)
    (L N : Matrix (Fin k) (Fin k) ℚ) :
    autoRoundState D c L=some (b,N) ↔ ∃ J K,roundState D c L J K=some (b,N) := by
  constructor
  · intro h
    obtain ⟨J,K,_,_,hr⟩ := autoRoundState_some D c b L N h
    exact ⟨J,K,hr⟩
  · rintro ⟨J,K,hr⟩
    have hc := (roundState_some D c b L J K N hr).1
    have hMJ := hc.2.2.1
    have hKL := hc.2.2.2.1
    have hJ : PNPMission.RationalGaussJordan.inverse (PNPMission.RationalGrid.roundMatrix D L)=some J :=
      (PNPMission.RationalGaussJordan.inverse_eq_some_iff _ _).mpr ⟨hMJ,mul_eq_one_comm.mp hMJ⟩
    have hK : PNPMission.RationalGaussJordan.inverse L=some K :=
      (PNPMission.RationalGaussJordan.inverse_eq_some_iff _ _).mpr ⟨mul_eq_one_comm.mp hKL,hKL⟩
    simpa only [autoRoundState,hK,hJ,materializeRoundResult_eq] using hr

theorem autoRoundState_inverse_certificates {k : ℕ} (D : ℕ) (c b : Fin k → ℚ)
    (L N : Matrix (Fin k) (Fin k) ℚ) (h : autoRoundState D c L=some (b,N)) :
    ∃ J K, PNPMission.RationalGrid.roundMatrix D L*J=1 ∧ K*L=1 ∧
      RoundCertificate D c L J K ∧ roundState D c L J K=some (b,N) := by
  obtain ⟨J,K,hJ,hK,hr⟩ := autoRoundState_some D c b L N h
  exact ⟨J,K,(PNPMission.RationalGaussJordan.inverse_some _ _ hJ).1,
    (PNPMission.RationalGaussJordan.inverse_some _ _ hK).2,
    (roundState_some D c b L J K N hr).1,hr⟩

theorem autoRoundState_contains {k : ℕ} (D : ℕ) (c b : Fin k → ℚ)
    (L N : Matrix (Fin k) (Fin k) ℚ) (h : autoRoundState D c L=some (b,N)) :
    ell (castVector c) (castMatrix L) ⊆ ell (castVector b) (castMatrix N) := by
  obtain ⟨J,K,_,_,hr⟩ := autoRoundState_some D c b L N h
  exact roundState_contains D c b L J K N hr

theorem autoRoundState_volume {k : ℕ} (D : ℕ) (c b : Fin k → ℚ)
    (L N : Matrix (Fin k) (Fin k) ℚ) (h : autoRoundState D c L=some (b,N)) :
    volume (ell (castVector b) (castMatrix N)) ≤
      ENNReal.ofReal (Real.exp (1/(8*((k:ℝ)+1))))*volume (ell (castVector c) (castMatrix L)) := by
  obtain ⟨J,K,_,_,hr⟩ := autoRoundState_some D c b L N h
  exact roundState_volume D c b L J K N hr

def autoRoundAfterStep {k : ℕ} (D : ℕ) (c a : Fin k → ℚ)
    (L : Matrix (Fin k) (Fin k) ℚ) :=
  autoRoundState D (rationalNextCenter c a L) (rationalNextMatrix a L)

theorem autoRoundAfterStep_contains {k : ℕ} (hk : 2 ≤ k) (D : ℕ) (c a b : Fin k → ℚ)
    (L N : Matrix (Fin k) (Fin k) ℚ) (hg : a ᵥ* L ≠ 0)
    (h : autoRoundAfterStep D c a L=some (b,N)) :
    ell (castVector c) (castMatrix L) ∩ {x | castVector a ⬝ᵥ (x-castVector c) ≤ 0} ⊆
      ell (castVector b) (castMatrix N) :=
  (rationalNext_contains hk c a L hg).trans (autoRoundState_contains D _ b _ N h)

theorem autoRoundAfterStep_volume {k : ℕ} (hk : 2 ≤ k) (D : ℕ) (c a b : Fin k → ℚ)
    (L N : Matrix (Fin k) (Fin k) ℚ) (hg : a ᵥ* L ≠ 0)
    (h : autoRoundAfterStep D c a L=some (b,N)) :
    volume (ell (castVector b) (castMatrix N)) ≤
      ENNReal.ofReal (Real.exp (-1/(8*((k:ℝ)+1))))*volume (ell (castVector c) (castMatrix L)) := by
  obtain ⟨J,K,_,_,hr⟩ := autoRoundState_some D _ b _ N h
  exact roundAfterStep_volume hk D c a b L J K N hg hr

end PNPMission.Ellipsoid


