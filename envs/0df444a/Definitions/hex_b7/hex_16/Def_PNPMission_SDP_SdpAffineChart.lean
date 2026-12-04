-- Prove2me | Definitions.hex_b7.hex_16.Def_PNPMission_SDP_SdpAffineChart
-- name    : PNPMission_SDP_SdpAffineChart
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:20:23.900535+00:00
-- url     : https://prove2.me/theorems/b716a2dd-877e-5dea-8411-114218a2a005
-- title:
--   SDP solver work: Sdp Affine Chart
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/SdpAffineChart.lean`).
--
--   Affine coordinates impose exact symmetry and unit diagonal before any
--   optimizer query. Separation cuts are pulled back to the parameter matrix.
--   This module makes no convergence or polynomial-time optimizer claim.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/SdpAffineChart.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/- Affine coordinates impose exact symmetry and unit diagonal before any
optimizer query. Separation cuts are pulled back to the parameter matrix.
This module makes no convergence or polynomial-time optimizer claim. -/
import Definitions.hex_38.hex_5c.Def_PNPMission_SDP_MissionSdpCuts

namespace PNPMission.RationalPsd

def zeroDiag {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => if i=j then 0 else C i j

/-- Affine chart for all symmetric rational matrices with unit diagonal. -/
def chart {n : ℕ} (U : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => if i=j then 1 else (U i j+U j i)/2

theorem chart_diagonal {n : ℕ} (U : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) :
    chart U i i=1 := by simp [chart]

theorem chart_symmetric {n : ℕ} (U : Matrix (Fin n) (Fin n) ℚ) :
    ∀ i j, chart U i j=chart U j i := by
  intro i j
  by_cases h : i=j
  · subst j; rfl
  · simp [chart,h,Ne.symm h,add_comm]

theorem chart_retract {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (hs : ∀ i j, G i j=G j i) (hd : ∀ i, G i i=1) : chart G=G := by
  ext i j
  by_cases h : i=j
  · subst j; simp [chart,hd]
  · simp [chart,h,hs j i]

theorem chart_zero {n : ℕ} : chart (0 : Matrix (Fin n) (Fin n) ℚ)=1 := by
  ext i j
  by_cases h : i=j <;> simp [chart,Matrix.one_apply,h]

/-- Explicit coefficient pullback of an affine cut through the chart. -/
def chartCut {n : ℕ} (H : AffineCut n) : AffineCut n :=
  ⟨(fun i j => (zeroDiag H.coeff i j+zeroDiag H.coeff j i)/2),H.bias+∑ i,H.coeff i i⟩

theorem chartCut_eval {n : ℕ} (H : AffineCut n) (U : Matrix (Fin n) (Fin n) ℚ) :
    (chartCut H).eval U=H.eval (chart U) := by
  have hc (i j : Fin n) : H.coeff i j*chart U i j =
      (if i=j then H.coeff i j else 0)+
      (1/2:ℚ)*zeroDiag H.coeff i j*U i j+
      (1/2:ℚ)*zeroDiag H.coeff i j*U j i := by
    by_cases h : i=j
    · subst j; simp [chart,zeroDiag]
    · simp [chart,zeroDiag,h]
      ring
  have hd : (∑ i : Fin n, ∑ j : Fin n, if i=j then H.coeff i j else 0)=∑ i,H.coeff i i := by
    simp
  have hs : (∑ i : Fin n, ∑ j : Fin n,(1/2:ℚ)*zeroDiag H.coeff i j*U j i)=
      ∑ i : Fin n, ∑ j : Fin n,(1/2:ℚ)*zeroDiag H.coeff j i*U i j := by
    rw [Finset.sum_comm]
  have hr : (∑ i : Fin n, ∑ j : Fin n,(chartCut H).coeff i j*U i j)=
      (∑ i : Fin n, ∑ j : Fin n,(1/2:ℚ)*zeroDiag H.coeff i j*U i j)+
      ∑ i : Fin n, ∑ j : Fin n,(1/2:ℚ)*zeroDiag H.coeff j i*U i j := by
    have he (i j : Fin n) : (chartCut H).coeff i j*U i j =
        (1/2:ℚ)*zeroDiag H.coeff i j*U i j+(1/2:ℚ)*zeroDiag H.coeff j i*U i j := by
      dsimp [chartCut]
      ring
    simp_rw [he,Finset.sum_add_distrib]
  unfold AffineCut.eval
  rw [hr]
  simp_rw [hc,Finset.sum_add_distrib]
  rw [hd,hs]
  dsimp [chartCut]
  ring

inductive ChartAnswer {n k : ℕ} (eps : ℚ) (cuts : Fin k → AffineCut n)
    (U : Matrix (Fin n) (Fin n) ℚ) where
  | accepted (proof : FeasibleSet eps cuts (chart U))
  | separated (cut : AffineCut n) (outside : cut.eval U<0)
      (inside : ∀ V, FeasibleSet eps cuts (chart V) → 0 ≤ cut.eval V)

/-- Exact separation for arbitrary parameter matrices. Symmetry and diagonal
constraints are handled by the chart, not supplied as a query premise. -/
def separateChart {n k : ℕ} (eps : ℚ) (cuts : Fin k → AffineCut n)
    (U : Matrix (Fin n) (Fin n) ℚ) : ChartAnswer eps cuts U :=
  match separate eps cuts (chart U) (chart_symmetric U) with
  | .accepted h => .accepted h
  | .separated H hn hv => .separated (chartCut H)
      (by rw [chartCut_eval]; exact hn)
      (by intro V hV; rw [chartCut_eval]; exact hv (chart V) hV)

def checkChart {n k : ℕ} (eps : ℚ) (cuts : Fin k → AffineCut n)
    (U : Matrix (Fin n) (Fin n) ℚ) : Bool :=
  match separateChart eps cuts U with
  | .accepted _ => true
  | .separated _ _ _ => false

theorem checkChart_iff {n k : ℕ} (eps : ℚ) (cuts : Fin k → AffineCut n)
    (U : Matrix (Fin n) (Fin n) ℚ) :
    checkChart eps cuts U=true ↔ FeasibleSet eps cuts (chart U) := by
  unfold checkChart
  cases separateChart eps cuts U with
  | accepted h => exact ⟨fun _ => h,fun _ => rfl⟩
  | separated H hn hv =>
      constructor
      · intro h; cases h
      · intro h
        have h' := hv U h
        linarith

end PNPMission.RationalPsd

namespace PNPMission.BHPZLink.SdpRepair
open PNP.Gadget RationalPsd

def checkChartLevel {m : ℕ} (Ψ : Fin m → Clause ℕ) (t : ℚ)
    (U : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) : Bool :=
  checkChart (1/100000) (levelCuts Ψ (1/100000) t) U

theorem checkChartLevel_iff {m : ℕ} (Ψ : Fin m → Clause ℕ) (t : ℚ)
    (U : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) :
    checkChartLevel Ψ t U=true ↔ weakCheck Ψ (chart U) (chart_symmetric U)=true ∧
      t ≤ sdpVal ((chart U).submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ := by
  simp only [checkChartLevel,checkChart_iff,levelFeasible_iff,
    missionFeasible_iff Ψ (chart U) (chart_symmetric U)]

end PNPMission.BHPZLink.SdpRepair


