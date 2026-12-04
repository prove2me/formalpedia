-- Prove2me | Definitions.hex_f9.hex_e0.Def_PNPMission_SDP_EllipsoidGlobalLevel
-- name    : PNPMission_SDP_EllipsoidGlobalLevel
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:27:49.940046+00:00
-- url     : https://prove2.me/theorems/f9e09426-012b-56dd-90fd-623847fce0d9
-- title:
--   SDP solver work: Ellipsoid Global Level
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/EllipsoidGlobalLevel.lean`).
--
--   A polynomial iteration bound for the actual rational mission-level search.
--   This is an iteration-count theorem, not a bit-complexity or TM2-runtime claim.
--   Failure gives a certified approximate global upper bound.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/EllipsoidGlobalLevel.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/-
A polynomial iteration bound for the actual rational mission-level search.
This is an iteration-count theorem, not a bit-complexity or TM2-runtime claim.
Failure gives a certified approximate global upper bound.
-/
import Definitions.hex_fc.hex_9e.Def_PNPMission_SDP_EllipsoidSearchBox

open Matrix MeasureTheory PNP.Gadget PNP.Semantics PNPMission.RationalPsd
open PNPMission.Ellipsoid

namespace PNPMission.BHPZLink.SdpRepair

def levelEta (m : ℕ) : ℚ := (m:ℚ)/800000
def levelLam : ℚ := 1/1600000
def levelRadius (m : ℕ) : ℚ := levelLam/(3*(m:ℚ)+3)
def levelOuter (m : ℕ) : ℚ := 6*(m:ℚ)+6

/-- Polynomial number of rational ellipsoid iterations, including the final
acceptance query. This does not bound the bit size of those iterations. -/
def levelFuel (m : ℕ) : ℕ :=
  let k := 3*m*(3*m)
  4*(k+1)*k*(25+2*m)+1

theorem levelRadius_pos (m : ℕ) : 0 < levelRadius m := by
  unfold levelRadius levelLam
  positivity

theorem level_budget (m : ℕ) (t : ℚ) (ht : t ≤ (1+1/400000:ℚ)*(m:ℚ)) :
    levelLam*(t+levelEta m+3/400000*(m:ℚ)) ≤ levelEta m := by
  dsimp [levelLam,levelEta]
  have hm : (0:ℚ) ≤ m := Nat.cast_nonneg _
  linarith

/-- Passing to the canonical chart representative removes the unused,
unbounded skew and diagonal parameters before enclosing the level box. -/
theorem canonical_level_box_bound {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (U : Matrix (Fin (3*m)) (Fin (3*m)) ℚ)
    (hU : weakCheck Ψ (chart U) (chart_symmetric U) = true)
    (i : Fin (3*m*(3*m))) :
    |(((1-levelLam)*flat (chart U) i : ℚ):ℝ)| + (levelRadius m : ℝ) ≤ 2 := by
  have hb : |flat (chart U) i| ≤ 1+1/100000 :=
    chart_weakCheck_bound Ψ U hU (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  have hbR : ((|flat (chart U) i| : ℚ):ℝ) ≤ ((1+1/100000:ℚ):ℝ) := Rat.cast_le.mpr hb
  norm_num only [Rat.cast_abs,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at hbR
  have hrQ : levelRadius m ≤ 1/2 := by
    unfold levelRadius
    rw [div_le_iff₀ (by positivity : (0:ℚ)<3*(m:ℚ)+3)]
    dsimp [levelLam]
    have hm : (0:ℚ) ≤ m := Nat.cast_nonneg _
    linarith
  have hr : (levelRadius m : ℝ) ≤ ((1/2:ℚ):ℝ) := Rat.cast_le.mpr hrQ
  norm_num at hr
  norm_num [Rat.cast_mul, Rat.cast_sub, levelLam, abs_mul]
  nlinarith [abs_nonneg (((flat (chart U) i : ℚ):ℝ))]

theorem level_outer_enclosure (m : ℕ) :
    ((3*m*(3*m) : ℕ):ℝ)*(2:ℝ)^2 ≤ (levelOuter m : ℝ)^2 := by
  simp only [Nat.cast_mul, Nat.cast_ofNat, levelOuter, Rat.cast_add, Rat.cast_mul,
    Rat.cast_natCast, Rat.cast_ofNat]
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg _
  nlinarith

/-- A simple logarithmic estimate, using 28800000 < 2^25. -/
theorem level_log_bound (m : ℕ) :
    Real.log ((levelOuter m : ℝ)/(levelRadius m : ℝ)) ≤ 25+2*(m:ℝ) := by
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hp : (0:ℝ) < (m:ℝ)+1 := by positivity
  have hr : (levelOuter m : ℝ)/(levelRadius m : ℝ) =
      28800000*((m:ℝ)+1)^2 := by
    simp [levelOuter,levelRadius,levelLam]
    field_simp
    ring
  have hc : Real.log (28800000:ℝ) ≤ 25 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<28800000)
      (by norm_num : (28800000:ℝ) ≤ (2:ℝ)^25)
    rw [Real.log_pow] at h
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h h2
    linarith
  rw [hr, Real.log_mul (by norm_num) (pow_ne_zero _ hp.ne'), Real.log_pow]
  have h := Real.log_le_sub_one_of_pos hp
  norm_num only [Nat.cast_ofNat]
  linarith

theorem levelFuel_sufficient (m : ℕ) :
    4*((((3*m*(3*m):ℕ):ℝ))+1)*
      ((((3*m*(3*m):ℕ):ℝ))*Real.log ((levelOuter m : ℝ)/(levelRadius m : ℝ))) < levelFuel m := by
  have hl := level_log_bound m
  have hmul := mul_le_mul_of_nonneg_left hl
    (by positivity : (0:ℝ) ≤ 4*((((3*m*(3*m):ℕ):ℝ))+1)*(((3*m*(3*m):ℕ):ℝ)))
  dsimp [levelFuel]
  push_cast at hmul ⊢
  nlinarith only [hmul]

/-- Completeness at additive margin m/800000 with an explicit polynomial
iteration count. The feasible higher-level point is a proof witness, not
an input to the implemented search. -/
theorem globalLevel_complete {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (hm : 0 < m) (hd : ∀ i, Distinct (Ψ i)) (t : ℚ)
    (ht : t ≤ (1+1/400000:ℚ)*(m:ℚ))
    (U : Matrix (Fin (3*m)) (Fin (3*m)) ℚ)
    (hU : weakCheck Ψ (chart U) (chart_symmetric U) = true)
    (hval : t+levelEta m ≤ sdpVal ((chart U).submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ) :
    ∃ V, levelSearch Ψ t (levelFuel m) (initialEllipsoid (3*m*(3*m)) (levelOuter m)) = some V := by
  have hk : 2 ≤ 3*m*(3*m) := by nlinarith
  have hchart : chart (chart U) = chart U := chart_retract _ (chart_symmetric U) (chart_diagonal U)
  have hUc : weakCheck Ψ (chart (chart U)) (chart_symmetric (chart U)) = true := by
    simpa only [hchart] using hU
  have hvalc : t+levelEta m ≤
      sdpVal ((chart (chart U)).submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ := by
    simpa only [hchart] using hval
  apply levelSearch_complete_box Ψ hd hk (chart U) t (levelEta m) levelLam hUc hvalc
    (by unfold levelEta; positivity) (by norm_num [levelLam]) (by norm_num [levelLam]) (level_budget m t ht)
    (levelOuter m) 2 (by simp [levelOuter]; positivity)
    (canonical_level_box_bound Ψ U hU) (level_outer_enclosure m) (levelFuel m)
  exact levelFuel_sufficient m

/-- The search returns either a certified level witness or a certified
approximate upper bound for every weakly feasible rational matrix. -/
theorem globalLevel_failure_upper {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (hm : 0 < m) (hd : ∀ i, Distinct (Ψ i)) (t : ℚ)
    (ht : t ≤ (1+1/400000:ℚ)*(m:ℚ))
    (hfail : levelSearch Ψ t (levelFuel m) (initialEllipsoid (3*m*(3*m)) (levelOuter m)) = none)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (hs : ∀ i j, G i j=G j i)
    (hG : weakCheck Ψ G hs = true) :
    sdpVal (G.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ < t+levelEta m := by
  by_contra h
  have hge : t+levelEta m ≤ sdpVal (G.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ := le_of_not_gt h
  have hdG := ((weakCheck_iff Ψ G hs).mp hG).1
  have hc : chart G = G := chart_retract G hs hdG
  have hGc : weakCheck Ψ (chart G) (chart_symmetric G) = true := by simpa only [hc] using hG
  have hval : t+levelEta m ≤ sdpVal ((chart G).submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ := by
    simpa only [hc] using hge
  obtain ⟨V, hV⟩ := globalLevel_complete Ψ hm hd t ht G hGc hval
  rw [hfail] at hV
  cases hV

end PNPMission.BHPZLink.SdpRepair


