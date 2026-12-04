-- Prove2me | Definitions.hex_a0.hex_97.Def_PNPMission_SDP_SdpOptimizationBudget
-- name    : PNPMission_SDP_SdpOptimizationBudget
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:21:43.868246+00:00
-- url     : https://prove2.me/theorems/a0978957-d7af-5154-bbbd-88769f41ff94
-- title:
--   SDP solver work: Sdp Optimization Budget
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/SdpOptimizationBudget.lean`).
--
--   Explicit objective bounds and accuracy budget. The bisection schedule
--   proved here does not implement global feasibility queries or an ellipsoid
--   method; those algorithmic obligations remain open.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/SdpOptimizationBudget.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/- Explicit objective bounds and accuracy budget. The bisection schedule
proved here does not implement global feasibility queries or an ellipsoid
method; those algorithmic obligations remain open. -/
import Definitions.hex_b7.hex_16.Def_PNPMission_SDP_SdpAffineChart
import Definitions.hex_52.hex_f8.Def_PNPMission_SDP_SdpIntegralWitness

open PNP.Gadget PNP.Semantics
namespace PNPMission.BHPZLink.SdpRepair

theorem slack_clause_bounds {N : ℕ} (δ : ℚ) (X : Matrix (Fin N) (Fin N) ℚ)
    (i : ℕ) (c : Clause ℕ) (h : SlackLocal δ X i c) :
    -3*δ/4 ≤ clauseSdp X i c ∧ clauseSdp X i c ≤ 1+δ/4 := by
  rcases h with ⟨h0,h1,h2,h3⟩
  unfold clauseSdp
  constructor <;> linarith

theorem slack_objective_bounds {m N : ℕ} (δ : ℚ) (X : Matrix (Fin N) (Fin N) ℚ)
    (Ψ : Fin m → Clause ℕ) (h : ∀ i, SlackLocal δ X i.val (Ψ i)) :
    (-3*δ/4)*(m:ℚ) ≤ sdpVal X Ψ ∧ sdpVal X Ψ ≤ (1+δ/4)*(m:ℚ) := by
  constructor
  · have hsum : (∑ _i : Fin m,(-3*δ/4)) ≤ ∑ i : Fin m,clauseSdp X i.val (Ψ i) :=
      Finset.sum_le_sum (fun i _ => (slack_clause_bounds δ X i.val (Ψ i) (h i)).1)
    simpa [sdpVal,mul_comm,mul_add] using hsum
  · have hsum : (∑ i : Fin m,clauseSdp X i.val (Ψ i)) ≤ ∑ _i : Fin m,(1+δ/4) :=
      Finset.sum_le_sum (fun i _ => (slack_clause_bounds δ X i.val (Ψ i) (h i)).2)
    simpa [sdpVal,mul_comm,mul_add] using hsum

theorem identity_correlations {m : ℕ} (Ψ : Fin m → Clause ℕ) (hd : ∀ i, Distinct (Ψ i))
    (i : Fin m) :
    corrA ((1 : Matrix (Fin (3*m)) (Fin (3*m)) ℚ).submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) i.val (Ψ i)=0 ∧
    corrB ((1 : Matrix (Fin (3*m)) (Fin (3*m)) ℚ).submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) i.val (Ψ i)=0 ∧
    corrD ((1 : Matrix (Fin (3*m)) (Fin (3*m)) ℚ).submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) i.val (Ψ i)=0 := by
  have h := corr_rep Ψ hd (canonicalIndex Ψ) (canonicalIndex_eq_iff Ψ)
    (0 : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) 1 i
  simpa [repairMat] using h

theorem identity_score {m : ℕ} (Ψ : Fin m → Clause ℕ) (hd : ∀ i, Distinct (Ψ i)) :
    sdpVal ((1 : Matrix (Fin (3*m)) (Fin (3*m)) ℚ).submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ=
      (3/4:ℚ)*(m:ℚ) := by
  have h := sdpVal_rep Ψ hd (canonicalIndex Ψ) (canonicalIndex_eq_iff Ψ)
    (0 : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) 1
  simpa [repairMat] using h

theorem identity_symmetric (n : ℕ) :
    ∀ i j : Fin n, (1 : Matrix (Fin n) (Fin n) ℚ) i j=(1 : Matrix (Fin n) (Fin n) ℚ) j i := by
  intro i j
  by_cases h : i=j
  · subst j; rfl
  · simp [h,Ne.symm h]

theorem identity_weakCheck {m : ℕ} (Ψ : Fin m → Clause ℕ) (hd : ∀ i, Distinct (Ψ i)) :
    weakCheck Ψ (1 : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (identity_symmetric (3*m))=true := by
  apply (weakCheck_iff Ψ _ _).mpr
  refine ⟨by intro p; simp,?_,?_⟩
  · intro i
    obtain ⟨hA,hB,hD⟩ := identity_correlations Ψ hd i
    norm_num [SlackLocal,hA,hB,hD]
  · have hcast : (1 : Matrix (Fin (3*m)) (Fin (3*m)) ℚ).map (fun q : ℚ => (q : ℝ))=
        (1 : Matrix (Fin (3*m)) (Fin (3*m)) ℝ) := by
      ext i j
      by_cases h : i=j <;> simp [Matrix.one_apply,h]
    rw [hcast]
    exact (Matrix.PosSemidef.one : (1 : Matrix (Fin (3*m)) (Fin (3*m)) ℝ).PosSemidef).add
      ((Matrix.PosSemidef.one : (1 : Matrix (Fin (3*m)) (Fin (3*m)) ℝ).PosSemidef).smul
        (by norm_num : (0:ℝ)≤1/100000))

/-- The standard additive optimization requirement, kept as a premise.
This definition is not a solver, decision oracle, or existence axiom. -/
def AdditiveOptimality {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (error : ℚ) : Prop :=
  ∀ (H : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (hs : ∀ i j, H i j=H j i),
    weakCheck Ψ H hs=true →
      sdpVal (H.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ-error ≤
        sdpVal (G.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ

/-- An additive error of m/200000 suffices for the numerical contract used
by exact repair, without assuming a lower bound for the integral optimum. -/
theorem weakGram_of_additive_optimality {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (hd : ∀ i, Distinct (Ψ i)) (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ)
    (hs : ∀ i j, G i j=G j i) (hc : weakCheck Ψ G hs=true)
    (hopt : AdditiveOptimality Ψ G ((m:ℚ)/200000)) : WeakGramSpec Ψ G := by
  apply weakGram_of_check Ψ G hs hc
  intro σ
  have hσ := hopt (assignmentGram Ψ σ) (assignmentGram_symmetric Ψ σ) (assignmentGram_weakCheck Ψ σ)
  rw [assignmentGram_score] at hσ
  have hbase := hopt 1 (identity_symmetric (3*m)) (identity_weakCheck Ψ hd)
  rw [identity_score Ψ hd] at hbase
  have hm : (0:ℚ)≤(m:ℚ) := Nat.cast_nonneg _
  linarith

/-- An arithmetic schedule only: the Boolean choices are not claimed to
come from a verified global feasibility algorithm. -/
def bisectSchedule : List Bool → ℚ → ℚ → ℚ×ℚ
  | [],lo,hi => (lo,hi)
  | b::L,lo,hi => if b then bisectSchedule L ((lo+hi)/2) hi
      else bisectSchedule L lo ((lo+hi)/2)

theorem bisectSchedule_width (L : List Bool) (lo hi : ℚ) :
    (bisectSchedule L lo hi).2-(bisectSchedule L lo hi).1=(hi-lo)/(2:ℚ)^L.length := by
  induction L generalizing lo hi with
  | nil => simp [bisectSchedule]
  | cons b L ih =>
    cases b <;> simp only [bisectSchedule,Bool.false_eq_true,if_false,if_true,List.length_cons]
    · rw [ih,pow_succ]
      field_simp
      ring
    · rw [ih,pow_succ]
      field_simp
      ring

/-- Sixteen correct global level decisions would give sufficient width.
This is not a bound of sixteen separation or ellipsoid iterations. -/
theorem bisectSchedule_width_16 (L : List Bool) (hL : L.length=16) (m : ℕ) :
    (bisectSchedule L ((3/4:ℚ)*m) ((1+(1/100000:ℚ)/4)*m)).2-
      (bisectSchedule L ((3/4:ℚ)*m) ((1+(1/100000:ℚ)/4)*m)).1 ≤ (m:ℚ)/200000 := by
  rw [bisectSchedule_width,hL]
  have hm : (0:ℚ)≤(m:ℚ) := Nat.cast_nonneg _
  norm_num
  linarith

/-- A lower witness and a certified global upper bound imply the standard
additive optimality condition once the bracket is sufficiently narrow. -/
theorem additiveOptimality_of_bracket {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (lo hi error : ℚ)
    (hlo : lo ≤ sdpVal (G.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ)
    (hhi : ∀ (H : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (hs : ∀ i j,H i j=H j i),
      weakCheck Ψ H hs=true → sdpVal (H.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ ≤ hi)
    (hw : hi-lo ≤ error) : AdditiveOptimality Ψ G error := by
  intro H hs hc
  have h := hhi H hs hc
  linarith

/-- Final repair-input contract from a 16-step threshold bracket. The lower
witness and global upper-bound invariant are explicit unproved algorithmic
premises; this theorem does not assert an optimizer implements them. -/
theorem weakGram_of_bracket16 {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (hd : ∀ i,Distinct (Ψ i)) (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ)
    (hs : ∀ i j,G i j=G j i) (hc : weakCheck Ψ G hs=true)
    (L : List Bool) (hL : L.length=16)
    (hlo : (bisectSchedule L ((3/4:ℚ)*m) ((1+(1/100000:ℚ)/4)*m)).1 ≤
      sdpVal (G.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ)
    (hhi : ∀ (H : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (hH : ∀ i j,H i j=H j i),
      weakCheck Ψ H hH=true → sdpVal (H.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ ≤
        (bisectSchedule L ((3/4:ℚ)*m) ((1+(1/100000:ℚ)/4)*m)).2) : WeakGramSpec Ψ G := by
  apply weakGram_of_additive_optimality Ψ hd G hs hc
  exact additiveOptimality_of_bracket Ψ G _ _ _ hlo hhi (bisectSchedule_width_16 L hL m)

end PNPMission.BHPZLink.SdpRepair


