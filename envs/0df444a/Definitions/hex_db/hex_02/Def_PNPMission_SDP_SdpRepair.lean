-- Prove2me | Definitions.hex_db.hex_02.Def_PNPMission_SDP_SdpRepair
-- name    : PNPMission_SDP_SdpRepair
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:01:13.495395+00:00
-- url     : https://prove2.me/theorems/db02228c-89a8-5f46-a6b5-d63a4af9335a
-- title:
--   SDP solver work: Sdp Repair
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/SdpRepair.lean`).
--
--   Exact repair of an approximate solution of the basic relaxation.
--   A numerical SDP solver works with one vector per variable: a Gram matrix `G` on the variables,
--   with unit diagonal, that is only approximately positive semidefinite (`G + ε·I ⪰ 0`) and satisfies
--   the four local inequalities of every clause only up to a slack `δ`. Lifting `G` to the occurrences
--   through the variable index `v` and mixing it with the identity,
--       `repairMat G v t = ((1 - t)·G + t·I)` restricted to the occurrences through `v`,
--   gives a matrix that is exactly `Feasible` once `(1 - t)·ε ≤ t` and `(1 - t)·(1 + δ) ≤ 1`, and its
--   relaxed value is exactly `(1 - t)·sdpVal + t·(3/4)·m`. In particular a `(1 - η)`-approximate
--   numerical solution becomes an exact feasible one of ratio `(1 - t)(1 - η)`.
--   This file asserts nothing about the existence of a solver or a machine.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/SdpRepair.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/-
Exact repair of an approximate solution of the basic relaxation.

A numerical SDP solver works with one vector per variable: a Gram matrix `G` on the variables,
with unit diagonal, that is only approximately positive semidefinite (`G + ε·I ⪰ 0`) and satisfies
the four local inequalities of every clause only up to a slack `δ`. Lifting `G` to the occurrences
through the variable index `v` and mixing it with the identity,

    `repairMat G v t = ((1 - t)·G + t·I)` restricted to the occurrences through `v`,

gives a matrix that is exactly `Feasible` once `(1 - t)·ε ≤ t` and `(1 - t)·(1 + δ) ≤ 1`, and its
relaxed value is exactly `(1 - t)·sdpVal + t·(3/4)·m`. In particular a `(1 - η)`-approximate
numerical solution becomes an exact feasible one of ratio `(1 - t)(1 - η)`.

This file asserts nothing about the existence of a solver or a machine.
-/
import Mathlib.Tactic
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_8c.hex_4c.Def_PNPMission_Instances
import Definitions.hex_ee.hex_f1.Def_PNPMission_BHPZRelaxation
open PNP.Gadget PNP.Semantics
open PNPMission PNPMission.BHPZLink

namespace PNPMission.BHPZLink.SdpRepair

/-! ### Variables of the occurrences -/

/-- The three variables of a clause. -/
def vtrip (c : Clause ℕ) : List ℕ := [c.1.1, c.2.1.1, c.2.2.1]

theorem occVars_eq {m : ℕ} (Ψ : Fin m → Clause ℕ) :
    occVars Ψ = (List.ofFn Ψ).flatMap vtrip := by
  unfold occVars occLits
  generalize List.ofFn Ψ = L
  induction L with
  | nil => rfl
  | cons c L ih =>
    show List.map Prod.fst (clauseLits c ++ L.flatMap clauseLits) = vtrip c ++ L.flatMap vtrip
    rw [List.map_append, ih]
    all_goals rfl

/-- Indexing a concatenation of three-element lists. -/
theorem idx3 {α β : Type} (f : α → List β) (hf : ∀ a, (f a).length = 3) :
    ∀ (L : List α) (i : ℕ) (hi : i < L.length) (j : ℕ), j < 3 →
      (L.flatMap f)[3 * i + j]? = (f (L[i]'hi))[j]? := by
  intro L
  induction L with
  | nil => intro i hi; simp at hi
  | cons a L ih =>
    intro i hi j hj
    have e : (a :: L).flatMap f = f a ++ L.flatMap f := by simp
    rw [e]
    cases i with
    | zero =>
      rw [List.getElem?_append_left (by rw [hf]; omega)]
      simp
    | succ i =>
      rw [List.getElem?_append_right (by rw [hf]; omega), hf]
      have h : 3 * (i + 1) + j - 3 = 3 * i + j := by omega
      have hi' : i < L.length := by simp at hi; omega
      rw [h, ih i hi' j hj]
      simp

theorem getD_of {l : List ℕ} {n x : ℕ} (h : l[n]? = some x) : l.getD n 0 = x := by
  simp [List.getD_eq_getElem?_getD, h]

theorem occName {m : ℕ} (Ψ : Fin m → Clause ℕ) (i : Fin m) :
    (occVars Ψ).getD (3 * i.val) 0 = (Ψ i).1.1 ∧
      (occVars Ψ).getD (3 * i.val + 1) 0 = (Ψ i).2.1.1 ∧
      (occVars Ψ).getD (3 * i.val + 2) 0 = (Ψ i).2.2.1 := by
  have hi : i.val < (List.ofFn Ψ).length := by simp
  have e : ∀ j, j < 3 → (occVars Ψ)[3 * i.val + j]? = (vtrip (Ψ i))[j]? := by
    intro j hj
    rw [occVars_eq, idx3 vtrip (fun _ => rfl) _ i.val hi j hj]
    simp
  refine ⟨getD_of ?_, getD_of ?_, getD_of ?_⟩
  · simpa [vtrip] using e 0 (by norm_num)
  · simpa [vtrip] using e 1 (by norm_num)
  · simpa [vtrip] using e 2 (by norm_num)

/-! ### The repaired matrix -/

/-- Mix the variable Gram matrix with the identity and lift it to the occurrences. -/
def repairMat {N n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (v : Fin N → Fin n) (t : ℚ) :
    Matrix (Fin N) (Fin N) ℚ :=
  ((1 - t) • G + t • (1 : Matrix (Fin n) (Fin n) ℚ)).submatrix v v

/-- The four local inequalities of clause `i`, each with slack `δ`. -/
def SlackLocal {N : ℕ} (δ : ℚ) (X : Matrix (Fin N) (Fin N) ℚ) (i : ℕ) (c : Clause ℕ) : Prop :=
  -1 - δ ≤ corrA X i c + corrB X i c + corrD X i c ∧
  -1 - δ ≤ corrA X i c - corrB X i c - corrD X i c ∧
  -1 - δ ≤ -corrA X i c + corrB X i c - corrD X i c ∧
  -1 - δ ≤ -corrA X i c - corrB X i c + corrD X i c

theorem ext_rep {N n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (v : Fin N → Fin n) (t : ℚ)
    (p q : ℕ) (hp : p < N) (hq : q < N) (hne : v ⟨p, hp⟩ ≠ v ⟨q, hq⟩) :
    PNPMission.BHPZLink.ext (repairMat G v t) p q =
      (1 - t) * PNPMission.BHPZLink.ext (G.submatrix v v) p q := by
  unfold PNPMission.BHPZLink.ext
  simp only [dif_pos (And.intro hp hq)]
  simp [repairMat, hne]

section

variable {m n : ℕ} (Ψ : Fin m → Clause ℕ) (hΨ : ∀ i, Distinct (Ψ i))
  (v : Fin (3 * m) → Fin n)
  (hv : ∀ p q : Fin (3 * m),
    v p = v q ↔ (occVars Ψ).getD p.val 0 = (occVars Ψ).getD q.val 0)
  (G : Matrix (Fin n) (Fin n) ℚ) (t : ℚ)

include hv in
theorem vne {p q : ℕ} (hp : p < 3 * m) (hq : q < 3 * m)
    (hn : (occVars Ψ).getD p 0 ≠ (occVars Ψ).getD q 0) : v ⟨p, hp⟩ ≠ v ⟨q, hq⟩ :=
  fun h => hn ((hv _ _).mp h)

include hΨ hv in
theorem corr_rep (i : Fin m) :
    corrA (repairMat G v t) i.val (Ψ i) = (1 - t) * corrA (G.submatrix v v) i.val (Ψ i) ∧
    corrB (repairMat G v t) i.val (Ψ i) = (1 - t) * corrB (G.submatrix v v) i.val (Ψ i) ∧
    corrD (repairMat G v t) i.val (Ψ i) = (1 - t) * corrD (G.submatrix v v) i.val (Ψ i) := by
  have hi := i.isLt
  obtain ⟨n0, n1, n2⟩ := occName Ψ i
  obtain ⟨d01, d02, d12⟩ := hΨ i
  have h0 : 3 * i.val < 3 * m := by omega
  have h1 : 3 * i.val + 1 < 3 * m := by omega
  have h2 : 3 * i.val + 2 < 3 * m := by omega
  have e01 := ext_rep G v t _ _ h0 h1 (vne Ψ v hv h0 h1 (by rw [n0, n1]; exact d01))
  have e12 := ext_rep G v t _ _ h1 h2 (vne Ψ v hv h1 h2 (by rw [n1, n2]; exact d12))
  have e20 := ext_rep G v t _ _ h2 h0 (vne Ψ v hv h2 h0 (by rw [n2, n0]; exact fun h => d02 h.symm))
  refine ⟨?_, ?_, ?_⟩
  · unfold corrA occCorr
    rw [e01]
    ring
  · unfold corrB occCorr
    rw [e12]
    ring
  · unfold corrD occCorr
    rw [e20]
    ring

include hΨ hv in
theorem clauseSdp_rep (i : Fin m) :
    clauseSdp (repairMat G v t) i.val (Ψ i) =
      (1 - t) * clauseSdp (G.submatrix v v) i.val (Ψ i) + t * (3 / 4) := by
  obtain ⟨hA, hB, hD⟩ := corr_rep Ψ hΨ v hv G t i
  unfold clauseSdp
  rw [hA, hB, hD]
  ring

include hΨ hv in
/-- The relaxed value of the repaired matrix. -/
theorem sdpVal_rep :
    sdpVal (repairMat G v t) Ψ = (1 - t) * sdpVal (G.submatrix v v) Ψ + t * (3 / 4) * m := by
  have h : sdpVal (repairMat G v t) Ψ =
      ∑ i : Fin m, ((1 - t) * clauseSdp (G.submatrix v v) i.val (Ψ i) + t * (3 / 4)) := by
    unfold PNPMission.BHPZLink.sdpVal
    exact Finset.sum_congr rfl (fun i _ => clauseSdp_rep Ψ hΨ v hv G t i)
  have hs : ∑ i : Fin m, (1 - t) * clauseSdp (G.submatrix v v) i.val (Ψ i) =
      (1 - t) * sdpVal (G.submatrix v v) Ψ := by
    unfold PNPMission.BHPZLink.sdpVal
    rw [Finset.mul_sum]
  rw [h, Finset.sum_add_distrib, hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

include hΨ hv in
/-- **Exact repair.** An approximately positive semidefinite variable Gram matrix with unit
diagonal whose clause correlations satisfy the local inequalities up to slack `δ` becomes, after
mixing with the identity, an exactly feasible solution of the basic relaxation. -/
theorem feasible_rep (hG : ∀ k, G k k = 1) (ε δ : ℚ)
    (hpsd : (G.map (fun q : ℚ => (q : ℝ)) +
      (ε : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hloc : ∀ i : Fin m, SlackLocal δ (G.submatrix v v) i.val (Ψ i))
    (ht1 : t ≤ 1) (htε : (1 - t) * ε ≤ t) (htδ : (1 - t) * (1 + δ) ≤ 1) :
    Feasible (repairMat G v t) Ψ := by
  have h1t : (0 : ℚ) ≤ 1 - t := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- positive semidefinite
    have h1tR : (0 : ℝ) ≤ 1 - (t : ℝ) := by
      have : (t : ℝ) ≤ 1 := by exact_mod_cast ht1
      linarith
    have hcoef : (0 : ℝ) ≤ (t : ℝ) - (1 - (t : ℝ)) * (ε : ℝ) := by
      have : (1 - (t : ℝ)) * (ε : ℝ) ≤ (t : ℝ) := by exact_mod_cast htε
      linarith
    have hM : (repairMat G v t).map (fun q : ℚ => (q : ℝ)) =
        ((1 - (t : ℝ)) • (G.map (fun q : ℚ => (q : ℝ)) +
            (ε : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) +
          ((t : ℝ) - (1 - (t : ℝ)) * (ε : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix v v := by
      ext p q
      by_cases h : v p = v q <;> simp [repairMat, h]
    rw [hM]
    exact ((hpsd.smul h1tR).add ((Matrix.PosSemidef.one :
      (1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef).smul hcoef)).submatrix v
  · -- unit diagonal
    intro p
    simp [repairMat, hG]
  · -- local inequalities
    intro i
    obtain ⟨hA, hB, hD⟩ := corr_rep Ψ hΨ v hv G t i
    have key : ∀ S : ℚ, -1 - δ ≤ S → -1 ≤ (1 - t) * S := by
      intro S hS
      have := mul_le_mul_of_nonneg_left hS h1t
      nlinarith
    have hl := hloc i
    unfold SlackLocal at hl
    obtain ⟨s0, s1, s2, s3⟩ := hl
    unfold PNPMission.BHPZLink.ClauseLocal
    rw [hA, hB, hD]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [key _ s0]
    · linarith [key _ s1]
    · linarith [key _ s2]
    · linarith [key _ s3]
  · -- equal variables carry equal vectors
    intro p q h
    have e := (hv p q).mpr h
    simp [repairMat, e, hG]

include hΨ hv in
/-- **Ratio after repair.** If the numerical solution is `(1 - η)`-approximate against every
assignment, the repaired exact solution is `(1 - t)(1 - η)`-approximate. -/
theorem ratio_rep (ht1 : t ≤ 1) (ht0 : 0 ≤ t) (η : ℚ)
    (hY : ∀ σ : ℕ → Bool, (1 - η) * (naeVal Ψ σ : ℚ) ≤ sdpVal (G.submatrix v v) Ψ)
    (σ : ℕ → Bool) :
    (1 - t) * (1 - η) * (naeVal Ψ σ : ℚ) ≤ sdpVal (repairMat G v t) Ψ := by
  rw [sdpVal_rep Ψ hΨ v hv G t]
  have h1t : (0 : ℚ) ≤ 1 - t := by linarith
  have h := mul_le_mul_of_nonneg_left (hY σ) h1t
  have h0 : 0 ≤ t * (3 / 4) * (m : ℚ) :=
    mul_nonneg (mul_nonneg ht0 (by norm_num)) (Nat.cast_nonneg m)
  nlinarith

end

end PNPMission.BHPZLink.SdpRepair


