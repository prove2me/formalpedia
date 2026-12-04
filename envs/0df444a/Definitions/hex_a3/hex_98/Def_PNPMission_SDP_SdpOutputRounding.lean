-- Prove2me | Definitions.hex_a3.hex_98.Def_PNPMission_SDP_SdpOutputRounding
-- name    : PNPMission_SDP_SdpOutputRounding
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:28:56.328544+00:00
-- url     : https://prove2.me/theorems/a398e90b-046e-5417-8d22-1d18a25c470d
-- title:
--   SDP solver work: Sdp Output Rounding
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/SdpOutputRounding.lean`).
--
--   Fixed-grid rounding of the optimizer output, with exact feasibility repair.
--   The output accuracy and encoding length are independent of the unrounded
--   output's numerator/denominator sizes. Intermediate ellipsoid rounding and
--   polynomial machine time remain separate obligations.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/SdpOutputRounding.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/-
Fixed-grid rounding of the optimizer output, with exact feasibility repair.
The output accuracy and encoding length are independent of the unrounded
output's numerator/denominator sizes. Intermediate ellipsoid rounding and
polynomial machine time remain separate obligations.
-/
import Definitions.hex_32.hex_3b.Def_PNPMission_SDP_RationalGrid
import Definitions.hex_64.hex_73.Def_PNPMission_SDP_RationalSdpOptimizer

open Matrix PNP.Gadget PNP.Semantics PNPMission.RationalPsd PNPMission.RationalGrid

namespace PNPMission.BHPZLink.SdpRepair

def outputGrid (m : ℕ) : ℕ := 9600000*(m+1)

def roundedParams {m : ℕ} (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) :
    Matrix (Fin (3*m)) (Fin (3*m)) ℚ :=
  roundMatrix (outputGrid m) ((1-levelLam) • G)

def roundedGram {m : ℕ} (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) :
    Matrix (Fin (3*m)) (Fin (3*m)) ℚ := chart (roundedParams G)

theorem outputGrid_pos (m : ℕ) : 0 < outputGrid m := by unfold outputGrid; positivity

theorem outputGrid_step (m : ℕ) : 1/(outputGrid m : ℚ) ≤ levelLam/(3*(m:ℚ)+3) := by
  have hm : (0:ℚ) ≤ m := Nat.cast_nonneg _
  have hd : (0:ℚ) < 3*(m:ℚ)+3 := by positivity
  have hD : (0:ℚ) < outputGrid m := by exact_mod_cast outputGrid_pos m
  rw [div_le_div_iff₀ hD hd]
  norm_num [outputGrid,levelLam]
  linarith

/-- The rounded point lies in the already proved robust level box. -/
theorem roundedParams_close {m : ℕ} (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (i j : Fin (3*m)) :
    |roundedParams G i j-(1-levelLam)*G i j| ≤ levelLam/(3*(m:ℚ)+3) :=
  (round_abs_error (outputGrid m) (outputGrid_pos m) _).trans (outputGrid_step m)

/-- Rounding loses at most m/800000 objective and preserves weak feasibility. -/
theorem roundedGram_level {m : ℕ} (Ψ : Fin m → Clause ℕ) (hd : ∀ i, Distinct (Ψ i))
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (hs : ∀ i j,G i j=G j i)
    (hc : weakCheck Ψ G hs=true) :
    weakCheck Ψ (roundedGram G) (chart_symmetric (roundedParams G))=true ∧
      sdpVal (G.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ-levelEta m ≤
        sdpVal ((roundedGram G).submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ := by
  have hf := (weakCheck_iff Ψ G hs).mp hc
  have hchart : chart G=G := chart_retract G hs hf.1
  have hGc : weakCheck Ψ (chart G) (chart_symmetric G)=true := by simpa only [hchart] using hc
  let S := sdpVal (G.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ
  have hupper : S ≤ (1+1/400000:ℚ)*(m:ℚ) := by
    convert (slack_objective_bounds (1/100000) _ Ψ hf.2.1).2 using 1; norm_num
  have heta : (0:ℚ) ≤ levelEta m := by unfold levelEta; positivity
  have ht : S-levelEta m ≤ (1+1/400000:ℚ)*(m:ℚ) := by linarith
  have hval : S-levelEta m+levelEta m ≤
      sdpVal ((chart G).submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ := by
    rw [hchart]
    dsimp [S]
    linarith
  have h := chart_level_box Ψ hd G (S-levelEta m) (levelEta m) levelLam hGc hval
    (by norm_num [levelLam]) (by norm_num [levelLam]) (level_budget m _ ht)
    (roundedParams G) (roundedParams_close G)
  exact (checkChartLevel_iff Ψ _ _).mp h

/-- The small extra rounding error remains inside the weak Gram score budget. -/
theorem weakGram_of_additive_rounding_budget {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (hd : ∀ i, Distinct (Ψ i)) (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ)
    (hs : ∀ i j,G i j=G j i) (hc : weakCheck Ψ G hs=true)
    (hopt : AdditiveOptimality Ψ G ((m:ℚ)/160000)) : WeakGramSpec Ψ G := by
  apply weakGram_of_check Ψ G hs hc
  intro σ
  have hσ := hopt (assignmentGram Ψ σ) (assignmentGram_symmetric Ψ σ) (assignmentGram_weakCheck Ψ σ)
  rw [assignmentGram_score] at hσ
  have hbase := hopt 1 (identity_symmetric (3*m)) (identity_weakCheck Ψ hd)
  rw [identity_score Ψ hd] at hbase
  have hm : (0:ℚ) ≤ m := Nat.cast_nonneg _
  linarith

theorem roundedGram_additive {m : ℕ} (Ψ : Fin m → Clause ℕ) (hd : ∀ i, Distinct (Ψ i))
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (hs : ∀ i j,G i j=G j i)
    (hc : weakCheck Ψ G hs=true) (hopt : AdditiveOptimality Ψ G ((m:ℚ)/200000)) :
    AdditiveOptimality Ψ (roundedGram G) ((m:ℚ)/160000) := by
  intro H hH hh
  have hold := hopt H hH hh
  have hnew := (roundedGram_level Ψ hd G hs hc).2
  dsimp [levelEta] at hnew
  linarith

theorem roundedGram_spec {m : ℕ} (Ψ : Fin m → Clause ℕ) (hd : ∀ i, Distinct (Ψ i))
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (hs : ∀ i j,G i j=G j i)
    (hc : weakCheck Ψ G hs=true) (hopt : AdditiveOptimality Ψ G ((m:ℚ)/200000)) :
    WeakGramSpec Ψ (roundedGram G) :=
  weakGram_of_additive_rounding_budget Ψ hd _ (chart_symmetric _) (roundedGram_level Ψ hd G hs hc).1
    (roundedGram_additive Ψ hd G hs hc hopt)

/-- Explicit symmetry of the unrounded algorithm output, including m=0. -/
theorem rawOptimizer_symmetric {m : ℕ} (Ψ : Fin m → Clause ℕ) :
    ∀ i j,rawOptimizer Ψ i j=rawOptimizer Ψ j i := by
  unfold rawOptimizer
  split_ifs
  · exact identity_symmetric _
  · exact chart_symmetric _

theorem rawOptimizer_check {m : ℕ} (Ψ : Fin m → Clause ℕ) (hd : ∀ i, Distinct (Ψ i)) :
    weakCheck Ψ (rawOptimizer Ψ) (rawOptimizer_symmetric Ψ)=true := by
  have h := rawOptimizer_spec Ψ hd
  exact (weakCheck_iff Ψ _ _).mpr ⟨h.diagonal,h.localBounds,h.psd⟩

/-- Recover the stronger additive accuracy proved by the actual bisection. -/
theorem rawOptimizer_additive {m : ℕ} (Ψ : Fin m → Clause ℕ) (hd : ∀ i, Distinct (Ψ i)) :
    AdditiveOptimality Ψ (rawOptimizer Ψ) ((m:ℚ)/200000) := by
  by_cases hz : m=0
  · subst m
    intro H hs hc
    simp [rawOptimizer,sdpVal]
  · have hm : 0 < m := Nat.pos_of_ne_zero hz
    rw [rawOptimizer,if_neg hz]
    obtain ⟨hc,hlo,hhi,hcap⟩ := optimizationSteps_invariant Ψ hm hd 17 (initialOptimization m)
      (initialOptimization_invariant Ψ hd)
    exact additiveOptimality_of_bracket Ψ _ _ _ _ hlo hhi (optimizationSteps_width_17 Ψ)

/-- The compact output algorithm: grid rounding followed by exact repair. -/
def compactSdp {m : ℕ} (Ψ : Fin m → Clause ℕ) : Matrix (Fin (3*m)) (Fin (3*m)) ℚ :=
  preparedMatrix Ψ (roundedGram (rawOptimizer Ψ))

theorem compactSdp_spec {m : ℕ} (Ψ : Fin m → Clause ℕ) (hd : ∀ i, Distinct (Ψ i)) :
    Feasible (compactSdp Ψ) Ψ ∧ ∀ σ : ℕ → Bool,
      (9999/10000:ℚ)*(naeVal Ψ σ:ℚ) ≤ sdpVal (compactSdp Ψ) Ψ :=
  preparedMatrix_spec Ψ hd _ (roundedGram_spec Ψ hd _ (rawOptimizer_symmetric Ψ)
    (rawOptimizer_check Ψ hd) (rawOptimizer_additive Ψ hd))

/-- Weak feasibility bounds every scaled input to the grid, independently
of the unrounded rational numerators and denominators. -/
theorem scaled_entry_bound {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (hs : ∀ i j,G i j=G j i)
    (hc : weakCheck Ψ G hs=true) (i j : Fin (3*m)) : |(1-levelLam)*G i j| ≤ 2 := by
  have h := weakCheck_offDiag_bound Ψ G hs hc i j
  norm_num [levelLam,abs_mul]
  linarith [abs_nonneg (G i j)]

/-- A logarithmic entry-encoding bound for the rounded weak Gram output. -/
theorem roundedGram_entry_bits {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (hs : ∀ i j,G i j=G j i)
    (hc : weakCheck Ψ G hs=true) (i j : Fin (3*m)) :
    (ratBits (roundedGram G i j)).length ≤ 4*(Nat.digits 2 (m+1)).length+103 := by
  have hsym : ∀ p q,roundedParams G p q=roundedParams G q p := by
    apply roundMatrix_symmetric
    intro p q
    simp [hs p q]
  by_cases hij : i=j
  · subst j
    norm_num [roundedGram,chart_diagonal,ratBits_length]
  · have he : roundedGram G i j=roundedParams G i j := by
      simp [roundedGram,chart,hij,hsym j i]
    rw [he]
    exact round_bits (m+1) (outputGrid m) (outputGrid_pos m) (by simp [outputGrid])
      _ (scaled_entry_bound Ψ G hs hc i j)

/-- Encoded output is O(m² log(m+1)), with constants in the exact mission
encoding. This is NOT a bound on intermediate sizes or execution time. -/
theorem compactSdp_bits {m : ℕ} (Ψ : Fin m → Clause ℕ) (hd : ∀ i, Distinct (Ψ i)) :
    (matBits (compactSdp Ψ)).length ≤ (3*m)^2*(4*(Nat.digits 2 (m+1)).length+171) := by
  have hbits := roundedGram_entry_bits Ψ (rawOptimizer Ψ) (rawOptimizer_symmetric Ψ) (rawOptimizer_check Ψ hd)
  have hb := preparedMatrix_bits Ψ (roundedGram (rawOptimizer Ψ)) (chart_diagonal _)
    (4*(Nat.digits 2 (m+1)).length+103) hbits
  change (matBits (preparedMatrix Ψ (roundedGram (rawOptimizer Ψ)))).length ≤ _
  convert hb using 1

end PNPMission.BHPZLink.SdpRepair


