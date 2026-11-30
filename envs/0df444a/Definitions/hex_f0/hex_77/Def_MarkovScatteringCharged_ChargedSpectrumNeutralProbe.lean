-- Prove2me | Definitions.hex_f0.hex_77.Def_MarkovScatteringCharged_ChargedSpectrumNeutralProbe
-- name    : MarkovScatteringCharged_ChargedSpectrumNeutralProbe
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:52:27.310709+00:00
-- url     : https://prove2.me/theorems/f0772f90-7589-5225-b341-b6e104cab4db
-- title:
--   Shared-site coefficient context · ChargedSpectrumNeutralProbe
-- statement:
--   Source context from the finite shared-site cubic model and its supporting definitions and checked lemmas.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/ChargedSpectrumNeutralProbe.lean

import Definitions.hex_23.hex_41.Def_MarkovScatteringCharged_ChargedSpectrumSites
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A neutral site preparation recovers the cubic vertex from calibrated
four-point readings, in any complex spectral frame. -/

namespace MarkovScattering.ChargedSpectrum.Sites
noncomputable section
open Matrix WordPlanarTrees WordGeometry

variable {A : Type*} [Fintype A] [DecidableEq A] {P : Matrix A A ℂ} (F : Frame P)

def br (i : Fin 2) : Tree 2 := .node i .tip .tip

def leftTree : Tree 2 := .node 1 (br 0) .tip

def rightTree : Tree 2 := .node 0 .tip (br 1)

private theorem ordered_empty {m : ℕ} (T : Tree m) :
    OrderedOn T ∅ ↔ T = .tip := by
  cases T <;> simp [OrderedOn]

private theorem ordered_single {m : ℕ} (T : Tree m) (i : Fin m) :
    OrderedOn T {i} ↔ T = .node i .tip .tip := by
  cases T with
  | tip => simp [OrderedOn]
  | node j L R =>
    by_cases h : j = i
    · subst j
      have hl : left ({i} : Finset (Fin m)) i = ∅ := by simp [left]
      have hr : right ({i} : Finset (Fin m)) i = ∅ := by simp [right]
      simp [OrderedOn, hl, hr, ordered_empty]
    · simp [OrderedOn, h]

theorem trees_two : trees (Finset.univ : Finset (Fin 2)) = {leftTree,rightTree} := by
  ext T
  rw [mem_trees]
  cases T with
  | tip =>
    simp [OrderedOn, leftTree, rightTree, (Finset.univ_nonempty (α := Fin 2)).ne_empty]
  | node j L R =>
    fin_cases j
    · have hl : left (Finset.univ : Finset (Fin 2)) 0 = ∅ := by decide
      have hr : right (Finset.univ : Finset (Fin 2)) 0 = {1} := by decide
      simp [OrderedOn, hl, hr, ordered_empty, ordered_single, leftTree, rightTree, br]
    · have hl : left (Finset.univ : Finset (Fin 2)) 1 = {0} := by decide
      have hr : right (Finset.univ : Finset (Fin 2)) 1 = ∅ := by decide
      simp [OrderedOn, hl, hr, ordered_empty, ordered_single, leftTree, rightTree, br]

/-- The constant middle wave is prepared directly at the sites. Its modal
coordinates are free to be a superposition, including in a degenerate frame. -/
def Frame.neutralPreparation (b c : A) (i : ℕ) (x : A) : ℂ :=
  if i = 0 then F.synth x b else if i = 1 then 1 else F.synth x c

private theorem green_on_column (offset scale s : ℝ) (a : A) :
    F.green offset scale s *ᵥ F.synth.col a =
      fun x => F.synth x a * (F.denominator offset scale s a)⁻¹ := by
  rw [← Matrix.mulVec_single_one F.synth a, Frame.green, mulVec_mulVec,
    mul_assoc _ F.analyze F.synth, F.analyze_synth, mul_one, ← mulVec_mulVec,
    diagonal_mulVec_single, mul_one, mulVec_single]
  rfl

private theorem neutral_left_tree (offset scale : ℝ) (X : Finset (Fin 2) → ℝ) (a b c : A) :
    SpeciesTree.diagramCurrent (F.speciesData offset scale X (F.neutralPreparation b c))
      leftTree 0 a = F.fusion a b c * (F.denominator offset scale (X {0}) b)⁻¹ := by
  rw [(tree_in_site_basis F offset scale X (F.neutralPreparation b c) leftTree 0).1]
  change (F.analyze *ᵥ
    ((F.green offset scale (X {0}) *ᵥ (F.synth.col b * (fun _ => (1 : ℂ)))) * F.synth.col c)) a = _
  rw [show F.synth.col b * (fun _ => (1 : ℂ)) = F.synth.col b by funext x; simp,
    green_on_column]
  simp only [Frame.fusion, Matrix.mulVec, dotProduct, Pi.mul_apply, Matrix.col, Matrix.transpose_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem neutral_right_tree (offset scale : ℝ) (X : Finset (Fin 2) → ℝ) (a b c : A) :
    SpeciesTree.diagramCurrent (F.speciesData offset scale X (F.neutralPreparation b c))
      rightTree 0 a = F.fusion a b c * (F.denominator offset scale (X {1}) c)⁻¹ := by
  rw [(tree_in_site_basis F offset scale X (F.neutralPreparation b c) rightTree 0).1]
  change (F.analyze *ᵥ
    (F.synth.col b * (F.green offset scale (X {1}) *ᵥ ((fun _ => (1 : ℂ)) * F.synth.col c)))) a = _
  rw [show (fun _ => (1 : ℂ)) * F.synth.col c = F.synth.col c by funext x; simp,
    green_on_column]
  simp only [Frame.fusion, Matrix.mulVec, dotProduct, Pi.mul_apply, Matrix.col, Matrix.transpose_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- The complex phase reading with a shared constant middle preparation.
There is no chosen neutral eigenvector and no nondegenerate-spectrum hypothesis. -/
theorem neutral_four_point (offset scale : ℝ) (X : Finset (Fin 2) → ℝ) (a b c : A) :
    SpeciesTree.observe (F.speciesData offset scale X (F.neutralPreparation b c)) Finset.univ 0 a =
      F.fusion a b c *
        ((F.denominator offset scale (X {0}) b)⁻¹ + (F.denominator offset scale (X {1}) c)⁻¹) := by
  rw [SpeciesTree.observe_eq_treeSum, SpeciesTree.treeSum, trees_two,
    Finset.sum_pair (by decide : leftTree ≠ rightTree), neutral_left_tree, neutral_right_tree, mul_add]


/-- The two routing factors calculated from the measured masses. -/
def probeWeight (mass : A → ℝ) (X : Finset (Fin 2) → ℝ) (b c : A) : ℂ :=
  ((X {0} - mass b : ℝ) : ℂ)⁻¹ + ((X {1} - mass c : ℝ) : ℂ)⁻¹

/-- A common virtuality above all masses. This is constructible from the
measured mass vector, without information about the spectral frame. -/
def probeVirtuality (mass : A → ℝ) : ℝ :=
  1 + ∑ a, max (mass a) 0

omit [DecidableEq A] in
theorem mass_lt_probeVirtuality (mass : A → ℝ) (a : A) : mass a < probeVirtuality mass := by
  have h : max (mass a) 0 ≤ ∑ i, max (mass i) 0 :=
    Finset.single_le_sum (fun i _ => le_max_right (mass i) 0) (Finset.mem_univ a)
  unfold probeVirtuality
  linarith [le_max_left (mass a) 0]

omit [Fintype A] [DecidableEq A] in
theorem probeWeight_ne_zero (mass : A → ℝ) (X : Finset (Fin 2) → ℝ) (b c : A)
    (hb : mass b < X {0}) (hc : mass c < X {1}) :
    probeWeight mass X b c ≠ 0 := by
  unfold probeWeight
  rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr
    (add_pos (inv_pos.mpr (sub_pos.mpr hb)) (inv_pos.mpr (sub_pos.mpr hc))).ne'

/-- The measured complex four-point array determines the whole local
fusion tensor whenever the two channel factors do not cancel. -/
theorem fusion_eq_probed (offset scale : ℝ) (X : Finset (Fin 2) → ℝ) (a b c : A)
    (h : probeWeight (F.mass offset scale) X b c ≠ 0) :
    SpeciesTree.observe (F.speciesData offset scale X (F.neutralPreparation b c)) Finset.univ 0 a /
      probeWeight (F.mass offset scale) X b c = F.fusion a b c := by
  rw [neutral_four_point]
  exact mul_div_cancel_right₀ _ h

/-- Build the prediction solely from the masses, calibrated probe samples,
known internal virtualities, and the supplied external mode coordinates. -/
def dataFromNeutralProbe {m : ℕ} (mass : A → ℝ) (probeX : Finset (Fin 2) → ℝ)
    (read : A → A → A → ℂ) (X : Finset (Fin m) → ℝ) (external : ℕ → A → ℂ) :
    SpeciesTree.LocalData m A where
  external := external
  vertex _ _ _ a b c := read a b c / probeWeight mass probeX b c
  propagator S := diagonal fun a => ((X S-mass a : ℝ) : ℂ)⁻¹

/-- The data reconstructed by the signed four-point readings agree with the
frame data at all multiplicities. The supplied incoming vectors are in the
same labelled modal basis as the calibration. -/
theorem dataFromNeutralProbe_eq {m : ℕ} (offset scale : ℝ) (probeX : Finset (Fin 2) → ℝ)
    (read : A → A → A → ℂ)
    (hread : ∀ a b c, read a b c =
      SpeciesTree.observe (F.speciesData offset scale probeX (F.neutralPreparation b c)) Finset.univ 0 a)
    (hprobe : ∀ b c, probeWeight (F.mass offset scale) probeX b c ≠ 0)
    (X : Finset (Fin m) → ℝ) (external : ℕ → A → ℂ) :
    dataFromNeutralProbe (F.mass offset scale) probeX read X external =
      F.speciesData offset scale X (fun i => F.synth *ᵥ external i) := by
  have hvertex : (fun a b c => read a b c / probeWeight (F.mass offset scale) probeX b c) =
      F.fusion := by
    funext a b c
    rw [hread]
    exact fusion_eq_probed F offset scale probeX a b c (hprobe b c)
  have hext : (fun i => F.analyze *ᵥ (F.synth *ᵥ external i)) = external := by
    funext i
    rw [mulVec_mulVec, F.analyze_synth, one_mulVec]
  unfold dataFromNeutralProbe Frame.speciesData
  rw [hext]
  exact congrArg (fun vertex => SpeciesTree.LocalData.mk external (fun _ _ _ => vertex)
    (fun S => diagonal fun a => (F.denominator offset scale (X S) a)⁻¹)) hvertex

/-- One calibrated common-virtuality four-point array suffices to predict
every signed phase-read planar amplitude in this model, without access to
the site matrix, frame, or a neutral eigenbasis label. -/
theorem predict_all_multiplicities {m : ℕ} (offset scale : ℝ)
    (read : A → A → A → ℂ)
    (hread : ∀ a b c, read a b c = SpeciesTree.observe
      (F.speciesData (m := 2) offset scale (fun _ => probeVirtuality (F.mass offset scale))
        (F.neutralPreparation b c)) Finset.univ 0 a)
    (X : Finset (Fin m) → ℝ) (external : ℕ → A → ℂ) (a : A) :
    SpeciesTree.observe (dataFromNeutralProbe (F.mass offset scale)
      (fun _ => probeVirtuality (F.mass offset scale)) read X external) Finset.univ 0 a =
    SpeciesTree.observe (F.speciesData offset scale X (fun i => F.synth *ᵥ external i))
      Finset.univ 0 a := by
  rw [dataFromNeutralProbe_eq F offset scale _ read hread
    (fun b c => probeWeight_ne_zero _ _ b c (mass_lt_probeVirtuality _ _) (mass_lt_probeVirtuality _ _))]


/-- Two frames with the same measured masses and signed neutral-probe array
have identical planar amplitudes in the common labelled modal basis. -/
theorem phase_prediction_identifiable {Q : Matrix A A ℂ} (G : Frame Q)
    {m : ℕ} (offset scale : ℝ) (read : A → A → A → ℂ)
    (hmass : F.mass offset scale = G.mass offset scale)
    (hF : ∀ a b c, read a b c = SpeciesTree.observe
      (F.speciesData (m := 2) offset scale (fun _ => probeVirtuality (F.mass offset scale))
        (F.neutralPreparation b c)) Finset.univ 0 a)
    (hG : ∀ a b c, read a b c = SpeciesTree.observe
      (G.speciesData (m := 2) offset scale (fun _ => probeVirtuality (G.mass offset scale))
        (G.neutralPreparation b c)) Finset.univ 0 a)
    (X : Finset (Fin m) → ℝ) (external : ℕ → A → ℂ) (a : A) :
    SpeciesTree.observe (F.speciesData offset scale X (fun i => F.synth *ᵥ external i))
      Finset.univ 0 a =
    SpeciesTree.observe (G.speciesData offset scale X (fun i => G.synth *ᵥ external i))
      Finset.univ 0 a := by
  rw [← predict_all_multiplicities F offset scale read hF,
    ← predict_all_multiplicities G offset scale read hG, hmass]

end
end MarkovScattering.ChargedSpectrum.Sites


