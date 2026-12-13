-- Prove2me | Definitions.hex_83.hex_5b.Def_DVBranches
-- name    : DVBranches
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T02:41:05.042664+00:00
-- url     : https://prove2.me/theorems/835bc65d-79ad-592f-abd8-0e1095fd0980
-- title:
--   Controlled sums and entropy bounds for short blocks
-- statement:
--   Measuring the control decomposes a channel output into conditional states. For each word of control outcomes, regrouping the tensor factors leaves two active branch counts. The padding and reset channels give the desired short-block inequalities for every allowed count.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include Delayed.Proof.BranchSplit, Delayed.Proof.BranchTensor, Delayed.Proof.ComplementCoordinates, Delayed.Proof.OutputPadding.

import Definitions.hex_5d.hex_4c.Def_DVChannels
import Definitions.hex_56.hex_db.Def_DVCounting
import Definitions.hex_3d.hex_92.Def_DVEntropy
import Definitions.hex_1e.hex_83.Def_DVQuantum
import Definitions.hex_ec.hex_0f.Def_DVRational
import Definitions.hex_b7.hex_a2.Def_DVTables
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Block

section

/- Delayed.Proof.BranchSplit -/
/-!
# Two measured subspaces with different input dimensions

The two compressed inputs can have different sizes. Normalize them
separately. Trace preservation of the three channels gives the sum of
the probabilities, even when one branch has weight zero.
-/

set_option autoImplicit false
open Nonadditivity.Entropy Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open scoped NNReal Matrix ComplexOrder

namespace Delayed.Proof

variable {ι C B D κ η ξ : Type} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype κ] [Fintype η] [Fintype ξ]

private theorem unnormalized_pair [Nonempty ι] [Nonempty C]
    (E : KrausChannel ι D κ) (R : KrausChannel C D η) (σ : DensityMatrix D)
    (X : Matrix ι ι ℂ) (Y : Matrix C C ℂ) (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (he : σ.matrix = E.map X + R.map Y) {α : ℝ≥0} {s : ℝ}
    (hE : ∀ ρ, s ≤ renyiBits α (E.output ρ))
    (hR : ∀ ρ, s ≤ renyiBits α (R.output ρ)) :
    s ≤ renyiBits α σ := by
  have hs := σ.normalized
  rw [he, Matrix.trace_add, E.trace_map, R.trace_map] at hs
  have hs' : X.trace.re + Y.trace.re = 1 := congrArg Complex.re hs
  let p : Bool → ℝ := fun b => if b then X.trace.re else Y.trace.re
  let τ : Bool → DensityMatrix D := fun b =>
    if b then E.output (normalizePositive X hx) else R.output (normalizePositive Y hy)
  refine mixture_lower_bound σ τ p ?_ ?_ ?_ ?_
  · intro b
    cases b
    · exact positive_trace_re_nonneg Y hy
    · exact positive_trace_re_nonneg X hx
  · simp only [Fintype.sum_bool, p, if_true, Bool.false_eq_true, if_false]; exact hs'
  · simp only [Fintype.sum_bool, p, τ, if_true, Bool.false_eq_true, if_false, output_matrix,
      ← KrausChannel.map_smul, trace_smul_normalizePositive]
    exact he
  · intro b
    cases b
    · exact hR _
    · exact hE _

theorem branch_recover (A : KrausChannel B D ξ) (E : KrausChannel ι D κ)
    (R : KrausChannel C D η) (J : Matrix B ι ℂ) (K : Matrix B C ℂ)
    (hj : Jᴴ * J = 1) (ho : Kᴴ * J = 0)
    (h : ∀ X, A.map X = E.map (Jᴴ * X * J) + R.map (Kᴴ * X * K)) :
    E.outputs ⊆ A.outputs := by
  rintro _ ⟨ρ, rfl⟩
  refine ⟨(isometryChannel J hj).output ρ, ?_⟩
  apply DensityMatrix.ext
  have hi : ((isometryChannel J hj).output ρ).matrix = J * ρ.matrix * Jᴴ := by
    simp [isometryChannel, output_matrix, KrausChannel.map]
  rw [output_matrix, hi, h, ← Matrix.mul_assoc Jᴴ, ← Matrix.mul_assoc Jᴴ, hj,
    Matrix.one_mul, Matrix.mul_assoc, hj, Matrix.mul_one, ← Matrix.mul_assoc Kᴴ,
    ← Matrix.mul_assoc Kᴴ, ho, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul,
    R.map_zero, add_zero, output_matrix]

theorem branch_pair_bound_iff [Nonempty ι] [Nonempty C]
    (A : KrausChannel B D ξ) (E : KrausChannel ι D κ) (R : KrausChannel C D η)
    (J : Matrix B ι ℂ) (K : Matrix B C ℂ)
    (hj : Jᴴ * J = 1) (hk : Kᴴ * K = 1) (ho : Jᴴ * K = 0)
    (h : ∀ X, A.map X = E.map (Jᴴ * X * J) + R.map (Kᴴ * X * K))
    (α : ℝ≥0) (s : ℝ) :
    (∀ ρ, s ≤ renyiBits α (A.output ρ)) ↔
    (∀ ρ, s ≤ renyiBits α (E.output ρ)) ∧ (∀ ρ, s ≤ renyiBits α (R.output ρ)) := by
  constructor
  · intro ha
    have hm : ∀ ω ∈ A.outputs, s ≤ renyiBits α ω := by
      rintro _ ⟨ρ, rfl⟩
      exact ha ρ
    have ho' := congrArg Matrix.conjTranspose ho
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] at ho'
    exact ⟨fun ρ => hm _ (branch_recover A E R J K hj ho' h ⟨ρ, rfl⟩),
      fun ρ => hm _ (branch_recover A R E K J hk ho (fun X => (h X).trans (add_comm _ _))
        ⟨ρ, rfl⟩)⟩
  · rintro ⟨he, hr⟩ ρ
    exact unnormalized_pair E R _ _ _ (ρ.positive.conjTranspose_mul_mul_same J)
      (ρ.positive.conjTranspose_mul_mul_same K) (h ρ.matrix) he hr

end Delayed.Proof

end

section

/- Delayed.Proof.BranchTensor -/
/-!
# Selecting a branch in the presence of a second channel

Only the first input is compressed. No separability assumption is made
on the matrix entering the tensor product.
-/

set_option autoImplicit false
open Nonadditivity.Entropy Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open scoped Matrix Kronecker NNReal

namespace Delayed.Proof

variable {ι C B D κ η ξ μ ν ζ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C]
  [Fintype B] [DecidableEq B] [Fintype D] [Fintype κ] [Fintype η] [Fintype ξ]
  [Fintype μ] [DecidableEq μ] [Fintype ν] [Fintype ζ]

theorem branch_tensor_map (A : KrausChannel B D ξ) (E : KrausChannel ι D κ)
    (R : KrausChannel C D η) (J : Matrix B ι ℂ) (K : Matrix B C ℂ)
    (h : ∀ X, A.map X = E.map (Jᴴ * X * J) + R.map (Kᴴ * X * K))
    (H : KrausChannel μ ν ζ) (X : Matrix (B × μ) (B × μ) ℂ) :
    let I := (1 : Matrix μ μ ℂ)
    (A.tensor H).map X =
      (E.tensor H).map ((J ⊗ₖ I)ᴴ * X * (J ⊗ₖ I)) +
      (R.tensor H).map ((K ⊗ₖ I)ᴴ * X * (K ⊗ₖ I)) := by
  dsimp only
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hx hy =>
    simp only [KrausChannel.map_add, Matrix.mul_add, Matrix.add_mul, hx, hy]
    abel
  | h_std_basis i j c =>
    obtain ⟨a, u⟩ := i
    obtain ⟨b, v⟩ := j
    rw [← mul_one c, ← Matrix.single_kronecker_single]
    simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one, tensor_map, h, Matrix.add_kronecker]

variable [DecidableEq D] [DecidableEq ν]

theorem branch_tensor_bound_iff [Nonempty ι] [Nonempty C] [Nonempty μ]
    (A : KrausChannel B D ξ) (E : KrausChannel ι D κ) (R : KrausChannel C D η)
    (J : Matrix B ι ℂ) (K : Matrix B C ℂ)
    (hj : Jᴴ * J = 1) (hk : Kᴴ * K = 1) (ho : Jᴴ * K = 0)
    (h : ∀ X, A.map X = E.map (Jᴴ * X * J) + R.map (Kᴴ * X * K))
    (H : KrausChannel μ ν ζ) (α : ℝ≥0) (s : ℝ) :
    (∀ ρ, s ≤ renyiBits α ((A.tensor H).output ρ)) ↔
      (∀ ρ, s ≤ renyiBits α ((E.tensor H).output ρ)) ∧
      (∀ ρ, s ≤ renyiBits α ((R.tensor H).output ρ)) := by
  let I := (1 : Matrix μ μ ℂ)
  refine branch_pair_bound_iff _ _ _ (J ⊗ₖ I) (K ⊗ₖ I) ?_ ?_ ?_
    (branch_tensor_map A E R J K h H) α s
  all_goals
    simp only [I, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one, Matrix.one_mul, hj, hk, ho, Matrix.one_kronecker_one,
      Matrix.zero_kronecker]

end Delayed.Proof

end

section

/- Delayed.Proof.ComplementCoordinates -/
/-!
# Compression and complementary coordinate subspaces

Selecting columns of the identity gives the coordinate maps used in the
unitary extension. Compression selects the same rows and columns of the input.
-/

open scoped Matrix

namespace Delayed.Proof

variable {ι B C : Type} [Fintype B] [DecidableEq B]

/-- The formula also applies directly to a composite such as `e ∘ Sum.inl`. -/
theorem compress_matrix (e : ι → B) (X : Matrix B B ℂ) :
    let J := (1 : Matrix B B ℂ).submatrix id e
    Jᴴ * X * J = X.submatrix e e := by
  dsimp only
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
  have h : (1 : Matrix B B ℂ).submatrix e id * X = X.submatrix e id :=
    Matrix.one_submatrix_mul e (Equiv.refl B) X
  rw [h]
  exact Matrix.mul_submatrix_one (Equiv.refl B) e (X.submatrix e id)

theorem compress_single (e : ι ↪ B) (a b : B) :
    let J := (1 : Matrix B B ℂ).submatrix id e
    Jᴴ * Matrix.single a b (1 : ℂ) * J = (Matrix.single a b (1 : ℂ)).submatrix e e :=
  compress_matrix e (Matrix.single a b 1)

/-- A partition of the basis yields two orthogonal isometries whose range
projections sum to the identity. Either summand may be empty. -/
theorem complement_coordinates [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C]
    (e : ι ⊕ C ≃ B) :
    let J := (1 : Matrix B B ℂ).submatrix id (e ∘ Sum.inl)
    let K := (1 : Matrix B B ℂ).submatrix id (e ∘ Sum.inr)
    Jᴴ * J = 1 ∧ Kᴴ * K = 1 ∧ Jᴴ * K = 0 ∧ J * Jᴴ + K * Kᴴ = 1 := by
  have gram {α β : Type} (u : α → B) (v : β → B) :
      (1 : Matrix B B ℂ).submatrix u id * (1 : Matrix B B ℂ).submatrix id v =
        (1 : Matrix B B ℂ).submatrix u v :=
    Matrix.one_submatrix_mul u (Equiv.refl B) ((1 : Matrix B B ℂ).submatrix id v)
  dsimp only
  simp only [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one, gram]
  refine ⟨Matrix.submatrix_one _ (e.injective.comp Sum.inl_injective),
    Matrix.submatrix_one _ (e.injective.comp Sum.inr_injective), ?_, ?_⟩
  · ext i j
    simp
  · ext a b
    have h := e.sum_comp (fun i => (1 : Matrix B B ℂ) a i * (1 : Matrix B B ℂ) i b)
    rw [Fintype.sum_sum_type] at h
    exact h.trans (congrArg (fun M : Matrix B B ℂ => M a b)
      (Matrix.one_mul (1 : Matrix B B ℂ)))

end Delayed.Proof

end

section

/- Delayed.Proof.OutputPadding -/
/-!
# Zero padding of channel outputs

The same coordinate injection acts on every Kraus operator. It preserves
the original entries of the Choi matrix and adds only zero entries.
At every block length the padded output is an isometric image of the
original output, including for entangled inputs.
-/

open Nonadditivity.Channels Nonadditivity.Entropy Nonadditivity.RegularizedHolevo
open scoped Kronecker Matrix NNReal

namespace Delayed.Proof

/-- The matrix whose column `a` is the computational basis vector at `e a`. -/
noncomputable def outputInclusion {ο D : Type} [DecidableEq D] (e : ο ↪ D) :
    Matrix D ο ℂ :=
  (1 : Matrix D D ℂ).submatrix id e

theorem outputInclusion_isometry {ο D : Type} [DecidableEq ο] [Fintype D]
    [DecidableEq D] (e : ο ↪ D) :
    (outputInclusion e)ᴴ * outputInclusion e = 1 := by
  rw [outputInclusion, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
    ← Matrix.submatrix_mul _ _ e id e Function.bijective_id,
    Matrix.one_mul, Matrix.submatrix_one_embedding]

variable {ι ο D κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
  [Fintype D] [DecidableEq D] [Fintype κ]

/-- Embed a channel's output in the coordinates selected by `e`. -/
noncomputable def padOutput (T : KrausChannel ι ο κ) (e : ο ↪ D) : KrausChannel ι D κ where
  kraus k := outputInclusion e * T.kraus k
  complete := by
    have h (k : κ) : (outputInclusion e * T.kraus k)ᴴ * (outputInclusion e * T.kraus k) =
        (T.kraus k)ᴴ * T.kraus k := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (outputInclusion e)ᴴ, outputInclusion_isometry, Matrix.one_mul]
    simp only [h, T.complete]

theorem padOutput_map (T : KrausChannel ι ο κ) (e : ο ↪ D) (X : Matrix ι ι ℂ) :
    (padOutput T e).map X = outputInclusion e * T.map X * (outputInclusion e)ᴴ := by
  simp only [KrausChannel.map, padOutput, Matrix.conjTranspose_mul, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_assoc]

theorem padOutput_map_apply (T : KrausChannel ι ο κ) (e : ο ↪ D) (X : Matrix ι ι ℂ)
    (a b : ο) : (padOutput T e).map X (e a) (e b) = T.map X a b := by
  rw [padOutput_map]
  simp [Matrix.mul_apply, outputInclusion, Matrix.one_apply]

theorem padOutput_map_eq_zero (T : KrausChannel ι ο κ) (e : ο ↪ D) (X : Matrix ι ι ℂ)
    (a b : D) (h : a ∉ Set.range e ∨ b ∉ Set.range e) :
    (padOutput T e).map X a b = 0 := by
  have hz (d : D) (hd : d ∉ Set.range e) (k : ο) : outputInclusion e d k = 0 := by
    have hdk : d ≠ e k := fun heq => hd ⟨k, heq.symm⟩
    simp only [outputInclusion, Matrix.submatrix_apply, id_eq, Matrix.one_apply, if_neg hdk]
  rw [padOutput_map]
  rcases h with ha | hb
  · simp [Matrix.mul_apply, hz a ha]
  · simp [Matrix.mul_apply, hz b hb]

theorem padOutput_rational (T : KrausChannel ι ο κ) (e : ο ↪ D)
    (hT : ∀ i j a b, T.map (Matrix.single i j 1) a b ∈ rationalEntries)
    (i j : ι) (a b : D) :
    (padOutput T e).map (Matrix.single i j 1) a b ∈ rationalEntries := by
  by_cases hout : a ∉ Set.range e ∨ b ∉ Set.range e
  · rw [padOutput_map_eq_zero _ _ _ _ _ hout]
    exact rationalEntries.zero_mem
  push Not at hout
  obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := hout
  rw [padOutput_map_apply]
  exact hT i j u v

/-- Apply the same coordinate injection to each of the `j+1` output factors. -/
def outputPowerEmbedding {ο D : Type} (e : ο ↪ D) : (j : ℕ) →
    PositiveTensorIndex ο j ↪ PositiveTensorIndex D j
  | 0 => e
  | j + 1 => (outputPowerEmbedding e j).prodMap e

private theorem outputInclusion_prodMap {ο₁ ο₂ D₁ D₂ : Type}
    [DecidableEq D₁] [DecidableEq D₂] (e : ο₁ ↪ D₁) (f : ο₂ ↪ D₂) :
    outputInclusion (e.prodMap f) = outputInclusion e ⊗ₖ outputInclusion f :=
  congrArg (fun M : Matrix (D₁ × D₂) (D₁ × D₂) ℂ => M.submatrix id (e.prodMap f))
    Matrix.one_kronecker_one.symm

theorem padOutput_power (T : KrausChannel ι ο κ) (e : ο ↪ D) (j : ℕ) :
    positiveTensorPower (padOutput T e) j =
      padOutput (positiveTensorPower T j) (outputPowerEmbedding e j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [positiveTensorPower, ih, outputPowerEmbedding]
    apply KrausChannel.ext
    funext k
    simp only [KrausChannel.tensor, padOutput, Matrix.mul_kronecker_mul]
    exact congrArg (· * ((positiveTensorPower T j).kraus k.1 ⊗ₖ T.kraus k.2))
      (outputInclusion_prodMap (outputPowerEmbedding e j) e).symm

/-- Padding preserves all Rényi orders, including zero and one, on every joint input. -/
theorem renyi_padOutput_power (T : KrausChannel ι ο κ) (e : ο ↪ D) (j : ℕ) (α : ℝ≥0)
    (ρ : DensityMatrix (PositiveTensorIndex ι j)) :
    renyiBits α ((positiveTensorPower (padOutput T e) j).output ρ) =
      renyiBits α ((positiveTensorPower T j).output ρ) := by
  rw [padOutput_power]
  exact renyiBits_embedding α _ _ (outputInclusion (outputPowerEmbedding e j))
    (outputInclusion_isometry _) (padOutput_map _ _ ρ.matrix)

end Delayed.Proof

end

section

/- Delayed.Proof.PadTable -/
/-!
# Extending the output basis

Each output block occupies the first coordinates of the larger matrix.
The old table is queried only inside that block.
-/

open Nonadditivity.Channels

namespace Delayed.Proof

def padTable (d e D : ℕ) (c : QTable) : QTable :=
  tablePack d D fun i j a b =>
    if a < e ∧ b < e then tableGet c i j a b else entryZero

open Primrec in
theorem padTable_rec {α : Type} [Primcodable α] {d e D : α → ℕ} {c : α → QTable}
    (hd : Primrec d) (he : Primrec e) (hD : Primrec D) (hc : Primrec c) :
    Primrec fun z => padTable (d z) (e z) (D z) (c z) := by
  unfold padTable
  refine tablePack_rec hd hD ?_
  let X := (((α × ℕ) × ℕ) × ℕ) × ℕ
  have hz : Primrec (fun x : X => x.1.1.1.1) := fst.comp (fst.comp (fst.comp fst))
  have ha : Primrec (fun x : X => x.1.2) := snd.comp fst
  have h := he.comp hz
  exact Primrec.ite ((nat_lt.comp ha h).and (nat_lt.comp snd h))
    (tableGet_rec (hc.comp hz) (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst))
      ha snd) (const entryZero)

variable {ι ο κ : Type} {d e D : ℕ}

def basisInclusion (O : ο ≃ Fin e) (he : e ≤ D) : ο ↪ Fin D :=
  O.toEmbedding.trans (Fin.castLEEmb he)

theorem basisInclusion_mem (O : ο ≃ Fin e) (he : e ≤ D) (a : Fin D) :
    a ∈ Set.range (basisInclusion O he) ↔ a.val < e := by
  constructor
  · rintro ⟨x, rfl⟩
    exact (O x).isLt
  · intro ha
    refine ⟨O.symm ⟨a.val, ha⟩, Fin.ext ?_⟩
    exact congrArg (fun x : Fin e => x.val) (O.apply_symm_apply ⟨a.val, ha⟩)

theorem BasisTable.padOutput [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
    [Fintype κ] {T : KrausChannel ι ο κ} {I : ι ≃ Fin d} {O : ο ≃ Fin e} {c : QTable}
    (h : BasisTable T I O c) (he : e ≤ D) :
    BasisTable (padOutput T (basisInclusion O he)) I (Equiv.refl _) (padTable d e D c) := by
  intro i j a b
  rw [padTable, tableGet_pack, Equiv.refl_apply, Equiv.refl_apply]
  by_cases hab : a.val < e ∧ b.val < e
  · rw [if_pos hab]
    obtain ⟨x, rfl⟩ := (basisInclusion_mem O he a).2 hab.1
    obtain ⟨y, rfl⟩ := (basisInclusion_mem O he b).2 hab.2
    rw [padOutput_map_apply]
    exact h i j x y
  · rw [if_neg hab, entryVal_zero]
    apply padOutput_map_eq_zero
    rw [basisInclusion_mem, basisInclusion_mem]
    exact not_and_or.mp hab

end Delayed.Proof

end

section

/- Delayed.Proof.ResetChannel -/
/-!
# Discarding an input and preparing a fixed state

Use the same preparation for every basis label. The Choi decomposition
provides a finite Kraus family even when the prepared state is singular.
-/

open Nonadditivity.Channels Nonadditivity.Entropy QIT.MatrixMap

namespace Delayed.Proof

/-- A finite Kraus family realizes the reset map on every matrix. -/
theorem exists_reset_channel {D : Type} [Fintype D] [DecidableEq D]
    (ι : Type) [Fintype ι] [DecidableEq ι] (σ : DensityMatrix D) :
    ∃ R : KrausChannel ι D (ι × D), ∀ X, R.map X = X.trace • σ.matrix := by
  let ω : QIT.State D := ⟨σ.matrix, σ.positive, σ.normalized⟩
  let Φ := QIT.Channel.prepare (fun _ : ι => ω)
  obtain ⟨K, hK⟩ := exists_kraus_of_choi_psd Φ.map Φ.completelyPositive
  have ht : IsTracePreserving (ofKraus K) := by
    rw [← hK]
    exact Φ.tracePreserving
  have hc : ∑ k, (K k).conjTranspose * K k = 1 := by
    simpa only [krausAdjoint, Matrix.mul_one] using!
      krausAdjoint_one_of_tracePreserving K ht
  refine ⟨⟨K, hc⟩, ?_⟩
  intro X
  change ofKraus K X = X.trace • σ.matrix
  rw [← hK]
  change (∑ i, X i i • σ.matrix) = (∑ i, X i i) • σ.matrix
  rw [Finset.sum_smul]

/-- Rationality of the uniform reset depends only on its action on matrix units. -/
theorem reset_uniform_rational {ι ο κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ο] [DecidableEq ο] [Nonempty ο] [Fintype κ] (R : KrausChannel ι ο κ)
    (hR : ∀ X, R.map X = X.trace • (maximallyMixed ο).matrix) (i j : ι) (a b : ο) :
    R.map (Matrix.single i j 1) a b ∈ rationalEntries := by
  rw [hR]
  by_cases h : i = j
  · subst j
    rw [Matrix.trace_single_eq_same, one_smul]
    have hu : ((1 / (Fintype.card ο : ℝ) : ℝ) : ℂ) ∈ rationalEntries := by
      simpa using! rationalEntries.algebraMap_mem (1 / (Fintype.card ο : ℚ))
    simp only [maximallyMixed, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split
    · rwa [mul_one]
    · rw [mul_zero]
      exact rationalEntries.zero_mem
  · rw [Matrix.trace_single_eq_of_ne _ _ _ h, zero_smul]
    exact rationalEntries.zero_mem

end Delayed.Proof

end

section

/- Delayed.Proof.ResetTensor -/
/-!
# A reset on one input of a joint channel

The reset produces its fixed state in tensor product with the output
on the remaining marginal. The marginal need not be pure.
-/

set_option autoImplicit false
open Nonadditivity.Entropy Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open scoped Matrix Kronecker NNReal

namespace Delayed.Proof

variable {C D η μ ν ζ : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Fintype η] [Fintype μ] [DecidableEq μ] [Fintype ν] [Fintype ζ]

theorem reset_tensor_map (R : KrausChannel C D η) (γ : DensityMatrix D)
    (hR : ∀ X, R.map X = X.trace • γ.matrix) (H : KrausChannel μ ν ζ)
    (X : Matrix (C × μ) (C × μ) ℂ) :
    (R.tensor H).map X = γ.matrix ⊗ₖ
      H.map ((controlled (fun _ : C => (identity : KrausChannel μ μ Unit))).map X) := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hx hy =>
    simp only [KrausChannel.map_add, hx, hy, Matrix.kronecker_add]
  | h_std_basis i j c =>
    obtain ⟨a, i⟩ := i
    obtain ⟨b, j⟩ := j
    rw [← mul_one c, ← Matrix.single_kronecker_single, tensor_map, hR, controlled_map]
    simp only [identity_map, selector_tensor, ← Finset.sum_smul, KrausChannel.map_smul,
      Matrix.smul_kronecker, Matrix.kronecker_smul]
    rfl

variable [DecidableEq ν]

theorem reset_tensor_output (R : KrausChannel C D η) (γ : DensityMatrix D)
    (hR : ∀ X, R.map X = X.trace • γ.matrix) (H : KrausChannel μ ν ζ)
    (ρ : DensityMatrix (C × μ)) :
    ∃ τ, (R.tensor H).output ρ = γ.tensor (H.output τ) := by
  refine ⟨(controlled (fun _ : C => (identity : KrausChannel μ μ Unit))).output ρ, ?_⟩
  exact DensityMatrix.ext (reset_tensor_map R γ hR H ρ.matrix)

/-- One attainable output of no larger entropy suffices for the comparison. -/
theorem reset_tensor_bound {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (E : KrausChannel ι D κ) (R : KrausChannel C D η) (γ : DensityMatrix D)
    (hR : ∀ X, R.map X = X.trace • γ.matrix) (H : KrausChannel μ ν ζ)
    {α : ℝ≥0} {s : ℝ} (hγ : ∃ σ, renyiBits α (E.output σ) ≤ renyiBits α γ)
    (he : ∀ ρ, s ≤ renyiBits α ((E.tensor H).output ρ)) (ρ : DensityMatrix (C × μ)) :
    s ≤ renyiBits α ((R.tensor H).output ρ) := by
  obtain ⟨σ, hσ⟩ := hγ
  obtain ⟨τ, hτ⟩ := reset_tensor_output R γ hR H ρ
  have h := he (σ.tensor τ)
  rw [tensor_output, renyiBits_tensor] at h
  rw [hτ, renyiBits_tensor]
  exact h.trans (add_le_add hσ le_rfl)

end Delayed.Proof

end

section

/- Delayed.Proof.SidePadding -/
/-!
# Padding one output of a tensor product

The second channel is arbitrary. All equalities hold on each joint input,
so they also apply when the input is entangled across the two channels.
-/

open Nonadditivity Nonadditivity.Channels Nonadditivity.Entropy
open scoped Kronecker NNReal

namespace Delayed.Proof

variable {ι ο κ μ ν η D : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
  [Fintype κ] [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]
  [Fintype D] [DecidableEq D]

/-- Padding on the first output is a coordinate injection on the joint output. -/
theorem pad_tensor_eq (E : KrausChannel ι ο κ) (e : ο ↪ D) (H : KrausChannel μ ν η) :
    (padOutput E e).tensor H = padOutput (E.tensor H) (e.prodMap (.refl ν)) := by
  have he : outputInclusion (e.prodMap (.refl ν)) =
      outputInclusion e ⊗ₖ (1 : Matrix ν ν ℂ) :=
    congrArg (fun M : Matrix (D × ν) (D × ν) ℂ => M.submatrix id (e.prodMap (.refl ν)))
      Matrix.one_kronecker_one.symm
  apply KrausChannel.ext
  funext k
  change (outputInclusion e * E.kraus k.1) ⊗ₖ H.kraus k.2 =
    outputInclusion (e.prodMap (.refl ν)) * (E.kraus k.1 ⊗ₖ H.kraus k.2)
  rw [he, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem renyi_pad_tensor (E : KrausChannel ι ο κ) (e : ο ↪ D) (H : KrausChannel μ ν η)
    (α : ℝ≥0) (ρ : DensityMatrix (ι × μ)) :
    renyiBits α (((padOutput E e).tensor H).output ρ) =
      renyiBits α ((E.tensor H).output ρ) := by
  rw [pad_tensor_eq]
  exact renyiBits_embedding α _ _ (outputInclusion (e.prodMap (.refl ν)))
    (outputInclusion_isometry _) (padOutput_map _ _ ρ.matrix)

theorem pad_tensor_bound (E : KrausChannel ι ο κ) (e : ο ↪ D) (H : KrausChannel μ ν η)
    (α : ℝ≥0) (s : ℝ) :
    (∀ ρ, s ≤ renyiBits α (((padOutput E e).tensor H).output ρ)) ↔
      (∀ ρ, s ≤ renyiBits α ((E.tensor H).output ρ)) := by
  simp only [renyi_pad_tensor]

variable (L : Type) [Fintype L] [DecidableEq L] [Nonempty L]

/-- After regrouping, the uniform register factors out of the full output state. -/
theorem flat_tensor_output (E : KrausChannel ι ο κ) (H : KrausChannel μ ν η)
    (ρ : DensityMatrix (ι × μ)) :
    (((prependFlat L E).tensor H).output ρ).reindex (Equiv.prodAssoc L ο ν) =
      (maximallyMixed L).tensor ((E.tensor H).output ρ) := by
  let e := Equiv.prodAssoc L ο ν
  have h (X : Matrix (ι × μ) (ι × μ) ℂ) :
      Matrix.reindex e e (((prependFlat L E).tensor H).map X) =
        (maximallyMixed L).matrix ⊗ₖ (E.tensor H).map X := by
    induction X using Matrix.induction_on' with
    | h_zero => simp
    | h_add X Y hx hy =>
      have hadd (A B : Matrix ((L × ο) × ν) ((L × ο) × ν) ℂ) :
          Matrix.reindex e e (A + B) = Matrix.reindex e e A + Matrix.reindex e e B := rfl
      rw [KrausChannel.map_add, KrausChannel.map_add, hadd, hx, hy, Matrix.kronecker_add]
    | h_std_basis x y c =>
      obtain ⟨i, a⟩ := x
      obtain ⟨j, b⟩ := y
      rw [← mul_one c, ← Matrix.single_kronecker_single, KrausChannel.tensor_map,
        KrausChannel.tensor_map, prependFlat_map]
      exact Matrix.kronecker_assoc _ _ _
  exact DensityMatrix.ext (h ρ.matrix)

theorem renyi_flat_tensor (E : KrausChannel ι ο κ) (H : KrausChannel μ ν η)
    (α : ℝ≥0) (ρ : DensityMatrix (ι × μ)) :
    renyiBits α (((prependFlat L E).tensor H).output ρ) =
      Scalar.log2 (Fintype.card L) + renyiBits α ((E.tensor H).output ρ) := by
  rw [← renyiBits_reindex _ _ (Equiv.prodAssoc L ο ν), flat_tensor_output,
    renyiBits_tensor, renyiBits_uniform]

theorem flat_tensor_bound (E : KrausChannel ι ο κ) (H : KrausChannel μ ν η)
    (α : ℝ≥0) (s : ℝ) :
    (∀ ρ, s ≤ renyiBits α (((prependFlat L E).tensor H).output ρ)) ↔
      (∀ ρ, s - Scalar.log2 (Fintype.card L) ≤ renyiBits α ((E.tensor H).output ρ)) := by
  simp only [renyi_flat_tensor, sub_le_iff_le_add']

end Delayed.Proof

end

section

/- Delayed.Proof.SumChannel -/
/-!
# Choosing between two input spaces

The direct sum is measured in its two summands. Each branch has its own
input and Kraus indices, and the common output carries no branch label.
-/

open Nonadditivity.Channels
open scoped Matrix

namespace Delayed.Proof

variable {ι D κ : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [Fintype κ]

private theorem branch_complete {B : Type} (E : KrausChannel ι D κ) (J : Matrix B ι ℂ) :
    ∑ k, (E.kraus k * Jᴴ)ᴴ * (E.kraus k * Jᴴ) = J * Jᴴ := by
  calc
    _ = J * (∑ k, (E.kraus k)ᴴ * E.kraus k) * Jᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    _ = _ := by rw [E.complete, Matrix.mul_one]

private theorem branch_map {B : Type} [Fintype B] [DecidableEq B] (E : KrausChannel ι D κ)
    (e : ι → B) (X : Matrix B B ℂ) :
    let J := (1 : Matrix B B ℂ).submatrix id e
    ∑ k, (E.kraus k * Jᴴ) * X * (E.kraus k * Jᴴ)ᴴ = E.map (X.submatrix e e) := by
  dsimp only
  rw [← compress_matrix e X]
  simp only [KrausChannel.map, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

variable {C η : Type} [Fintype C] [DecidableEq C] [Fintype η]

/-- Measure the two complementary input subspaces, apply the selected channel,
and discard the measurement result. -/
noncomputable def sumChannel (E : KrausChannel ι D κ) (R : KrausChannel C D η) :
    KrausChannel (ι ⊕ C) D (κ ⊕ η) :=
  let J := (1 : Matrix (ι ⊕ C) (ι ⊕ C) ℂ).submatrix id Sum.inl
  let K := (1 : Matrix (ι ⊕ C) (ι ⊕ C) ℂ).submatrix id Sum.inr
  { kraus := Sum.elim (fun k => E.kraus k * Jᴴ) (fun l => R.kraus l * Kᴴ)
    complete := by
      rw [Fintype.sum_sum_type]
      exact (congrArg₂ (· + ·) (branch_complete E J) (branch_complete R K)).trans
        (complement_coordinates (Equiv.refl (ι ⊕ C))).2.2.2 }

theorem sumChannel_map (E : KrausChannel ι D κ) (R : KrausChannel C D η)
    (X : Matrix (ι ⊕ C) (ι ⊕ C) ℂ) :
    (sumChannel E R).map X =
      E.map (X.submatrix Sum.inl Sum.inl) + R.map (X.submatrix Sum.inr Sum.inr) := by
  rw [KrausChannel.map, Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (branch_map E Sum.inl X) (branch_map R Sum.inr X)

theorem sumChannel_single (E : KrausChannel ι D κ) (R : KrausChannel C D η)
    (x y : ι ⊕ C) :
    (sumChannel E R).map (Matrix.single x y 1) =
      match x, y with
      | .inl i, .inl j => E.map (Matrix.single i j 1)
      | .inr u, .inr v => R.map (Matrix.single u v 1)
      | _, _ => 0 := by
  have hl : (Matrix.single x y (1 : ℂ)).submatrix Sum.inl Sum.inl =
      match x, y with
      | .inl i, .inl j => Matrix.single i j 1
      | _, _ => 0 := by
    cases x <;> cases y <;> ext i j : 1 <;> simp [Matrix.single_apply]
  have hr : (Matrix.single x y (1 : ℂ)).submatrix Sum.inr Sum.inr =
      match x, y with
      | .inr u, .inr v => Matrix.single u v 1
      | _, _ => 0 := by
    cases x <;> cases y <;> ext i j : 1 <;> simp [Matrix.single_apply]
  rw [sumChannel_map, hl, hr]
  cases x <;> cases y <;> simp

theorem sumChannel_rational (E : KrausChannel ι D κ) (R : KrausChannel C D η)
    (hE : ∀ i j a b, E.map (Matrix.single i j 1) a b ∈ rationalEntries)
    (hR : ∀ i j a b, R.map (Matrix.single i j 1) a b ∈ rationalEntries)
    (i j : ι ⊕ C) (a b : D) :
    (sumChannel E R).map (Matrix.single i j 1) a b ∈ rationalEntries := by
  rw [sumChannel_single]
  rcases i with i | u <;> rcases j with j | v
  · exact hE i j a b
  · exact rationalEntries.zero_mem
  · exact rationalEntries.zero_mem
  · exact hR u v a b

end Delayed.Proof

end

section

/- Delayed.Proof.SumBounds -/
/-!
# Entropy bounds for a sum channel with a second input

A common bound on the two branches is equivalent to the bound on their
direct sum. A reset branch contributes exactly its fixed output entropy,
even when the two inputs are entangled.
-/

open Nonadditivity.Entropy Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open scoped NNReal

namespace Delayed.Proof

variable {ι C D κ η μ ν ζ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C] [Nonempty C]
  [Fintype D] [DecidableEq D] [Fintype κ] [Fintype η]
  [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype ζ]

theorem sum_tensor_bound [Nonempty ι] [Nonempty μ] (E : KrausChannel ι D κ)
    (R : KrausChannel C D η) (H : KrausChannel μ ν ζ) (α : ℝ≥0) (s : ℝ) :
    (∀ ρ, s ≤ renyiBits α (((sumChannel E R).tensor H).output ρ)) ↔
      (∀ ρ, s ≤ renyiBits α ((E.tensor H).output ρ)) ∧
      (∀ ρ, s ≤ renyiBits α ((R.tensor H).output ρ)) := by
  let I := (1 : Matrix (ι ⊕ C) (ι ⊕ C) ℂ)
  obtain ⟨hj, hk, ho, _⟩ := complement_coordinates (Equiv.refl (ι ⊕ C))
  refine branch_tensor_bound_iff (sumChannel E R) E R
    (I.submatrix id Sum.inl) (I.submatrix id Sum.inr) hj hk ho ?_ H α s
  intro X
  rw [sumChannel_map, compress_matrix Sum.inl, compress_matrix Sum.inr]

theorem reset_side_bound (R : KrausChannel C D η) (γ : DensityMatrix D)
    (hR : ∀ X, R.map X = X.trace • γ.matrix) (H : KrausChannel μ ν ζ) (α : ℝ≥0) (s : ℝ) :
    (∀ ρ, s ≤ renyiBits α ((R.tensor H).output ρ)) ↔
      (∀ ρ, s - renyiBits α γ ≤ renyiBits α (H.output ρ)) := by
  constructor
  · intro h τ
    have hγ : R.output (maximallyMixed C) = γ := by
      apply DensityMatrix.ext
      rw [output_matrix, hR, (maximallyMixed C).normalized, one_smul]
    have ht := h ((maximallyMixed C).tensor τ)
    rw [tensor_output, hγ, renyiBits_tensor] at ht
    exact sub_le_iff_le_add'.mpr ht
  · intro h ρ
    obtain ⟨τ, hτ⟩ := reset_tensor_output R γ hR H ρ
    rw [hτ, renyiBits_tensor]
    exact sub_le_iff_le_add'.mp (h τ)

end Delayed.Proof

end

section

/- Delayed.Proof.SumTable -/
/-!
# Measuring the input summand

The first input space occupies the initial segment of the joint basis.
Off-diagonal blocks vanish under the measurement.
-/

open Nonadditivity.Channels

namespace Delayed.Proof

def sumTable (d d' e : ℕ) (c c' : QTable) : QTable :=
  tablePack (d + d') e fun i j a b =>
    if i < d then
      if j < d then tableGet c i j a b else entryZero
    else
      if j < d then entryZero else tableGet c' (i - d) (j - d) a b

open Primrec in
theorem sumTable_rec {α : Type} [Primcodable α] {d d' e : α → ℕ} {c c' : α → QTable}
    (hd : Primrec d) (hd' : Primrec d') (he : Primrec e) (hc : Primrec c) (hc' : Primrec c') :
    Primrec fun z => sumTable (d z) (d' z) (e z) (c z) (c' z) := by
  unfold sumTable
  refine tablePack_rec (nat_add.comp hd hd') he ?_
  let X := (((α × ℕ) × ℕ) × ℕ) × ℕ
  have hz : Primrec (fun x : X => x.1.1.1.1) := fst.comp (fst.comp (fst.comp fst))
  have hi : Primrec (fun x : X => x.1.1.1.2) := snd.comp (fst.comp (fst.comp fst))
  have hj : Primrec (fun x : X => x.1.1.2) := snd.comp (fst.comp fst)
  have ha : Primrec (fun x : X => x.1.2) := snd.comp fst
  have h := hd.comp hz
  exact Primrec.ite (nat_lt.comp hi h)
    (Primrec.ite (nat_lt.comp hj h) (tableGet_rec (hc.comp hz) hi hj ha snd) (const entryZero))
    (Primrec.ite (nat_lt.comp hj h) (const entryZero)
      (tableGet_rec (hc'.comp hz) (nat_sub.comp hi h) (nat_sub.comp hj h) ha snd))

variable {ι μ ο κ η : Type} {d d' e : ℕ}

def sumNumber (I : ι ≃ Fin d) (J : μ ≃ Fin d') : ι ⊕ μ ≃ Fin (d + d') :=
  (I.sumCongr J).trans finSumFinEquiv

theorem BasisTable.sum [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    [Fintype ο] [Fintype κ] [Fintype η]
    {T : KrausChannel ι ο κ} {S : KrausChannel μ ο η}
    {I : ι ≃ Fin d} {J : μ ≃ Fin d'} {O : ο ≃ Fin e} {c c' : QTable}
    (h : BasisTable T I O c) (h' : BasisTable S J O c') :
    BasisTable (sumChannel T S) (sumNumber I J) O (sumTable d d' e c c') := by
  intro i j a b
  rw [sumChannel_single, sumTable, tableGet_pack]
  cases i <;> cases j <;> simp [sumNumber, entryVal_zero]
  · exact h _ _ a b
  · exact h' _ _ a b

end Delayed.Proof

end

section

/- Delayed.Proof.BranchTable -/
/-!
# A uniform table for the three branches

Each branch uses the initial segment of a single output basis. Measuring
the input summand eliminates all cross terms and leaves no output label.
-/

open Nonadditivity Nonadditivity.Entropy Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open scoped NNReal

namespace Delayed.Proof

def resetTable (m : ℕ) : QTable :=
  tablePack 1 m fun _ _ => mixedEntry m

def branchTable (d t a b k o l u : ℕ) (c c' : QTable) : QTable :=
  sumTable 1 (k + l) (2 ^ d) (padTable 1 (2 ^ t) (2 ^ d) (resetTable (2 ^ t)))
    (sumTable k l (2 ^ d)
      (padTable k (2 ^ a * o) (2 ^ d) (flatTable k o (2 ^ a) c))
      (padTable l (2 ^ b * u) (2 ^ d) (flatTable l u (2 ^ b) c')))

section
open Primrec
variable {α : Type} [Primcodable α]

theorem resetTable_rec {m : α → ℕ} (hm : Primrec m) :
    Primrec fun z => resetTable (m z) := by
  unfold resetTable
  refine tablePack_rec (const 1) hm ?_
  exact mixedEntry_rec (hm.comp (fst.comp (fst.comp (fst.comp fst)))) (snd.comp fst) snd

theorem branchTable_rec {d t a b k o l u : α → ℕ} {c c' : α → QTable}
    (hd : Primrec d) (ht : Primrec t) (ha : Primrec a) (hb : Primrec b)
    (hk : Primrec k) (ho : Primrec o) (hl : Primrec l) (hu : Primrec u)
    (hc : Primrec c) (hc' : Primrec c') :
    Primrec fun z => branchTable (d z) (t z) (a z) (b z) (k z) (o z) (l z) (u z) (c z) (c' z) := by
  have hd' := tableDimPow_rec.comp (const 2) hd
  have ht' := tableDimPow_rec.comp (const 2) ht
  have ha' := tableDimPow_rec.comp (const 2) ha
  have hb' := tableDimPow_rec.comp (const 2) hb
  exact sumTable_rec (const 1) (nat_add.comp hk hl) hd'
    (padTable_rec (const 1) ht' hd' (resetTable_rec ht'))
    (sumTable_rec hk hl hd'
      (padTable_rec hk (nat_mul.comp ha' ho) hd' (flatTable_rec hk ho ha' hc))
      (padTable_rec hl (nat_mul.comp hb' hu) hd' (flatTable_rec hl hu hb' hc')))

end

theorem reset_basis_table {m : ℕ} [Nonempty (Fin m)] {κ : Type} [Fintype κ]
    (R : KrausChannel Unit (Fin m) κ)
    (hR : ∀ X, R.map X = X.trace • (maximallyMixed (Fin m)).matrix) :
    BasisTable R finOneEquiv.symm (Equiv.refl _) (resetTable m) := by
  rintro ⟨⟩ ⟨⟩ a b
  rw [hR, Matrix.trace_single_eq_same, one_smul, resetTable, tableGet_pack, mixedEntry_val]

variable {κ μ ν η : Type} [Fintype κ] [Fintype μ] [DecidableEq μ]
  [Fintype ν] [DecidableEq ν] [Fintype η]
  {k o l u : ℕ} [Nonempty (Fin k)] [Nonempty μ]

theorem three_branches_table (P : KrausChannel (Fin k) (Fin o) κ) (Q : KrausChannel μ ν η)
    (d t a b : ℕ) (iQ : μ ≃ Fin l) (oQ : ν ≃ Fin u) (c c' : QTable)
    (hP : TableFor P c) (hQ : BasisTable Q iQ oQ c')
    (ht : 2 ^ t ≤ 2 ^ d) (ha : 2 ^ a * o ≤ 2 ^ d) (hb : 2 ^ b * u ≤ 2 ^ d) :
    ∃ (n : ℕ) (E : KrausChannel (Unit ⊕ (Fin k ⊕ μ)) (Fin (2 ^ d)) (Fin n)),
      (∃ input : (Unit ⊕ (Fin k ⊕ μ)) ≃ Fin (1 + (k + l)),
        BasisTable E input (Equiv.refl _) (branchTable d t a b k o l u c c')) ∧
      ∀ {X Y Z : Type} [Fintype X] [DecidableEq X] [Nonempty X]
        [Fintype Y] [DecidableEq Y] [Fintype Z] (H : KrausChannel X Y Z) (α : ℝ≥0) (s : ℝ),
        (∀ ρ, s ≤ renyiBits α ((E.tensor H).output ρ)) ↔
          (∀ ρ, s - (t : ℝ) ≤ renyiBits α (H.output ρ)) ∧
          (∀ ρ, s - (a : ℝ) ≤ renyiBits α ((P.tensor H).output ρ)) ∧
          (∀ ρ, s - (b : ℝ) ≤ renyiBits α ((Q.tensor H).output ρ)) := by
  obtain ⟨R, hR⟩ := exists_reset_channel Unit (maximallyMixed (Fin (2 ^ t)))
  let v := basisInclusion (prodNumber (Equiv.refl (Fin (2 ^ a))) (Equiv.refl (Fin o))) ha
  let w := basisInclusion (prodNumber (Equiv.refl (Fin (2 ^ b))) oQ) hb
  let E := sumChannel (padOutput R (basisInclusion (Equiv.refl _) ht)) (sumChannel
    (padOutput (prependFlat (Fin (2 ^ a)) P) v) (padOutput (prependFlat (Fin (2 ^ b)) Q) w))
  let f := Fintype.equivFin ((Unit × Fin (2 ^ t)) ⊕ ((Fin (2 ^ a) × κ) ⊕ (Fin (2 ^ b) × η)))
  refine ⟨_, E.reindexKraus f, ⟨sumNumber finOneEquiv.symm (sumNumber (Equiv.refl _) iQ), ?_⟩, ?_⟩
  · have hr := (reset_basis_table R hR).padOutput ht
    have hp := (hP.basis.prependFlat (Equiv.refl (Fin (2 ^ a)))).padOutput ha
    have hq := (hQ.prependFlat (Equiv.refl (Fin (2 ^ b)))).padOutput hb
    intro i j x y
    rw [reindexKraus_map]
    exact hr.sum (hp.sum hq) i j x y
  · intro X Y Z _ _ _ _ _ _ H α s
    have he (ρ) : ((E.reindexKraus f).tensor H).output ρ = (E.tensor H).output ρ :=
      DensityMatrix.ext (map_eq_of_kraus_equiv (E.tensor H) ((E.reindexKraus f).tensor H)
        (f.prodCongr (Equiv.refl Z)) (fun _ => rfl) ρ.matrix)
    have hlog (m : ℕ) : Scalar.log2 (Fintype.card (Fin (2 ^ m))) = (m : ℝ) :=
      (renyiBits_uniform α _).symm.trans (renyiBits_uniform_qubits α m)
    simp only [he, E, sum_tensor_bound, pad_tensor_bound,
      reset_side_bound R _ hR, renyiBits_uniform_qubits, flat_tensor_bound, hlog]

end Delayed.Proof

end

section

/- Delayed.Proof.TensorSymmetry -/
/-!
# Tensor symmetries of output entropy bounds

Permuting or regrouping tensor factors only relabels input, output and
Kraus indices. The bijection on the full input space preserves the scope
of the bound, including inputs entangled across the factors.
-/

open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel Nonadditivity.Entropy
open scoped NNReal

namespace Delayed.Proof

variable {ι ο κ μ ν η A B K : Type}
  [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
  [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype K]

private theorem bound_of_relabel (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η)
    (ei : ι ≃ μ) (eo : ο ≃ ν) (ek : κ ≃ η) (α : ℝ≥0) (s : ℝ)
    (h : ∀ k, S.kraus k = (T.reindex ei eo).kraus (ek.symm k)) :
    (∀ ρ, s ≤ renyiBits α (T.output ρ)) ↔
      (∀ ρ, s ≤ renyiBits α (S.output ρ)) := by
  have he (ρ : DensityMatrix ι) :
      renyiBits α (S.output (ρ.reindex ei)) = renyiBits α (T.output ρ) := by
    have hout : S.output (ρ.reindex ei) = (T.output ρ).reindex eo := by
      apply DensityMatrix.ext
      rw [output_matrix, map_eq_of_kraus_equiv (T.reindex ei eo) S ek h]
      exact T.reindex_map ei eo ρ.matrix
    rw [hout, renyiBits_reindex]
  constructor
  · intro hT σ
    have hσ : (σ.reindex ei.symm).reindex ei = σ := by
      apply DensityMatrix.ext
      exact (Matrix.reindex ei ei).apply_symm_apply σ.matrix
    rw [← hσ, he]
    exact hT _
  · intro hS ρ
    rw [← he]
    exact hS _

theorem tensor_bound_comm (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η)
    (α : ℝ≥0) (s : ℝ) :
    (∀ ρ, s ≤ renyiBits α ((T.tensor S).output ρ)) ↔
      (∀ ρ, s ≤ renyiBits α ((S.tensor T).output ρ)) := by
  refine bound_of_relabel _ _ (Equiv.prodComm ι μ) (Equiv.prodComm ο ν)
    (Equiv.prodComm κ η) α s ?_
  intro k
  ext i j : 1
  exact mul_comm (S.kraus k.1 i.1 j.1) (T.kraus k.2 i.2 j.2)

theorem tensor_bound_assoc (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η)
    (R : KrausChannel A B K) (α : ℝ≥0) (s : ℝ) :
    (∀ ρ, s ≤ renyiBits α (((T.tensor S).tensor R).output ρ)) ↔
      (∀ ρ, s ≤ renyiBits α ((T.tensor (S.tensor R)).output ρ)) := by
  refine bound_of_relabel _ _ (Equiv.prodAssoc ι μ A) (Equiv.prodAssoc ο ν B)
    (Equiv.prodAssoc κ η K) α s ?_
  intro k
  ext i j : 1
  exact (mul_assoc (T.kraus k.1 i.1 j.1) (S.kraus k.2.1 i.2.1 j.2.1)
    (R.kraus k.2.2 i.2.2 j.2.2)).symm

theorem tensor_bound_one (T : KrausChannel ι ο κ) (α : ℝ≥0) (s : ℝ) :
    (∀ ρ, s ≤ renyiBits α ((T.tensor (identity : KrausChannel Unit Unit Unit)).output ρ)) ↔
      (∀ ρ, s ≤ renyiBits α (T.output ρ)) := by
  refine bound_of_relabel _ _ (Equiv.prodPUnit ι) (Equiv.prodPUnit ο)
    (Equiv.prodPUnit κ) α s ?_
  intro k
  ext i j : 1
  change T.kraus k i j = T.kraus k i j * (1 : Matrix Unit Unit ℂ) () ()
  rw [Matrix.one_apply, if_pos rfl, mul_one]

end Delayed.Proof

end

section

/- Delayed.Proof.ChainBounds -/
/-!
# Entropy bounds for tensor chains

The chain convention includes a one-dimensional empty block. The positive
power convention starts at one use. The comparisons below allow an arbitrary
additional channel and impose no product assumption on the joint input.
-/

open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open Nonadditivity.Entropy Nonadditivity.RegularizedHolevo
open scoped NNReal

namespace Delayed.Proof

variable {ι ο κ μ ν η : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
  [Fintype κ] [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]

theorem chain_empty_bound (T : KrausChannel ι ο κ) (H : KrausChannel μ ν η)
    (α : ℝ≥0) (s : ℝ) :
    (∀ ρ, s ≤ renyiBits α (((tensorChain (fun _ => T) 0).tensor H).output ρ)) ↔
      (∀ ρ, s ≤ renyiBits α (H.output ρ)) := by
  have h0 : (emptyTensorChannel : KrausChannel Unit Unit Unit) = identity := by
    apply KrausChannel.ext
    funext k
    ext i j : 1
    change (1 : ℂ) = (1 : Matrix Unit Unit ℂ) i j
    rw [Matrix.one_apply, if_pos (Subsingleton.elim i j)]
  change (∀ ρ, s ≤ renyiBits α
    (((emptyTensorChannel : KrausChannel Unit Unit Unit).tensor H).output ρ)) ↔ _
  rw [h0, tensor_bound_comm, tensor_bound_one]

theorem chain_positive_bound (T : KrausChannel ι ο κ) (H : KrausChannel μ ν η)
    (j : ℕ) (α : ℝ≥0) (s : ℝ) :
    (∀ ρ, s ≤ renyiBits α (((tensorChain (fun _ => T) (j + 1)).tensor H).output ρ)) ↔
      (∀ ρ, s ≤ renyiBits α (((positiveTensorPower T j).tensor H).output ρ)) := by
  induction j generalizing μ ν η with
  | zero =>
    exact (tensor_bound_assoc (tensorChain (fun _ => T) 0) T H α s).trans
      (chain_empty_bound T (T.tensor H) α s)
  | succ j ih =>
    exact (tensor_bound_assoc (tensorChain (fun _ => T) (j + 1)) T H α s).trans
      ((ih (T.tensor H)).trans (tensor_bound_assoc (positiveTensorPower T j) T H α s).symm)

/-- Split a chain after its first `a` factors, keeping the order within each block. -/
private def chainSplitIndex (ι : Type) (a : ℕ) : (b : ℕ) →
    TensorChainIndex ι (a + b) ≃ TensorChainIndex ι a × TensorChainIndex ι b
  | 0 => (Equiv.prodPUnit _).symm
  | b + 1 => ((chainSplitIndex ι a b).prodCongr (Equiv.refl ι)).trans (Equiv.prodAssoc _ _ _)

private theorem chain_split_entry (T : KrausChannel ι ο κ) (a b : ℕ)
    (k : TensorChainIndex κ a × TensorChainIndex κ b)
    (i : TensorChainIndex ο a × TensorChainIndex ο b)
    (j : TensorChainIndex ι a × TensorChainIndex ι b) :
    (tensorChain (fun _ => T) (a + b)).kraus ((chainSplitIndex κ a b).symm k)
      ((chainSplitIndex ο a b).symm i) ((chainSplitIndex ι a b).symm j) =
      (tensorChain (fun _ => T) a).kraus k.1 i.1 j.1 *
        (tensorChain (fun _ => T) b).kraus k.2 i.2 j.2 := by
  induction b with
  | zero => exact (mul_one _).symm
  | succ b ih =>
    exact (congrArg (· * T.kraus k.2.2 i.2.2 j.2.2)
      (ih (k.1, k.2.1) (i.1, i.2.1) (j.1, j.2.1))).trans (mul_assoc _ _ _)

theorem chain_add_bound (T : KrausChannel ι ο κ) (H : KrausChannel μ ν η)
    (a b : ℕ) (α : ℝ≥0) (s : ℝ) :
    (∀ ρ, s ≤ renyiBits α (((tensorChain (fun _ => T) (a + b)).tensor H).output ρ)) ↔
      (∀ ρ, s ≤ renyiBits α (((tensorChain (fun _ => T) a).tensor
        ((tensorChain (fun _ => T) b).tensor H)).output ρ)) := by
  let A := (tensorChain (fun _ => T) (a + b)).tensor H
  let B := ((tensorChain (fun _ => T) a).tensor (tensorChain (fun _ => T) b)).tensor H
  let ei := (chainSplitIndex ι a b).prodCongr (Equiv.refl μ)
  let eo := (chainSplitIndex ο a b).prodCongr (Equiv.refl ν)
  let ek := (chainSplitIndex κ a b).prodCongr (Equiv.refl η)
  have hk (k) : B.kraus k = (A.reindex ei eo).kraus (ek.symm k) := by
    ext i j : 1
    exact congrArg (· * H.kraus k.2 i.2 j.2) (chain_split_entry T a b k.1 i.1 j.1).symm
  have he (ρ) : renyiBits α (B.output (DensityMatrix.reindex ρ ei)) =
      renyiBits α (A.output ρ) := by
    have hout : B.output (ρ.reindex ei) = (A.output ρ).reindex eo := by
      apply DensityMatrix.ext
      rw [output_matrix, map_eq_of_kraus_equiv (A.reindex ei eo) B ek hk]
      exact A.reindex_map ei eo ρ.matrix
    rw [hout, renyiBits_reindex]
  refine Iff.trans ?_ (tensor_bound_assoc (tensorChain (fun _ => T) a)
    (tensorChain (fun _ => T) b) H α s)
  constructor
  · intro h σ
    have hσ : (σ.reindex ei.symm).reindex ei = σ :=
      DensityMatrix.ext ((Matrix.reindex ei ei).apply_symm_apply σ.matrix)
    rw [← hσ, he]
    exact h _
  · intro h ρ
    rw [← he]
    exact h _

theorem chain_positive_bound_alone (T : KrausChannel ι ο κ) (j : ℕ) (α : ℝ≥0) (s : ℝ) :
    (∀ ρ, s ≤ renyiBits α ((tensorChain (fun _ => T) (j + 1)).output ρ)) ↔
      (∀ ρ, s ≤ renyiBits α ((positiveTensorPower T j).output ρ)) := by
  have h := chain_positive_bound T (identity : KrausChannel Unit Unit Unit) j α s
  simpa only [tensor_bound_one] using! h

theorem chain_add_bound_alone (T : KrausChannel ι ο κ) (a b : ℕ) (α : ℝ≥0) (s : ℝ) :
    (∀ ρ, s ≤ renyiBits α ((tensorChain (fun _ => T) (a + b)).output ρ)) ↔
      (∀ ρ, s ≤ renyiBits α (((tensorChain (fun _ => T) a).tensor
        (tensorChain (fun _ => T) b)).output ρ)) := by
  have h := chain_add_bound T (identity : KrausChannel Unit Unit Unit) a b α s
  rw [← tensor_bound_assoc] at h
  simpa only [tensor_bound_one] using! h

end Delayed.Proof

end

section

/- Delayed.Proof.ShortCounts -/
/-!
# Entropy required from a fixed pair of branch counts

A string using the third branch is covered by the mixed collision
bound. With no such use the second channel is an empty tensor chain.
The all-reset string only needs nonnegativity.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.Channels Nonadditivity.Channels.KrausChannel Nonadditivity.Entropy
open scoped NNReal

namespace Delayed.Proof

theorem renyiBits_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (α : ℝ≥0)
    (ρ : DensityMatrix ι) : 0 ≤ renyiBits α ρ := by
  have h (i : ι) : ρ.weights i ≤ 1 / (1 : ℝ) := by
    rw [div_one, ← ρ.weights_sum]
    exact Finset.single_le_sum (fun j _ => ρ.weights_nonneg j) (Finset.mem_univ i)
  simpa [Scalar.log2] using! log_le_renyiBits_of_cap α ρ zero_lt_one h

variable {ι ο κ μ ν η : Type}
  [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
  [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]

theorem short_counts (P : KrausChannel ι ο κ) (Q : KrausChannel μ ν η) (U V : ℝ)
    {m p e : ℝ} {L g Δ i j : ℕ} {α : ℝ≥0}
    (hp : 0 < p) (he : 0 ≤ e) (hg : 0 < g) (hΔ : 0 < Δ) (hL : 0 < L)
    (hm : 16 * p * (g + e) * (L + 1) / Δ ≤ m) (hα : α ≤ 2)
    (hpure : ∀ n : ℕ, 0 < n → ∀ ρ,
      n * (U + m / (2*p)) ≤ renyiBits α ((tensorChain (fun _ => P) n).output ρ))
    (hmixed : ∀ a b : ℕ, 0 < a+b → ∀ ρ, a*U + b*V - ((a : ℝ) + b)*e ≤
      renyiBits 2 (((tensorChain (fun _ => P) a).tensor (tensorChain (fun _ => Q) b)).output ρ))
    (hlen : i+j+Δ ≤ L+1) :
    let x := branchX U m p
    let y := branchY U V L g x
    ∀ ρ, i * (x : ℝ) + j * (y : ℝ) ≤ renyiBits α
      (((tensorChain (fun _ => P) i).tensor (tensorChain (fun _ => Q) (j*L))).output ρ) := by
  intro x y
  rcases j.eq_zero_or_pos with rfl | hj
  · simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [Nat.zero_mul L, tensor_bound_comm, chain_empty_bound]
    rcases i.eq_zero_or_pos with rfl | hi
    · simp only [Nat.cast_zero, zero_mul]
      exact fun ρ => renyiBits_nonneg α _
    exact fun ρ => (branch_pure_bound U m p i).trans (hpure i hi ρ)
  · intro ρ
    have h := hmixed i (j*L) (by have := Nat.mul_pos hj hL; omega) ρ
    rw [Nat.cast_mul] at h
    exact (branch_mixed_bound U V hp he hg hΔ hm hj hlen).le.trans
      (h.trans (renyiBits_ge_of_le _ (by norm_num : (1 : ℝ≥0) < 2) hα))

end Delayed.Proof

end

section

/- Delayed.Proof.BufferedCounts -/
/-!
# Strict short bounds with room for a rational long witness

Subtracting a bit from each signed target makes every nonempty short
string strict. Increasing the requested gain to `g + c + 1` covers those
bits and a mixing cost of `c` bits per pair in the long string.
-/

open Nonadditivity Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open scoped NNReal

namespace Delayed.Proof

variable {ι ο κ μ ν η : Type}
  [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
  [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]

theorem buffered_short_counts (P : KrausChannel ι ο κ) (Q : KrausChannel μ ν η) (U V : ℝ)
    {m p e : ℝ} {L g c Δ i j : ℕ} {α : ℝ≥0}
    (hp : 0 < p) (he : 0 ≤ e) (hg : 0 < g) (hΔ : 0 < Δ) (hL : 0 < L)
    (hm : 16 * p * (((g+c+1 : ℕ) : ℝ) + e) * (L + 1) / Δ ≤ m) (hα : α ≤ 2)
    (hpure : ∀ n : ℕ, 0 < n → ∀ ρ,
      n * (U + m / (2*p)) ≤ renyiBits α ((tensorChain (fun _ => P) n).output ρ))
    (hmixed : ∀ a b : ℕ, 0 < a+b → ∀ ρ, a*U + b*V - ((a : ℝ) + b)*e ≤
      renyiBits 2 (((tensorChain (fun _ => P) a).tensor (tensorChain (fun _ => Q) b)).output ρ))
    (hlen : i+j+Δ ≤ L+1) (hij : 0 < i+j) :
    let x := branchX U m p
    let y := branchY U V L (g+c+1) x
    ∀ ρ, i * ((x : ℝ)-1) + j * ((y : ℝ)-1) < renyiBits α
      (((tensorChain (fun _ => P) i).tensor (tensorChain (fun _ => Q) (j*L))).output ρ) := by
  intro x y ρ
  have hG : 0 < g+c+1 := Nat.add_pos_left (Nat.add_pos_left hg _) _
  have h := short_counts P Q U V hp he hG hΔ hL hm hα hpure hmixed hlen ρ
  have hpos : (0:ℝ) < (i:ℝ) + j := by exact_mod_cast hij
  exact lt_of_lt_of_le (by linarith only [hpos]) h

theorem buffered_long_bound (U V : ℝ) (x : ℤ) (g c L : ℕ) :
    L*(U+V+(c:ℝ)) + 2*(g:ℝ)*(L+1) ≤
      (L:ℝ)*((x:ℝ)-1) + ((branchY U V L (g+c+1) x:ℝ)-1) := by
  have h := (branch_long_bounds U V L (g+c+1) x).1
  push_cast at h
  have hL : (0:ℝ) ≤ L := Nat.cast_nonneg _
  have hc : (0:ℝ) ≤ c := Nat.cast_nonneg _
  linarith only [h, hL, hc, mul_nonneg hc hL]

theorem buffered_target_size (U V : ℝ) (L g c m p C : ℕ)
    (hp : 0 < p) (hm : 0 < m) (hgm : g+c+1 ≤ m)
    (hU : |U| ≤ (C : ℝ) * m) (hV : |V| ≤ (C : ℝ) * m) :
    let x := branchX U m p
    let y := branchY U V L (g+c+1) x
    (x-1).natAbs + (y-1).natAbs ≤ (4*C+10)*m*(L+1) := by
  intro x y
  have h : x.natAbs + y.natAbs ≤ (4*C+8)*m*(L+1) := target_size U V L _ m p C hp hm hgm hU hV
  have h₁ : 1 ≤ m*(L+1) := Nat.mul_pos hm (Nat.succ_pos L)
  rw [show (4*C+10)*m*(L+1) = (4*C+8)*m*(L+1) + 2*(m*(L+1)) by ring]
  omega

end Delayed.Proof

end

section

/- Delayed.Proof.ConstantPower -/
/-!
# The constant branch at every block length

The trace formula on matrix units determines the action on every joint
input. In particular, entanglement cannot alter the reset state or its
entropy at any order.
-/

set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Entropy Nonadditivity.RegularizedHolevo
open scoped Kronecker NNReal

namespace Delayed.Proof

variable {ι ο κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]

/-- Two independent resets discard even an entangled input. -/
theorem constant_tensor_map {μ ν η : Type} [Fintype μ] [DecidableEq μ] [Fintype ν]
    [DecidableEq ν] [Fintype η] (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η)
    (σ : DensityMatrix ο) (τ : DensityMatrix ν)
    (hT : ∀ X, T.map X = X.trace • σ.matrix) (hS : ∀ X, S.map X = X.trace • τ.matrix)
    (X : Matrix (ι × μ) (ι × μ) ℂ) :
    (T.tensor S).map X = X.trace • (σ.tensor τ).matrix := by
  induction X using Matrix.induction_on' with
  | h_zero => rw [KrausChannel.map_zero, Matrix.trace_zero, zero_smul]
  | h_add X Y hx hy => rw [KrausChannel.map_add, hx, hy, Matrix.trace_add, add_smul]
  | h_std_basis i j c =>
    obtain ⟨i, u⟩ := i
    obtain ⟨j, v⟩ := j
    rw [← mul_one c, ← Matrix.single_kronecker_single, KrausChannel.tensor_map, hT, hS,
      Matrix.trace_kronecker, DensityMatrix.tensor_matrix, Matrix.smul_kronecker,
      Matrix.kronecker_smul, smul_smul]

/-- A single state realizes the reset formula and the entropy identity at every order. -/
theorem constant_power_map (T : KrausChannel ι ο κ) (σ : DensityMatrix ο)
    (h : ∀ X, T.map X = X.trace • σ.matrix) (j : ℕ) :
    ∃ τ : DensityMatrix (PositiveTensorIndex ο j),
      (∀ X, (positiveTensorPower T j).map X = X.trace • τ.matrix) ∧
      ∀ α : ℝ≥0, renyiBits α τ = ((j + 1 : ℕ) : ℝ) * renyiBits α σ := by
  induction j with
  | zero =>
    refine ⟨σ, h, fun α => ?_⟩
    rw [Nat.zero_add, Nat.cast_one, one_mul]
    rfl
  | succ j ih =>
    obtain ⟨τ, hm, he⟩ := ih
    refine ⟨τ.tensor σ, constant_tensor_map (positiveTensorPower T j) T τ σ hm h, fun α => ?_⟩
    refine (renyiBits_tensor α τ σ).trans ?_
    rw [he, Nat.cast_succ (j + 1), add_mul, one_mul]

theorem constant_power_entropy (T : KrausChannel ι ο κ) (σ : DensityMatrix ο)
    (h : ∀ X, T.map X = X.trace • σ.matrix) (j : ℕ) (α : ℝ≥0)
    (ρ : DensityMatrix (PositiveTensorIndex ι j)) :
    renyiBits α ((positiveTensorPower T j).output ρ) =
      ((j + 1 : ℕ) : ℝ) * renyiBits α σ := by
  obtain ⟨τ, hm, he⟩ := constant_power_map T σ h j
  have hout : (positiveTensorPower T j).output ρ = τ := by
    apply DensityMatrix.ext
    rw [KrausChannel.output_matrix, hm, ρ.normalized, one_smul]
  rw [hout, he]

theorem constant_power_least [Nonempty ι] (T : KrausChannel ι ο κ) (σ : DensityMatrix ο)
    (h : ∀ X, T.map X = X.trace • σ.matrix) (j : ℕ) (α : ℝ≥0) :
    IsLeast (renyiBits α '' (positiveTensorPower T j).outputs)
      (((j + 1 : ℕ) : ℝ) * renyiBits α σ) := by
  constructor
  · let ρ := maximallyMixed (PositiveTensorIndex ι j)
    exact ⟨_, ⟨ρ, rfl⟩, constant_power_entropy T σ h j α ρ⟩
  · rintro _ ⟨_, ⟨ρ, rfl⟩, rfl⟩
    exact (constant_power_entropy T σ h j α ρ).ge

end Delayed.Proof

end

section

/- Delayed.Proof.ControlPower -/
/-!
# Measured controls in parallel

Group the control labels of all uses into a single string. Measuring this
string selects the tensor product of the corresponding branch channels,
even for inputs entangled across the uses.
-/

set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open Nonadditivity.RegularizedHolevo

namespace Delayed.Proof

/-- Separate the two coordinates of each pair in a chain of `j + 1` pairs. -/
def zipSplit (α β : Type) : (j : ℕ) →
    PositiveTensorIndex (α × β) j ≃ PositiveTensorIndex α j × PositiveTensorIndex β j
  | 0 => Equiv.refl _
  | j + 1 => ((zipSplit α β j).prodCongr (Equiv.refl (α × β))).trans
      (Equiv.prodProdProdComm (PositiveTensorIndex α j) (PositiveTensorIndex β j) α β)

variable {ζ ι ο κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [Fintype κ]

/-- Tensor the channels selected by a fixed string of branch labels. -/
noncomputable def branchPower (T : ζ → KrausChannel ι ο κ) : (j : ℕ) →
    PositiveTensorIndex ζ j →
      KrausChannel (PositiveTensorIndex ι j) (PositiveTensorIndex ο j) (PositiveTensorIndex κ j)
  | 0 => T
  | j + 1 => fun z => (branchPower T j z.1).tensor (T z.2)

variable [Fintype ζ] [DecidableEq ζ]

private theorem controlled_entry (T : ζ → KrausChannel ι ο κ) (z w : ζ) (k : κ) (a : ο) (i : ι) :
    (controlled T).kraus (z, k) a (w, i) = if w = z then (T z).kraus k a i else 0 := by
  by_cases h : w = z <;> simp [controlled, Matrix.mul_apply, selector, h, mul_ite]

variable [DecidableEq ο]

private theorem control_power_entry (T : ζ → KrausChannel ι ο κ) (j : ℕ)
    (z w : PositiveTensorIndex ζ j) (k : PositiveTensorIndex κ j)
    (a : PositiveTensorIndex ο j) (i : PositiveTensorIndex ι j) :
    (positiveTensorPower (controlled T) j).kraus ((zipSplit ζ κ j).symm (z, k)) a
      ((zipSplit ζ ι j).symm (w, i)) =
        if w = z then (branchPower T j z).kraus k a i else 0 := by
  induction j with
  | zero => exact controlled_entry T z w k a i
  | succ j ih =>
    change (positiveTensorPower (controlled T) j).kraus ((zipSplit ζ κ j).symm (z.1, k.1))
      a.1 ((zipSplit ζ ι j).symm (w.1, i.1)) *
        (controlled T).kraus (z.2, k.2) a.2 (w.2, i.2) = _
    rw [ih, controlled_entry]
    by_cases h : w.1 = z.1
    · by_cases h' : w.2 = z.2
      · have he : w = z := Prod.ext h h'
        rw [if_pos h, if_pos h', if_pos he]
        rfl
      · have he : w ≠ z := fun e => h' (congrArg Prod.snd e)
        rw [if_neg h', mul_zero, if_neg he]
    · have he : w ≠ z := fun e => h (congrArg Prod.fst e)
      rw [if_neg h, zero_mul, if_neg he]

/-- Regrouping input and Kraus labels makes the two channels equal on the nose. -/
theorem control_power_split (T : ζ → KrausChannel ι ο κ) (j : ℕ) :
    (((positiveTensorPower (controlled T) j).reindex (zipSplit ζ ι j) (Equiv.refl _)).reindexKraus
      (zipSplit ζ κ j)) = controlled (branchPower T j) := by
  apply KrausChannel.ext
  apply funext
  rintro ⟨z, k⟩
  apply Matrix.ext
  rintro a ⟨w, i⟩
  exact (control_power_entry T j z w k a i).trans
    (controlled_entry (branchPower T j) z w k a i).symm

end Delayed.Proof

end

section

/- Delayed.Proof.ControlBounds -/
/-!
# Fixing the measured labels in arbitrary tensor powers

Fixing every label retains an arbitrary joint input on the other registers.
The converse uses the actual conditional states obtained after the measurement.
-/

set_option autoImplicit false
open Nonadditivity.Entropy Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open Nonadditivity.RegularizedHolevo
open scoped NNReal

namespace Delayed.Proof

variable {ι ο κ ζ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
  [Fintype κ] [Fintype ζ] [DecidableEq ζ]

/-- Changes to the input and environment coordinates leave the whole output set fixed. -/
theorem outputs_input_reindex {μ η : Type} [Fintype μ] [DecidableEq μ] [Fintype η]
    (T : KrausChannel ι ο κ) (ei : ι ≃ μ) (ek : κ ≃ η) :
    ((T.reindex ei (Equiv.refl ο)).reindexKraus ek).outputs = T.outputs := by
  ext σ
  constructor
  · rintro ⟨ρ, rfl⟩
    refine ⟨ρ.reindex ei.symm, ?_⟩
    apply DensityMatrix.ext
    rw [output_matrix, output_matrix, reindexKraus_map]
    have h := T.reindex_map ei (Equiv.refl ο) (ρ.reindex ei.symm).matrix
    simpa [DensityMatrix.reindex, Matrix.reindex_apply] using! h.symm
  · rintro ⟨ρ, rfl⟩
    refine ⟨ρ.reindex ei, ?_⟩
    apply DensityMatrix.ext
    rw [output_matrix, reindexKraus_map]
    exact T.reindex_map ei (Equiv.refl ο) ρ.matrix

theorem controlled_bound_iff [Nonempty ι] (T : ζ → KrausChannel ι ο κ)
    (α : ℝ≥0) (s : ℝ) :
    (∀ ρ, s ≤ renyiBits α ((controlled T).output ρ)) ↔
      ∀ z ρ, s ≤ renyiBits α ((T z).output ρ) := by
  constructor
  · intro h z ρ
    rw [← controlled_output_labelled T z ρ]
    exact h _
  · intro h ρ
    rw [controlled_output_mixture]
    exact mixture_lower_bound _ (fun z => (T z).output (conditionalInput ρ z))
      (inputWeight ρ) (inputWeight_nonneg ρ) (inputWeight_sum ρ) rfl (fun z => h z _)

/-- A lower bound holds exactly when it holds on every fixed string,
even when the original input entangles the labels and data across uses. -/
theorem controlled_power_bound_iff [Nonempty ι] (T : ζ → KrausChannel ι ο κ)
    (j : ℕ) (α : ℝ≥0) (s : ℝ) :
    (∀ ρ, s ≤ renyiBits α ((positiveTensorPower (controlled T) j).output ρ)) ↔
      ∀ z ρ, s ≤ renyiBits α ((branchPower T j z).output ρ) := by
  have he := outputs_input_reindex (positiveTensorPower (controlled T) j)
    (zipSplit ζ ι j) (zipSplit ζ κ j)
  rw [control_power_split] at he
  rw [← controlled_bound_iff]
  have h : (∀ ω ∈ (positiveTensorPower (controlled T) j).outputs, s ≤ renyiBits α ω) ↔
      ∀ ω ∈ (controlled (branchPower T j)).outputs, s ≤ renyiBits α ω := by rw [he]
  simpa only [KrausChannel.outputs, Set.forall_mem_range] using! h

end Delayed.Proof

end

section

/- Delayed.Proof.ControlSide -/
/-!
# A measured control beside another channel

Move the control label outside the joint data register. Its conditional
states may still be entangled across the two channels.
-/

open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open scoped NNReal

namespace Delayed.Proof

variable {ζ ι ο κ μ ν η : Type} [Fintype ζ] [DecidableEq ζ] [Fintype ι] [DecidableEq ι]
  [Fintype ο] [Fintype κ] [Fintype μ] [DecidableEq μ] [Fintype ν] [Fintype η]

/-- Regroup both the input and the Kraus indices, leaving the output unchanged. -/
theorem controlled_side_split (T : ζ → KrausChannel ι ο κ) (H : KrausChannel μ ν η) :
    ((((controlled T).tensor H).reindex (Equiv.prodAssoc ζ ι μ) (Equiv.refl _)).reindexKraus
      (Equiv.prodAssoc ζ κ η)) = controlled (fun z => (T z).tensor H) := by
  apply KrausChannel.ext
  apply funext
  rintro ⟨z, k, l⟩
  apply Matrix.ext
  rintro ⟨a, b⟩ ⟨w, i, j⟩
  change (controlled T).kraus (z, k) a (w, i) * H.kraus l b j =
    (controlled (fun z => (T z).tensor H)).kraus (z, k, l) (a, b) (w, i, j)
  by_cases h : w = z <;>
    simp [controlled, selector, Matrix.mul_apply, h, mul_ite, KrausChannel.tensor]

variable [DecidableEq ο] [DecidableEq ν] [Nonempty ι] [Nonempty μ]

/-- A joint lower bound holds exactly when it holds for each fixed label. -/
theorem controlled_side_bound (T : ζ → KrausChannel ι ο κ) (H : KrausChannel μ ν η)
    (α : ℝ≥0) (s : ℝ) :
    (∀ ρ, s ≤ renyiBits α (((controlled T).tensor H).output ρ)) ↔
      ∀ z ρ, s ≤ renyiBits α (((T z).tensor H).output ρ) := by
  have he := outputs_input_reindex ((controlled T).tensor H)
    (Equiv.prodAssoc ζ ι μ) (Equiv.prodAssoc ζ κ η)
  rw [controlled_side_split] at he
  refine Iff.trans ?_ (controlled_bound_iff (fun z => (T z).tensor H) α s)
  have h : (∀ σ ∈ ((controlled T).tensor H).outputs, s ≤ renyiBits α σ) ↔
      ∀ σ ∈ (controlled (fun z => (T z).tensor H)).outputs, s ≤ renyiBits α σ := by rw [he]
  simpa only [KrausChannel.outputs, Set.forall_mem_range] using! h

end Delayed.Proof

end

section

/- Delayed.Proof.SwapBound -/
/-!
# Swapping adjacent channels inside a tensor product

Apply the same permutation to the input, output and Kraus indices.
Unmoved registers may be entangled with both swapped registers.
-/

open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel Nonadditivity.Entropy
open scoped NNReal

namespace Delayed.Proof

private def swapHead (X Y Z : Type) : X × Y × Z ≃ Y × X × Z where
  toFun x := (x.2.1, x.1, x.2.2)
  invFun x := (x.2.1, x.1, x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {ι ο κ μ ν η A B K : Type}
  [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
  [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype K]

private theorem permute_bound (X : KrausChannel ι ο κ) (Y : KrausChannel μ ν η)
    (ei : ι ≃ μ) (eo : ο ≃ ν) (ek : κ ≃ η) (α : ℝ≥0) (s : ℝ)
    (hk : ∀ k, Y.kraus k = (X.reindex ei eo).kraus (ek.symm k)) :
    (∀ ρ, s ≤ renyiBits α (X.output ρ)) ↔ (∀ ρ, s ≤ renyiBits α (Y.output ρ)) := by
  have h (ρ : DensityMatrix ι) :
      renyiBits α (Y.output (ρ.reindex ei)) = renyiBits α (X.output ρ) := by
    have he : Y.output (ρ.reindex ei) = (X.output ρ).reindex eo := by
      apply DensityMatrix.ext
      rw [output_matrix, map_eq_of_kraus_equiv (X.reindex ei eo) Y ek hk]
      exact X.reindex_map ei eo ρ.matrix
    rw [he, renyiBits_reindex]
  constructor
  · intro hx σ
    have hs : (σ.reindex ei.symm).reindex ei = σ := by
      apply DensityMatrix.ext
      exact (Matrix.reindex ei ei).apply_symm_apply σ.matrix
    rw [← hs, h]
    exact hx _
  · intro hy ρ
    rw [← h]
    exact hy _

theorem tensor_bound_swap (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η)
    (H : KrausChannel A B K) (α : ℝ≥0) (s : ℝ) :
    (∀ ρ, s ≤ renyiBits α ((T.tensor (S.tensor H)).output ρ)) ↔
      (∀ ρ, s ≤ renyiBits α ((S.tensor (T.tensor H)).output ρ)) := by
  refine permute_bound _ _ (swapHead ι μ A) (swapHead ο ν B) (swapHead κ η K) α s ?_
  intro k
  ext i j : 1
  exact mul_left_comm (S.kraus k.1 i.1 j.1) (T.kraus k.2.1 i.2.1 j.2.1)
    (H.kraus k.2.2 i.2.2 j.2.2)

variable {C D L : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype L]

theorem tensor_bound_cross (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η)
    (H : KrausChannel A B K) (U : KrausChannel C D L) (α : ℝ≥0) (s : ℝ) :
    (∀ ρ, s ≤ renyiBits α ((T.tensor (S.tensor (H.tensor U))).output ρ)) ↔
      (∀ ρ, s ≤ renyiBits α ((T.tensor (H.tensor (S.tensor U))).output ρ)) := by
  refine permute_bound _ _ ((Equiv.refl ι).prodCongr (swapHead μ A C))
    ((Equiv.refl ο).prodCongr (swapHead ν B D)) ((Equiv.refl κ).prodCongr (swapHead η K L))
    α s ?_
  intro k
  ext i j : 1
  exact congrArg (T.kraus k.1 i.1 j.1 * ·)
    (mul_left_comm (H.kraus k.2.1 i.2.1 j.2.1) (S.kraus k.2.2.1 i.2.2.1 j.2.2.1)
      (U.kraus k.2.2.2 i.2.2.2 j.2.2.2))

end Delayed.Proof

end

section

/- Delayed.Proof.CountMoves -/
/-!
# Inserting a chosen branch into the matching block

Keep the unmeasured uses first, then the copies of the two selected
channels. Inserting the third branch adds an entire block at once.
-/

set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel Nonadditivity.Entropy
open scoped NNReal

namespace Delayed.Proof

variable {ι ο κ μ ν η A B K : Type}
  [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
  [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype K]

theorem insert_first_bound (P : KrausChannel ι ο κ) (X : KrausChannel μ ν η)
    (Z : KrausChannel A B K) (i : ℕ) (α : ℝ≥0) (s : ℝ) :
    (∀ ρ, s ≤ renyiBits α ((P.tensor
        (X.tensor ((tensorChain (fun _ => P) i).tensor Z))).output ρ)) ↔
    (∀ ρ, s ≤ renyiBits α
      ((X.tensor ((tensorChain (fun _ => P) (i + 1)).tensor Z)).output ρ)) := by
  let Y := tensorChain (fun _ => P) i
  refine (tensor_bound_cross P X Y Z α s).trans ?_
  refine (tensor_bound_swap P Y (X.tensor Z) α s).trans ?_
  refine (tensor_bound_assoc Y P (X.tensor Z) α s).symm.trans ?_
  exact tensor_bound_swap (Y.tensor P) X Z α s

theorem insert_second_bound (Q : KrausChannel ι ο κ) (X : KrausChannel μ ν η)
    (Y : KrausChannel A B K) (j L : ℕ) (α : ℝ≥0) (s : ℝ) :
    (∀ ρ, s ≤ renyiBits α (((tensorChain (fun _ => Q) L).tensor
        (X.tensor (Y.tensor (tensorChain (fun _ => Q) (j*L))))).output ρ)) ↔
    (∀ ρ, s ≤ renyiBits α
      ((X.tensor (Y.tensor (tensorChain (fun _ => Q) ((j+1)*L)))).output ρ)) := by
  let R := tensorChain (fun _ => Q) L
  let Z := tensorChain (fun _ => Q) (j*L)
  rw [Nat.succ_mul]
  refine (tensor_bound_swap R X (Y.tensor Z) α s).trans ?_
  refine (tensor_bound_cross X R Y Z α s).trans ?_
  refine (tensor_bound_assoc X Y (R.tensor Z) α s).symm.trans ?_
  refine (tensor_bound_comm (X.tensor Y) (R.tensor Z) α s).trans ?_
  refine (tensor_bound_assoc R Z (X.tensor Y) α s).trans ?_
  refine (tensor_bound_swap R Z (X.tensor Y) α s).trans ?_
  refine (chain_add_bound Q (X.tensor Y) (j*L) L α s).symm.trans ?_
  refine (tensor_bound_comm _ (X.tensor Y) α s).trans ?_
  exact tensor_bound_assoc X Y _ α s

end Delayed.Proof

end

section

/- Delayed.Proof.CountedPower -/
/-!
# Testing all branch strings by their two counts

The auxiliary channel consists of the remaining copies and both blocks
already selected. Its input is unrestricted. An entropy threshold changes
by exactly the entropy of the padding each time a branch is selected.
-/

set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel Nonadditivity.Entropy
open Nonadditivity.RegularizedHolevo
open scoped NNReal

namespace Delayed.Proof

variable {ι ο κ μ ν η A B K : Type}
  [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
  [Fintype μ] [DecidableEq μ] [Nonempty μ] [Fintype ν] [DecidableEq ν] [Fintype η]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Fintype K]

theorem counted_power_bound (E : KrausChannel A B K) (P : KrausChannel ι ο κ)
    (Q : KrausChannel μ ν η) (L : ℕ) (α : ℝ≥0) (t a b : ℝ)
    (h : ∀ {X Y Z : Type} [Fintype X] [DecidableEq X] [Nonempty X]
      [Fintype Y] [DecidableEq Y] [Fintype Z] (H : KrausChannel X Y Z) (s : ℝ),
      (∀ ρ, s ≤ renyiBits α ((E.tensor H).output ρ)) ↔
      (∀ ρ, s - t ≤ renyiBits α (H.output ρ)) ∧
      (∀ ρ, s - a ≤ renyiBits α ((P.tensor H).output ρ)) ∧
      (∀ ρ, s - b ≤ renyiBits α (((tensorChain (fun _ => Q) L).tensor H).output ρ)))
    (n : ℕ) (r : ℝ) :
    (∀ ρ, r + ((n+1 : ℕ) : ℝ)*t ≤ renyiBits α ((positiveTensorPower E n).output ρ)) ↔
    ∀ i j : ℕ, i + j ≤ n+1 → ∀ ρ,
      r + i*(t-a) + j*(t-b) ≤ renyiBits α (((tensorChain (fun _ => P) i).tensor
        (tensorChain (fun _ => Q) (j*L))).output ρ) := by
  let charge (k i j : ℕ) := r + k*t + i*(t-a) + j*(t-b)
  let test (k i j : ℕ) := ∀ ρ, charge k i j ≤ renyiBits α
    (((tensorChain (fun _ => E) k).tensor ((tensorChain (fun _ => P) i).tensor
      (tensorChain (fun _ => Q) (j*L)))).output ρ)
  have step (k i j : ℕ) : test (k+1) i j ↔
      test k i j ∧ test k (i+1) j ∧ test k i (j+1) := by
    let X := tensorChain (fun _ => E) k
    let Y := tensorChain (fun _ => P) i
    let Z := tensorChain (fun _ => Q) (j*L)
    let s := charge (k+1) i j
    refine (tensor_bound_assoc X E (Y.tensor Z) α s).trans ?_
    refine (tensor_bound_swap X E (Y.tensor Z) α s).trans ?_
    refine (h (X.tensor (Y.tensor Z)) s).trans ?_
    have h₀ : s - t = charge k i j := by unfold s charge; push_cast; ring
    have h₁ : s - a = charge k (i+1) j := by unfold s charge; push_cast; ring
    have h₂ : s - b = charge k i (j+1) := by unfold s charge; push_cast; ring
    rw [h₀, h₁, h₂]
    exact and_congr Iff.rfl (and_congr (insert_first_bound P X Z i α _)
      (insert_second_bound Q X Y j L α _))
  have initial : test (n+1) 0 0 ↔
      (∀ ρ, r + ((n+1 : ℕ) : ℝ)*t ≤ renyiBits α ((positiveTensorPower E n).output ρ)) := by
    unfold test
    simp only [charge, Nat.cast_zero, zero_mul, add_zero]
    rw [Nat.zero_mul L, tensor_bound_comm, tensor_bound_assoc, chain_empty_bound, chain_empty_bound,
      chain_positive_bound_alone]
  refine initial.symm.trans ((branch_counts test step (n+1)).trans ?_)
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro _
  unfold test
  simp only [charge, Nat.cast_zero, zero_mul, add_zero]
  exact chain_empty_bound E _ α _

end Delayed.Proof

end

section

/- Delayed.Proof.ParallelReplace -/
set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open Nonadditivity.Entropy Nonadditivity.RegularizedHolevo
open scoped NNReal

namespace Delayed.Proof

variable {B D ξ ι κ : Type} [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype D] [DecidableEq D] [Fintype ξ] [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ]

/-- Equality of the lower-bound tests against every auxiliary channel
passes to all parallel powers. The threshold is fixed during the induction. -/
theorem parallel_replace (A : KrausChannel B D ξ) (E : KrausChannel ι D κ)
    (α : ℝ≥0) (s : ℝ)
    (h : ∀ {μ ν ζ : Type} [Fintype μ] [DecidableEq μ] [Nonempty μ]
      [Fintype ν] [DecidableEq ν] [Fintype ζ] (H : KrausChannel μ ν ζ),
      (∀ ρ, s ≤ renyiBits α ((A.tensor H).output ρ)) ↔
      (∀ ρ, s ≤ renyiBits α ((E.tensor H).output ρ)))
    (j : ℕ) :
    (∀ ρ, s ≤ renyiBits α ((positiveTensorPower A j).output ρ)) ↔
    (∀ ρ, s ≤ renyiBits α ((positiveTensorPower E j).output ρ)) := by
  have aux (k : ℕ) : ∀ {μ ν ζ : Type} [Fintype μ] [DecidableEq μ] [Nonempty μ]
      [Fintype ν] [DecidableEq ν] [Fintype ζ] (H : KrausChannel μ ν ζ),
      (∀ ρ, s ≤ renyiBits α (((positiveTensorPower A k).tensor H).output ρ)) ↔
      (∀ ρ, s ≤ renyiBits α (((positiveTensorPower E k).tensor H).output ρ)) := by
    induction k with
    | zero => intros; exact h _
    | succ k ih =>
      intro μ ν ζ _ _ _ _ _ _ H
      let P := positiveTensorPower E k
      -- Replace the initial block first. Move the remaining copy to the
      -- front, with the side channel and the new block as its auxiliary.
      refine (tensor_bound_assoc (positiveTensorPower A k) A H α s).trans ?_
      refine (ih (A.tensor H)).trans ?_
      refine (tensor_bound_comm P (A.tensor H) α s).trans ?_
      refine (tensor_bound_assoc A H P α s).trans ?_
      refine (h (H.tensor P)).trans ?_
      refine (tensor_bound_assoc E H P α s).symm.trans ?_
      refine (tensor_bound_comm (E.tensor H) P α s).trans ?_
      exact (tensor_bound_assoc P E H α s).symm
  exact (tensor_bound_one _ α s).symm.trans
    ((aux j (identity : KrausChannel Unit Unit Unit)).trans (tensor_bound_one _ α s))

end Delayed.Proof

end

section

/- Delayed.Proof.UnitaryLabels -/
/-!
# Labels selecting output unitaries

At every block length the possible lower bounds on output entropy are
unchanged by a nonempty menu of classically selected output unitaries.
-/

set_option autoImplicit false
open Nonadditivity.Entropy Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open Nonadditivity.RegularizedHolevo
open scoped NNReal

namespace Delayed.Proof

variable {ι ο κ ζ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]

/-- For each label string the branch differs from the original tensor power
by a single output unitary. -/
theorem branch_output_unitary (T : KrausChannel ι ο κ)
    (U : ζ → unitary (Matrix ο ο ℂ)) (j : ℕ) (z : PositiveTensorIndex ζ j) :
    ∃ V, branchPower (fun l => T.outputUnitary (U l)) j z =
      (positiveTensorPower T j).outputUnitary V := by
  induction j with
  | zero => exact ⟨U z, rfl⟩
  | succ j ih =>
    obtain ⟨V, hV⟩ := ih z.1
    refine ⟨tensorUnitary V (U z.2), ?_⟩
    simp only [branchPower, hV, positiveTensorPower]
    apply KrausChannel.ext
    exact funext fun _ => Matrix.mul_kronecker_mul _ _ _ _

theorem unitary_labels_bound_iff [Nonempty ι] [Fintype ζ] [DecidableEq ζ] [Nonempty ζ]
    (T : KrausChannel ι ο κ) (U : ζ → unitary (Matrix ο ο ℂ)) (j : ℕ)
    (α : ℝ≥0) (s : ℝ) :
    (∀ ρ, s ≤ renyiBits α ((positiveTensorPower
      (controlled (fun z => T.outputUnitary (U z))) j).output ρ)) ↔
    ∀ ρ, s ≤ renyiBits α ((positiveTensorPower T j).output ρ) := by
  rw [controlled_power_bound_iff]
  constructor
  · intro h ρ
    obtain ⟨z⟩ := positiveTensorIndexNonempty ζ j
    obtain ⟨V, hV⟩ := branch_output_unitary T U j z
    have hz := h z ρ
    rwa [hV, outputUnitary_output, renyiBits_unitary] at hz
  · intro h z ρ
    obtain ⟨V, hV⟩ := branch_output_unitary T U j z
    rw [hV, outputUnitary_output, renyiBits_unitary]
    exact h ρ

end Delayed.Proof

end


