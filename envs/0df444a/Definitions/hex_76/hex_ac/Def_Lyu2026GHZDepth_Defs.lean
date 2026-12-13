-- Prove2me | Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
-- name    : Lyu2026GHZDepth_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:00:03.95575+00:00
-- url     : https://prove2.me/theorems/76ac3ace-b490-5719-b91c-934b5af229de
-- title:
--   N-qubit states, k-producibility, white-noise GHZ state, cut/partition LP, threshold x*_k(N), X states, twirl
-- statement:
--   Qubit strings Str N = Fin N -> Bool, vectors Vec N = Str N -> C, operators Op N = complex matrices indexed by strings. pureOp psi = |psi><psi|. QPartition N = Finpartition of the N qubits. IsProductOver pi psi: psi factorises over the blocks of pi. IsKPartition k pi: at least 2 blocks, each of size <= k (the set P_k). IsKProducible k sigma: sigma is a finite convex combination of pure states |psi_j><psi_j| with psi_j normalised and a product over a partition with blocks of size <= k. ghz N = (|0^N> + |1^N>)/sqrt 2; rhoWN N x = x |GHZ><GHZ| + (1-x) I/2^N. cutReps N: the 2^(N-1)-1 nonempty subsets A avoiding qubit 0 (one per unordered cut {A, A^c}); cutStr A = the string with 1 off A; CutIn pi A: A is a union of blocks of pi. IsCovering N k y: y >= 0 and every k-partition contains cuts of total weight >= 1; covVal = sum of y; IsPacking / packVal: the dual LP. Ystar N k = inf of covVal over coverings (Eq. (2)); xstar N k = 2Y*/(2^N + 2Y*). minBlocks N k = ceil(N/k); cutSize A = min(|A|, N-|A|); binEntropy2 = binary entropy in bits. IsSingleCoherenceX sigma: the only nonzero off-diagonal entries are sigma(0^N,1^N) and sigma(1^N,0^N). muTilt pi s z = exp(sum_B s_B (+-1)) on block-constant strings, else 0. twirl sigma = average of U_theta sigma U_theta^dagger over theta in (Z/4)^N with sum theta = 0, entrywise.
-- source:
--   L. Lyu, Exact Entanglement Depth of Noisy GHZ States, arXiv:2612.13849 (2026), Main text and Supplemental Material

import Mathlib

/-!
# Definitions for Lyu (2026), "Exact Entanglement Depth of Noisy GHZ States" (arXiv:2612.13849)

`N` qubits are indexed by `Fin N`. A computational basis string `z ∈ {0,1}^N` is a function
`Fin N → Bool` (`true` = 1). Vectors are `Str N → ℂ` and operators are complex matrices indexed
by strings. Partitions of the qubits are `Finpartition (Finset.univ : Finset (Fin N))`.

An unordered cut `{A, Aᶜ}` is represented by its side `A` that does not contain qubit `0`
(`cutReps N`); the cut string `z_A` is `0` on `A` and `1` on `Aᶜ` (`cutStr A`), and `z̄_A` is its
bit flip. A cut belongs to a partition when `A` is a union of whole blocks (`CutIn`).
-/

open Finset

namespace Lyu2026GHZDepth

/-- Computational basis strings `z ∈ {0,1}^N` (`true` = 1). -/
abbrev Str (N : ℕ) := Fin N → Bool

/-- Vectors on `(ℂ²)^{⊗N}` in the computational basis (not necessarily normalised). -/
abbrev Vec (N : ℕ) := Str N → ℂ

/-- Operators on `(ℂ²)^{⊗N}`: matrices indexed by basis strings, `σ z z' = ⟨z|σ|z'⟩`. -/
abbrev Op (N : ℕ) := Matrix (Str N) (Str N) ℂ

/-- Partitions of the `N` qubits into nonempty blocks. -/
abbrev QPartition (N : ℕ) := Finpartition (Finset.univ : Finset (Fin N))

/-- The all-zero string `0^N`. -/
def zeroStr (N : ℕ) : Str N := fun _ => false

/-- The all-one string `1^N`. -/
def oneStr (N : ℕ) : Str N := fun _ => true

/-- Bitwise complement `z ↦ z̄`. -/
def flipStr {N : ℕ} (z : Str N) : Str N := fun i => !z i

/-- The rank-one operator `|ψ⟩⟨ψ|`, with entries `ψ z * conj (ψ z')`. -/
def pureOp {N : ℕ} (ψ : Vec N) : Op N := fun z z' => ψ z * star (ψ z')

/-- `ψ` is a pure product over the partition `π`: `ψ(z) = ∏_{B ∈ π} φ_B(z_B)`, where `z_B` is the
restriction of `z` to block `B`. -/
def IsProductOver {N : ℕ} (π : QPartition N) (ψ : Vec N) : Prop :=
  ∃ φ : (B : Finset (Fin N)) → (B → Bool) → ℂ, ∀ z : Str N, ψ z = ∏ B ∈ π.parts, φ B (fun i => z i)

/-- A `k`-partition (the paper's set `𝒫_k`): at least two blocks, each with at most `k` qubits. -/
def IsKPartition {N : ℕ} (k : ℕ) (π : QPartition N) : Prop :=
  2 ≤ π.parts.card ∧ ∀ B ∈ π.parts, B.card ≤ k

/-- `σ` is `k`-producible: a finite mixture `∑_j w_j |ψ_j⟩⟨ψ_j|` (weights `w_j ≥ 0` summing to 1)
of normalised pure states, each a product over some partition whose blocks have at most `k`
qubits. -/
def IsKProducible {N : ℕ} (k : ℕ) (σ : Op N) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (ψ : Fin n → Vec N) (π : Fin n → QPartition N),
    (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, ∑ z, ‖ψ j z‖ ^ 2 = 1) ∧
    (∀ j, ∀ B ∈ (π j).parts, B.card ≤ k) ∧ (∀ j, IsProductOver (π j) (ψ j)) ∧
    σ = ∑ j, ((w j : ℝ) : ℂ) • pureOp (ψ j)

/-- The GHZ vector `(|0^N⟩ + |1^N⟩)/√2`. -/
noncomputable def ghz (N : ℕ) : Vec N :=
  fun z => if z = zeroStr N ∨ z = oneStr N then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0

/-- The white-noise GHZ state `ρ(x) = x |GHZ⟩⟨GHZ| + (1 - x) I / 2^N` (Eq. (1)). -/
noncomputable def rhoWN (N : ℕ) (x : ℝ) : Op N :=
  ((x : ℝ) : ℂ) • pureOp (ghz N) + (((1 - x) / 2 ^ N : ℝ) : ℂ) • (1 : Op N)

/-- Representatives of the `2^{N-1} - 1` nontrivial unordered cuts `{A, Aᶜ}`: the side `A`
that is nonempty and does not contain qubit `0`. -/
def cutReps (N : ℕ) : Finset (Finset (Fin N)) :=
  (Finset.univ : Finset (Finset (Fin N))).filter (fun A => A.Nonempty ∧ ∀ i : Fin N, i.val = 0 → i ∉ A)

/-- The cut string `z_A`: `0` on `A` and `1` on `Aᶜ`. -/
def cutStr {N : ℕ} (A : Finset (Fin N)) : Str N := fun i => decide (i ∉ A)

/-- The cut `{A, Aᶜ}` belongs to the partition `π` (written `A ∈ π`): `A` is a union of whole
blocks of `π`. -/
def CutIn {N : ℕ} (π : QPartition N) (A : Finset (Fin N)) : Prop :=
  ∀ B ∈ π.parts, B ⊆ A ∨ Disjoint B A

open Classical in
/-- `y` is a `k`-covering: `y ≥ 0` on cuts and `(M_kᵀ y)_π = ∑_{A ∈ π} y_A ≥ 1` for every
`k`-partition `π`. -/
def IsCovering (N k : ℕ) (y : Finset (Fin N) → ℝ) : Prop :=
  (∀ A, 0 ≤ y A) ∧
    ∀ π : QPartition N, IsKPartition k π → 1 ≤ ∑ A ∈ (cutReps N).filter (fun A => CutIn π A), y A

/-- The value `1ᵀ y = ∑_A y_A` of a covering. -/
def covVal (N : ℕ) (y : Finset (Fin N) → ℝ) : ℝ := ∑ A ∈ cutReps N, y A

open Classical in
/-- `β` is a `k`-packing: `β ≥ 0` and `(M_k β)_A = ∑_{π ∋ A} β_π ≤ 1` for every cut `A`, the sum
running over `k`-partitions `π` that contain the cut. -/
def IsPacking (N k : ℕ) (β : QPartition N → ℝ) : Prop :=
  (∀ π, 0 ≤ β π) ∧
    ∀ A ∈ cutReps N,
      ∑ π ∈ (Finset.univ : Finset (QPartition N)).filter (fun π => IsKPartition k π ∧ CutIn π A),
        β π ≤ 1

open Classical in
/-- The value `1ᵀ β = ∑_π β_π` of a packing (over `k`-partitions). -/
noncomputable def packVal (N k : ℕ) (β : QPartition N → ℝ) : ℝ :=
  ∑ π ∈ (Finset.univ : Finset (QPartition N)).filter (fun π => IsKPartition k π), β π

/-- `Y*(N, k)`: the optimum of the covering LP, `min {1ᵀ y : y ≥ 0, M_kᵀ y ≥ 1}` (Eq. (2)). -/
noncomputable def Ystar (N k : ℕ) : ℝ := sInf (covVal N '' {y | IsCovering N k y})

/-- The threshold `x*_k(N) = 2 Y* / (2^N + 2 Y*)` (Eq. (2)). -/
noncomputable def xstar (N k : ℕ) : ℝ := 2 * Ystar N k / (2 ^ N + 2 * Ystar N k)

/-- `m = ⌈N/k⌉`, the fewest blocks a partition into blocks of at most `k` qubits can have. -/
def minBlocks (N k : ℕ) : ℕ := (N + k - 1) / k

/-- Cut size `min(|A|, N - |A|)` of the cut `{A, Aᶜ}`. -/
def cutSize {N : ℕ} (A : Finset (Fin N)) : ℕ := min A.card (N - A.card)

/-- Binary entropy `H(q) = -q log₂ q - (1-q) log₂ (1-q)`. -/
noncomputable def binEntropy2 (q : ℝ) : ℝ := -q * Real.logb 2 q - (1 - q) * Real.logb 2 (1 - q)

/-- `z` is block-constant on `π`: it takes one value on each block (the set `𝒞_π`). -/
def BlockConst {N : ℕ} (π : QPartition N) (z : Str N) : Prop :=
  ∀ B ∈ π.parts, ∀ i ∈ B, ∀ j ∈ B, z i = z j

/-- `σ` is a single-coherence X state (Eq. (4)): diagonal except for the entries
`⟨0^N|σ|1^N⟩` and `⟨1^N|σ|0^N⟩`. -/
def IsSingleCoherenceX {N : ℕ} (σ : Op N) : Prop :=
  ∀ z z', z ≠ z' → ¬ (z = zeroStr N ∧ z' = oneStr N) → ¬ (z = oneStr N ∧ z' = zeroStr N) →
    σ z z' = 0

/-- The sign `t_π(z)_B = +1` if `z` is `0` on block `B` and `-1` if it is `1` (read at a qubit of
`B`; meaningful for block-constant `z`). -/
noncomputable def blockSign {N : ℕ} (z : Str N) (B : Finset (Fin N)) : ℝ :=
  if h : B.Nonempty then (if z h.choose then -1 else 1) else 1

open Classical in
/-- `μ_π(z) = exp(s · t_π(z))` for `z` block-constant on `π`, and `0` otherwise
(Theorem 2), with tilt `s : Finset (Fin N) → ℝ` read on the blocks of `π`. -/
noncomputable def muTilt {N : ℕ} (π : QPartition N) (s : Finset (Fin N) → ℝ) (z : Str N) : ℝ :=
  if BlockConst π z then Real.exp (∑ B ∈ π.parts, s B * blockSign z B) else 0

/-- `σ` is the twirl average `𝒯(σ)` of Lemma 2: the mean of `U_θ σ U_θ†` over
`θ ∈ (ℤ/4)^N` with `∑_j θ_j ≡ 0 (mod 4)`, where `U_θ = ⊗_j diag(1, i^{θ_j})`; entrywise
`⟨u|U_θ σ U_θ†|v⟩ = i^{∑_j θ_j (u_j - v_j)} σ(u,v)`. -/
noncomputable def twirl {N : ℕ} (σ : Op N) : Op N := fun u v =>
  (1 / ((Finset.univ.filter (fun θ : Fin N → ZMod 4 => ∑ j, θ j = 0)).card : ℂ)) *
    ∑ θ ∈ Finset.univ.filter (fun θ : Fin N → ZMod 4 => ∑ j, θ j = 0),
      Complex.I ^ (∑ j, (θ j).val * (if u j then 1 else 0) + ∑ j, (θ j).val * 3 * (if v j then 1 else 0)) *
        σ u v

end Lyu2026GHZDepth


