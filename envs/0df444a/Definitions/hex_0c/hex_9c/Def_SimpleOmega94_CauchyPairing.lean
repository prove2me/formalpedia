-- Prove2me | Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
-- name    : SimpleOmega94_CauchyPairing
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-14T09:15:20.924327+00:00
-- url     : https://prove2.me/theorems/0c9c5414-c3bd-5306-9ccd-2e1ec488126f
-- title:
--   Exterior algebra $\Lambda$, Pfaffians, and Cauchy-pairing tensors $C(h; z)$
-- statement:
--   Concrete denominator-free definitions for Sections 3.2, 5, and 7.3: strict-partition bases `StrictPart m` of the half-integer graded spaces $V_{m/2} \subset \Lambda$ and `StrictPartPow r m` of $V_{m/2}^{(r)} \subset \Lambda^{\otimes r}$, recursive Pfaffians over arbitrary commutative rings (`pfaffianList`), the Cauchy skew kernel $\kappa_{z,w}(\psi_m, \psi_n) = (-1)^m \binom{m+n}{m}(z - w)^{-(m+n+1)}$, the Cauchy-pairing tensor $C(h; z)$ and its $r$-species power $C^{(r)}(e; z)$, and the normalized width $w_N(h) = c_0\sqrt{h}/N$ with $c_0 = \pi/\sqrt{3}$.
-- source:
--   Self-contained proof of omega = 9/4, Sections 3.2, 5, and 7.3

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false

/-! # Exterior algebra `Λ`, Pfaffians, and the Cauchy-pairing tensor `C(h; z)`

Concrete, denominator-free definitions for Sections 3.2, 5, and 7.3:
- `StrictPart m`: strict partitions `I : Finset ℕ` with `∑ i ∈ I, (2*i + 1) = m`,
  indexing a basis of the half-integer graded piece `V_{m/2}` of the exterior algebra `Λ`.
- `StrictPartPow r m`: basis of `V_{m/2}^{(r)} ⊆ Λ^{⊗ r}`.
- `pfaffianList`: recursive Pfaffian over any `CommRing R` (works in all characteristics,
  including characteristic `2`).
- `cauchyKernel`, `cauchyTensorObj`, `cauchyTensorPowObj`: the Cauchy-pairing tensor `C(h; z)`
  and its `r`-species product `C^{(r)}(e; z)`. -/

noncomputable section

open PiTensorProduct BigOperators
open scoped Classical

namespace SimpleOmega94

/-! ## Concrete basis of `Λ = ⨁_{m ≥ 0} V_{m/2}` and `Λ^{⊗ r}` -/

/-- Basis element of `V_{m/2}`: a finite set `I` of generator indices with
`2 · h(I) = ∑ i ∈ I, (2*i + 1) = m`. -/
abbrev StrictPart (m : ℕ) : Type :=
  { I : Finset ℕ // ∑ i ∈ I, (2 * i + 1) = m }

lemma strictPart_subset_range {m : ℕ} (I : StrictPart m) : I.1 ⊆ Finset.range m := by
  intro i hi
  rw [Finset.mem_range]
  have hle : 2 * i + 1 ≤ ∑ j ∈ I.1, (2 * j + 1) :=
    Finset.single_le_sum (f := fun j => 2 * j + 1) (fun _ _ => Nat.zero_le _) hi
  omega

/-- Finite type instance on `StrictPart m` (subset of `powerset (range m)`). -/
instance instFintypeStrictPart (m : ℕ) : Fintype (StrictPart m) :=
  Fintype.ofInjective
    (fun I : StrictPart m => (⟨I.1, Finset.mem_powerset.mpr (strictPart_subset_range I)⟩ :
      { S : Finset ℕ // S ∈ (Finset.range m).powerset }))
    (fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))

/-- Dimension `dim V_{m/2}` of the energy-`m/2` graded piece of `Λ`. -/
def strictPartDim (m : ℕ) : ℕ :=
  Fintype.card (StrictPart m)

/-- Basis element of `V_{m/2}^{(r)} ⊆ Λ^{⊗ r}`: an `r`-tuple of strict partitions
whose total doubled energy equals `m`. -/
abbrev StrictPartPow (r m : ℕ) : Type :=
  { I : Fin r → Finset ℕ // ∑ s : Fin r, ∑ i ∈ I s, (2 * i + 1) = m }

lemma strictPartPow_subset_range {r m : ℕ} (I : StrictPartPow r m) (s : Fin r) :
    I.1 s ⊆ Finset.range m := by
  intro i hi
  rw [Finset.mem_range]
  have h1 : 2 * i + 1 ≤ ∑ j ∈ I.1 s, (2 * j + 1) :=
    Finset.single_le_sum (f := fun j => 2 * j + 1) (fun _ _ => Nat.zero_le _) hi
  have h2 : (∑ j ∈ I.1 s, (2 * j + 1)) ≤ ∑ t : Fin r, ∑ j ∈ I.1 t, (2 * j + 1) :=
    Finset.single_le_sum (f := fun t => ∑ j ∈ I.1 t, (2 * j + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
  omega

/-- Finite type instance on `StrictPartPow r m`. -/
instance instFintypeStrictPartPow (r m : ℕ) : Fintype (StrictPartPow r m) :=
  Fintype.ofInjective
    (fun I : StrictPartPow r m => fun s : Fin r =>
      (⟨I.1 s, Finset.mem_powerset.mpr (strictPartPow_subset_range I s)⟩ :
        { S : Finset ℕ // S ∈ (Finset.range m).powerset }))
    (fun _ _ h => Subtype.ext (funext fun s => congrArg Subtype.val (congrFun h s)))

/-- Dimension `dim V_{m/2}^{(r)}` of the energy-`m/2` graded piece of `Λ^{⊗ r}`. -/
def strictPartPowDim (r m : ℕ) : ℕ :=
  Fintype.card (StrictPartPow r m)

/-! ## Recursive Pfaffian over any commutative ring -/

/-- Recursive Pfaffian of a skew pairing `M : α → α → R` along an ordered list `l : List α`:
`Pf([]) = 1`, `Pf([a]) = 0`, and
`Pf(a :: rest) = ∑ j, (-1)^j · M a (rest[j]) · Pf(rest.eraseIdx j)`. -/
def pfaffianList {α R : Type} [CommRing R] (M : α → α → R) : List α → R
  | [] => 1
  | [_] => 0
  | a :: b :: rest =>
    let tail := b :: rest
    ∑ j : Fin tail.length,
      (-1 : R) ^ j.1 * M a (tail.get j) * pfaffianList M (tail.eraseIdx j.1)
termination_by l => l.length
decreasing_by
  have hj := j.2
  simp only [List.length_eraseIdx, List.length_cons] at hj ⊢
  split_ifs <;> omega

/-! ## Cauchy kernel and Cauchy-pairing tensors `C(h; z)` and `C^{(r)}(e; z)` -/

/-- Cauchy skew pairing `κ_{z,w}(ψ_m, ψ_n) = (-1)^m · C(m+n, m) · (z - w)^{-(m+n+1)}`
for distinct `z, w ∈ K` (and `0` when `z = w`). -/
def cauchyKernel {K : Type} [Field K] (z w : K) (m n : ℕ) : K :=
  if z = w then 0
  else (-1 : K) ^ m * (Nat.choose (m + n) m : K) * (z - w)⁻¹ ^ (m + n + 1)

/-- Distinct-site Cauchy pairing on `(site, generator)` pairs `(Fin k × ℕ)`. -/
def cauchyPairEntry {K : Type} [Field K] {k : ℕ} (z : Fin k → K) (a b : Fin k × ℕ) : K :=
  if a.1 = b.1 then 0 else cauchyKernel (z a.1) (z b.1) a.2 b.2

/-- Ordered list of `(site, generator)` vertices extracted from a tuple of strict partitions. -/
def cauchyVerts {k : ℕ} {m : Fin k → ℕ} (I : ∀ s : Fin k, StrictPart (m s)) :
    List (Fin k × ℕ) :=
  (List.finRange k).flatMap fun s =>
    ((I s).1.sort (· ≤ ·)).map fun g => (s, g)

/-- The Cauchy-pairing tensor `C(m/2; z)` on `k` sites with half-integer energies `m s / 2`
over a field `K`, living in `⨂_s (StrictPart (m s) → K)`. -/
def cauchyTensorObj (K : Type) [Field K] {k : ℕ} (z : Fin k → K) (m : Fin k → ℕ) :
    MME.TensorObj K k where
  V := fun s => StrictPart (m s) → K
  acg := fun _ => inferInstance
  mod := fun _ => inferInstance
  fin := fun _ => inferInstance
  t := ∑ I : ∀ s : Fin k, StrictPart (m s),
    pfaffianList (cauchyPairEntry z) (cauchyVerts I) •
      tprod K (s := fun s => StrictPart (m s) → K) (fun s => Pi.single (I s) (1 : K))

/-- Same-species, distinct-site Cauchy pairing on `(species, site, generator)` triples. -/
def cauchyPowPairEntry {K : Type} [Field K] {r k : ℕ} (z : Fin k → K)
    (a b : Fin r × Fin k × ℕ) : K :=
  if a.1 = b.1 ∧ a.2.1 ≠ b.2.1 then cauchyKernel (z a.2.1) (z b.2.1) a.2.2 b.2.2 else 0

/-- Ordered list of `(species, site, generator)` vertices for `C^{(r)}(e; z)`. -/
def cauchyPowVerts {r k : ℕ} {m : Fin k → ℕ} (I : ∀ s : Fin k, StrictPartPow r (m s)) :
    List (Fin r × Fin k × ℕ) :=
  (List.finRange r).flatMap fun sp =>
    (List.finRange k).flatMap fun s =>
      (((I s).1 sp).sort (· ≤ ·)).map fun g => (sp, s, g)

/-- The `r`-species Cauchy-pairing tensor `C^{(r)}(m/2; z)` on `k` sites (Section 7.3). -/
def cauchyTensorPowObj (K : Type) [Field K] (r : ℕ) {k : ℕ} (z : Fin k → K) (m : Fin k → ℕ) :
    MME.TensorObj K k where
  V := fun s => StrictPartPow r (m s) → K
  acg := fun _ => inferInstance
  mod := fun _ => inferInstance
  fin := fun _ => inferInstance
  t := ∑ I : ∀ s : Fin k, StrictPartPow r (m s),
    pfaffianList (cauchyPowPairEntry z) (cauchyPowVerts I) •
      tprod K (s := fun s => StrictPartPow r (m s) → K) (fun s => Pi.single (I s) (1 : K))

/-- Dimension growth constant `c_0 = π / √3` (Lemma 3.3). -/
def lambdaConst : ℝ := Real.pi / Real.sqrt 3

/-- Normalized leg width `w_N(m/2) = c_0 · √(m / 2) / N` (Section 5). -/
def normWidth (N m : ℕ) : ℝ :=
  lambdaConst * Real.sqrt ((m : ℝ) / 2) / (N : ℝ)

end SimpleOmega94


