-- Prove2me | Definitions.hex_fe.hex_dd.Def_HarrowThesis_UnitaryGates_UnitRes
-- name    : HarrowThesis_UnitaryGates_UnitRes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:36:40.626016+00:00
-- url     : https://prove2.me/theorems/fedd1fa6-2093-5918-85d1-c34241492c9d
-- title:
--   Standard states, channels and the unit resources $[qq]$, $[c\to c]$, $[c\leftarrow c]$ (§1.2.1, Definition 1.18)
-- statement:
--   Maximally mixed $\tau_d$, maximally entangled $\Phi_d$ and maximally correlated $\bar\Phi_d$ states, the perfect quantum, classical and coherent channels (p. 28), and the unit resources of Definition 1.18 (p. 36): ebit $[qq]=\langle\Phi_2\rangle$, cbit $[c\to c]=\langle\overline{\mathrm{id}}_2\rangle$ and the others. This module duplicates the Chapter 1 draft module unchanged, adds the **backward cbit** $[c\leftarrow c]$ (the perfect classical channel from Bob to Alice, needed for $CC(U)$ and $CCE(U)$, pp. 60–61), and drops the Theorem 1.41 state that Chapter 2 does not use.
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, §1.2.1, p. 28, and Definition 1.18, pp. 36–37

import Mathlib
import Definitions.hex_e1.hex_be.Def_HarrowThesis_UnitaryGates_AsymRes

/-!
# Standard states, channels and unit resources (Harrow, §1.2.1 and Definition 1.18)

Harrow, arXiv:quant-ph/0512255v1, §1.2.1 (p. 28) and Definition 1.18 (pp. 36–37). A
`d`-dimensional system with distinguished basis `{|x⟩}` is `Fin d`.

This module duplicates the Chapter 1 draft `HarrowThesis.Resources` (chunk 01, not yet published:
drafts cannot import drafts) in the Chapter 2 sub-namespace, unchanged, with the backward cbit
`[c ← c]` added (needed by `CC(U)` and `CCE(U)`, pp. 60–61) and the Theorem 1.41 state dropped.
-/

open scoped Matrix ComplexOrder MatrixMap

namespace HarrowThesis.UnitaryGates

/-- The maximally mixed state `τ_d = 𝟙_d / d` (p. 28). -/
noncomputable def tau (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  (d : ℂ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)

/-- The standard maximally entangled state `|Φ_d⟩⟨Φ_d|^{AB}`,
`|Φ_d⟩ = d^{-1/2} Σ_x |x⟩^A|x⟩^B` (p. 28). -/
noncomputable def maxEnt (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun i j => if i.1 = i.2 ∧ j.1 = j.2 then (d : ℂ)⁻¹ else 0

/-- The maximally correlated ("classical") state
`Φ̄_d^{X_A X_B} = d^{-1} Σ_x |x⟩⟨x|^{X_A} ⊗ |x⟩⟨x|^{X_B}` (p. 28). -/
noncomputable def maxCorr (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun i j => if i = j ∧ i.1 = i.2 then (d : ℂ)⁻¹ else 0

/-- The perfect quantum channel `id_d : A′ → B`, the isometry `Σ_x |x⟩^B⟨x|^{A′}` (p. 28); the
output is `A B = (trivial) × Fin d`. -/
noncomputable def idChan (d : ℕ) : MatrixMap (Fin d) (Unit × Fin d) ℂ :=
  MatrixMap.conj (fun (p : Unit × Fin d) (x : Fin d) => if p.2 = x then (1 : ℂ) else 0)

/-- The perfect classical channel (completely dephasing channel) `\overline{id}_d : X_{A′} → X_B`,
Kraus representation `{|x⟩^{X_B}⟨x|^{X_{A′}}}_{x ∈ [d]}` (p. 28). -/
noncomputable def cidChan (d : ℕ) : MatrixMap (Fin d) (Unit × Fin d) ℂ :=
  MatrixMap.of_kraus (fun (x : Fin d) (p : Unit × Fin d) (y : Fin d) =>
      if p.2 = x ∧ y = x then (1 : ℂ) else 0)
    (fun (x : Fin d) (p : Unit × Fin d) (y : Fin d) => if p.2 = x ∧ y = x then (1 : ℂ) else 0)

/-- The coherent channel `Δ_d : A′ → AB`, the isometry `Σ_x |x⟩^A|x⟩^B⟨x|^{A′}` (p. 28). -/
noncomputable def cohChan (d : ℕ) : MatrixMap (Fin d) (Fin d × Fin d) ℂ :=
  MatrixMap.conj (fun (p : Fin d × Fin d) (x : Fin d) => if p.1 = x ∧ p.2 = x then (1 : ℂ) else 0)

/-- Slot of a channel from Alice's `d`-dimensional input with **no test state** (a proper dynamic
resource: `A′ = A^abs`, `A^rel B^rel = ∅`), outputs `Ao` (Alice) and `Bo` (Bob). -/
def chanSlotAbs (d : ℕ) (Ao Bo : Type) [Fintype Ao] [Fintype Bo] [DecidableEq Ao]
    [DecidableEq Bo] : Slot where
  Aabs := Fin d
  Arel := Unit
  Babs := Unit
  Brel := Unit
  Aout := Ao
  Bout := Bo
  ω := 1

/-- Slot of a channel from Alice's `d`-dimensional input **relative to the maximally mixed test
state** `τ_d^{A′}` (`A′ = A^rel`, test state `τ_d`), outputs `Ao`, `Bo`. -/
noncomputable def chanSlotTau (d : ℕ) (Ao Bo : Type) [Fintype Ao] [Fintype Bo] [DecidableEq Ao]
    [DecidableEq Bo] : Slot where
  Aabs := Unit
  Arel := Fin d
  Babs := Unit
  Brel := Unit
  Aout := Ao
  Bout := Bo
  ω := fun i j => tau d i.1 j.1

/-- The proper dynamic resource `N` of a channel `N : A′ → AB` with `d`-dimensional input. -/
noncomputable def chanAbs {d : ℕ} {Ao Bo : Type} [Fintype Ao] [Fintype Bo] [DecidableEq Ao]
    [DecidableEq Bo] (N : MatrixMap (Fin d) (Ao × Bo) ℂ) : FinRes where
  slot := chanSlotAbs d Ao Bo
  op := N ∘ₗ MatrixMap.submatrix ℂ (fun x : Fin d => ((x, ()), ((), ())))

/-- The relative resource `(N : τ_d^{A′})` of a channel `N : A′ → AB` with `d`-dimensional input. -/
noncomputable def chanTau {d : ℕ} {Ao Bo : Type} [Fintype Ao] [Fintype Bo] [DecidableEq Ao]
    [DecidableEq Bo] (N : MatrixMap (Fin d) (Ao × Bo) ℂ) : FinRes where
  slot := chanSlotTau d Ao Bo
  op := N ∘ₗ MatrixMap.submatrix ℂ (fun x : Fin d => (((), x), ((), ())))

/-- ebit `[q q] := ⟨Φ₂⟩` (Definition 1.18, p. 36). -/
noncomputable def ebit : AsymRes := AsymRes.iid (staticRes (maxEnt 2))
/-- rbit `[c c] := ⟨Φ̄₂⟩` (Definition 1.18). -/
noncomputable def rbit : AsymRes := AsymRes.iid (staticRes (maxCorr 2))
/-- qubit `[q → q] := ⟨id₂⟩` (Definition 1.18). -/
noncomputable def qubit : AsymRes := AsymRes.iid (chanAbs (idChan 2))
/-- cbit `[c → c] := ⟨\overline{id}₂⟩` (Definition 1.18). -/
noncomputable def cbit : AsymRes := AsymRes.iid (chanAbs (cidChan 2))
/-- cobit `[[c → c]] := ⟨Δ₂⟩` (Definition 1.18); also written `[q → qq]` (p. 43, and the footnote on
p. 77: "Other work [DHW05, Dev05b] uses [q → qq] to denote cobits"). -/
noncomputable def cobit : AsymRes := AsymRes.iid (chanAbs (cohChan 2))
/-- `[q → q : τ] := ⟨id₂ : τ₂⟩` (p. 36). -/
noncomputable def qubitTau : AsymRes := AsymRes.iid (chanTau (idChan 2))
/-- `[c → c : τ] := ⟨\overline{id}₂ : τ₂⟩` (p. 36). -/
noncomputable def cbitTau : AsymRes := AsymRes.iid (chanTau (cidChan 2))
/-- `[[c → c : τ]] := ⟨Δ₂ : τ₂⟩` (p. 37). -/
noncomputable def cobitTau : AsymRes := AsymRes.iid (chanTau (cohChan 2))

/-- Slot of a channel from **Bob's** `d`-dimensional input with no test state (a proper dynamic
resource: `B′ = B^abs`, no relative systems), outputs `Ao` (Alice) and `Bo` (Bob). -/
def chanSlotAbsBack (d : ℕ) (Ao Bo : Type) [Fintype Ao] [Fintype Bo] [DecidableEq Ao]
    [DecidableEq Bo] : Slot where
  Aabs := Unit
  Arel := Unit
  Babs := Fin d
  Brel := Unit
  Aout := Ao
  Bout := Bo
  ω := 1

/-- The perfect classical channel from Bob to Alice, `\overline{id}_d : X_{B′} → X_A`, Kraus
representation `{|x⟩^{X_A}⟨x|^{X_{B′}}}_{x ∈ [d]}` (p. 28, with the roles of Alice and Bob
exchanged); the output is `A B = Fin d × (trivial)`. -/
noncomputable def cidChanBack (d : ℕ) : MatrixMap (Fin d) (Fin d × Unit) ℂ :=
  MatrixMap.of_kraus (fun (x : Fin d) (p : Fin d × Unit) (y : Fin d) =>
      if p.1 = x ∧ y = x then (1 : ℂ) else 0)
    (fun (x : Fin d) (p : Fin d × Unit) (y : Fin d) => if p.1 = x ∧ y = x then (1 : ℂ) else 0)

/-- The proper dynamic resource of a channel `N : B′ → AB` with Bob's `d`-dimensional input. -/
noncomputable def chanAbsBack {d : ℕ} {Ao Bo : Type} [Fintype Ao] [Fintype Bo] [DecidableEq Ao]
    [DecidableEq Bo] (N : MatrixMap (Fin d) (Ao × Bo) ℂ) : FinRes where
  slot := chanSlotAbsBack d Ao Bo
  op := N ∘ₗ MatrixMap.submatrix ℂ (fun x : Fin d => (((), ()), (x, ())))

/-- Backward cbit `[c ← c] := ⟨\overline{id}₂⟩` from Bob to Alice (Definition 1.18, p. 36, with
the direction reversed; used in `CC(U)` and `CCE(U)`, pp. 60–61). -/
noncomputable def cbitBack : AsymRes := AsymRes.iid (chanAbsBack (cidChanBack 2))

end HarrowThesis.UnitaryGates


