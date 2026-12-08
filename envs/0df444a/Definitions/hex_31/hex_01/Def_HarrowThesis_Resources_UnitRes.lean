-- Prove2me | Definitions.hex_31.hex_01.Def_HarrowThesis_Resources_UnitRes
-- name    : HarrowThesis_Resources_UnitRes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:21:40.913626+00:00
-- url     : https://prove2.me/theorems/3101caac-1c56-596d-8510-68eead52cb08
-- title:
--   Standard states and channels ($\Phi_d$, $\overline\Phi_d$, $\tau_d$, $\mathrm{id}_d$, $\overline{\mathrm{id}}_d$, $\Delta_d$) and the unit resources of Definition 1.18
-- statement:
--   (p. 28) For $d$-dimensional systems with distinguished bases: $|\Phi_d\rangle=d^{-1/2}\sum_x|x\rangle^A|x\rangle^B$; $\overline\Phi_d=d^{-1}\sum_x|x\rangle\langle x|^{X_A}\otimes|x\rangle\langle x|^{X_B}$; $\tau_d=\mathbb 1_d/d$; the perfect quantum channel $\mathrm{id}_d$ (isometry $\sum_x|x\rangle^B\langle x|^{A'}$); the perfect classical channel $\overline{\mathrm{id}}_d$ (Kraus operators $\{|x\rangle^{X_B}\langle x|^{X_{A'}}\}_x$); the coherent channel $\Delta_d$ (isometry $\sum_x|x\rangle^A|x\rangle^B\langle x|^{A'}$). A channel from Alice's input gives a proper dynamic resource (`chanAbs`, no test state) or the resource relative to $\tau_d^{A'}$ (`chanTau`).
--
--   **Definition 1.18** (pp. 36–37): ebit $[q\,q]:=\langle\Phi_2\rangle$, rbit $[c\,c]:=\langle\overline\Phi_2\rangle$, qubit $[q\to q]:=\langle\mathrm{id}_2\rangle$, cbit $[c\to c]:=\langle\overline{\mathrm{id}}_2\rangle$, cobit $[\![c\to c]\!]:=\langle\Delta_2\rangle$ (also written $[q\to qq]$, footnote p. 77), and $[q\to q:\tau]:=\langle\mathrm{id}_2:\tau_2\rangle$, $[c\to c:\tau]:=\langle\overline{\mathrm{id}}_2:\tau_2\rangle$, $[\![c\to c:\tau]\!]:=\langle\Delta_2:\tau_2\rangle$. `flaggedState p ρ` is the state $\sigma^{AX_ABX_B}=\sum_xp_x|x\rangle\langle x|^{X_A}\otimes|x\rangle\langle x|^{X_B}\otimes\rho_x^{AB}$ of Theorem 1.41.
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, p. 28 and Definition 1.18, pp. 36–37

import Mathlib
import Definitions.hex_c3.hex_f6.Def_HarrowThesis_Resources_AsymRes

/-!
# Standard states, channels and unit resources (Harrow, §1.2.1 and Definition 1.18)

Harrow, arXiv:quant-ph/0512255v1, §1.2.1 (p. 28) and Definition 1.18 (pp. 36–37). A
`d`-dimensional system with distinguished basis `{|x⟩}` is `Fin d`.
-/

open scoped Matrix ComplexOrder MatrixMap

namespace HarrowThesis.Resources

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

/-- The flagged ensemble state of Theorem 1.41 (p. 43),
`σ^{A X_A B X_B} = Σ_x p_x |x⟩⟨x|^{X_A} ⊗ |x⟩⟨x|^{X_B} ⊗ ρ_x^{AB}`: Alice holds `A X_A`, Bob `B X_B`. -/
noncomputable def flaggedState {X A B : Type} [DecidableEq X] (p : X → ℝ) (ρ : X → Matrix (A × B) (A × B) ℂ) :
    Matrix ((A × X) × (B × X)) ((A × X) × (B × X)) ℂ :=
  fun i j => if i.1.2 = i.2.2 ∧ j.1.2 = j.2.2 ∧ i.1.2 = j.1.2 then
    (p i.1.2 : ℂ) * ρ i.1.2 (i.1.1, i.2.1) (j.1.1, j.2.1) else 0

end HarrowThesis.Resources


