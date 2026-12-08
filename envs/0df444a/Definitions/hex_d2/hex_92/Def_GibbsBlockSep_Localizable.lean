-- Prove2me | Definitions.hex_d2.hex_92.Def_GibbsBlockSep_Localizable
-- name    : GibbsBlockSep_Localizable
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:28:39.418968+00:00
-- url     : https://prove2.me/theorems/d2923edd-0f99-5da4-b493-ff3600e43775
-- title:
--   Measurements separable across single sites, post-measurement states, localizable entanglement $L^E_{A,C}$ (Eq. (5)), cyclic distance
-- statement:
--   Fix disjoint regions $A,C$ of the ring and let $B=(A\cup C)^c$.
--
--   * **Separable states.** `IsSepAC A C σ` says that the operator $\sigma$ on $A\cup C$ is $\sum_iL_i\otimes R_i$, with $L_i\succeq0$ on $A$ and $R_i\succeq0$ on $C$.
--   * **Measurements.** A `SiteSepMeasurement B` is a finite family of POVM elements $\mathbb 1_A\otimes P^{(j)}_B\otimes\mathbb 1_C$ that sum to $\mathbb 1$. Each $P^{(j)}_B$ is a finite sum of tensor products of single-site PSD operators on the sites of $B$. Every LOCC POVM on the single sites $B_i$ of $B$ has this form.
--   * **Post-measurement states.** $p_j=\operatorname{tr}((\mathbb 1\otimes P^{(j)}\otimes\mathbb 1)\rho)$ and $\rho^{(j)}_{AC}=\operatorname{tr}_B((\mathbb 1\otimes P^{(j)}\otimes\mathbb 1)\rho)/p_j$.
--   * **Average entanglement.** `avgEntanglement` is $\sum_{j:p_j>0}p_jE(\rho^{(j)}_{AC})$.
--   * **Localizable entanglement.** `localizableEnt` is $L^E_{A,C}(\rho)=\sup_P\sum_jp_jE(\rho^{(j)}_{AC})$ (Eq. (5)).
--   * **Cyclic distance.** `cycDist N a c` is $\min(|a-c|,N-|a-c|)$.
-- source:
--   Pilatowsky-Cameo, Styliaris, Bakshi, Malz, One-dimensional quantum Gibbs states in constant circuit depth, arXiv:2609.35973v1, Eq. (5), p. 2

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_db.hex_6e.Def_GibbsBlockSep_Ring

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

noncomputable section

namespace GibbsBlockSep

open Classical
open ThermalMPSChain

variable {N : ℕ}

/-- Restriction of a configuration of the qubits of `A ∪ C` to the qubits of `A`. -/
def restrictLeft (A C : Finset (Fin N)) (x : (A ∪ C : Finset (Fin N)) → Fin 2) : A → Fin 2 :=
  fun a => x ⟨a.1, Finset.mem_union_left C a.2⟩

/-- Restriction of a configuration of the qubits of `A ∪ C` to the qubits of `C`. -/
def restrictRight (A C : Finset (Fin N)) (x : (A ∪ C : Finset (Fin N)) → Fin 2) : C → Fin 2 :=
  fun c => x ⟨c.1, Finset.mem_union_right A c.2⟩

/-- An operator `σ` on the qubits of `A ∪ C` (`A`, `C` disjoint) is separable across `A : C`:
`σ = ∑_i L_i ⊗ R_i`, a finite sum of tensor products of positive semidefinite operators `L_i` on `A`
and `R_i` on `C`. -/
def IsSepAC (A C : Finset (Fin N))
    (σ : Matrix ((A ∪ C : Finset (Fin N)) → Fin 2) ((A ∪ C : Finset (Fin N)) → Fin 2) ℂ) : Prop :=
  ∃ (T : ℕ) (L : Fin T → Matrix (A → Fin 2) (A → Fin 2) ℂ) (R : Fin T → Matrix (C → Fin 2) (C → Fin 2) ℂ),
    (∀ i, (L i).PosSemidef ∧ (R i).PosSemidef) ∧
    σ = ∑ i, fun x y => L i (restrictLeft A C x) (restrictLeft A C y) *
      R i (restrictRight A C x) (restrictRight A C y)

/-- A measurement on the qubits of `B`, separable across the single sites of `B` (Eq. (5)): a finite
family of POVM elements `1 ⊗ P^{(j)}_B` summing to the identity, each `P^{(j)}_B` a finite sum of
tensor products `⊗_{b ∈ B} Q_b` of single-site positive semidefinite operators (the identity on
the sites outside `B`). Every LOCC POVM on the single sites of `B` has this form. -/
structure SiteSepMeasurement (B : Finset (Fin N)) where
  J : ℕ
  T : Fin J → ℕ
  Q : (j : Fin J) → Fin (T j) → Fin N → Matrix (Fin 2) (Fin 2) ℂ
  off : ∀ j t i, i ∉ B → Q j t i = 1
  psd : ∀ j t i, i ∈ B → (Q j t i).PosSemidef
  complete : ∑ j, ∑ t, siteProd (Q j t) = 1

namespace SiteSepMeasurement

variable {B : Finset (Fin N)}

/-- The POVM element `1_A ⊗ P^{(j)}_B ⊗ 1_C` of outcome `j`. -/
def effect (P : SiteSepMeasurement B) (j : Fin P.J) : Op N := ∑ t, siteProd (P.Q j t)

end SiteSepMeasurement

/-- The probability `p_j = tr((1_A ⊗ P^{(j)}_B ⊗ 1_C) ρ)` of outcome `j`. -/
def outcomeProb {B : Finset (Fin N)} (P : SiteSepMeasurement B) (ρ : Op N) (j : Fin P.J) : ℝ :=
  (Matrix.trace (P.effect j * ρ)).re

/-- The normalized post-measurement state
`ρ^{(j)}_{AC} = tr_B((1_A ⊗ P^{(j)}_B ⊗ 1_C) ρ) / p_j` on `A ∪ C`, with `B` the complement of `A ∪ C`. -/
def postState (A C : Finset (Fin N)) (P : SiteSepMeasurement ((A ∪ C)ᶜ)) (ρ : Op N) (j : Fin P.J) :
    Matrix ((A ∪ C : Finset (Fin N)) → Fin 2) ((A ∪ C : Finset (Fin N)) → Fin 2) ℂ :=
  (((outcomeProb P ρ j)⁻¹ : ℝ) : ℂ) • ptraceOnto (A ∪ C) (P.effect j * ρ)

/-- The average entanglement `∑_j p_j E(ρ^{(j)}_{AC})` after the measurement `P` (outcomes with
`p_j = 0` contribute nothing). -/
def avgEntanglement (A C : Finset (Fin N))
    (E : Matrix ((A ∪ C : Finset (Fin N)) → Fin 2) ((A ∪ C : Finset (Fin N)) → Fin 2) ℂ → ℝ)
    (P : SiteSepMeasurement ((A ∪ C)ᶜ)) (ρ : Op N) : ℝ :=
  ∑ j, if 0 < outcomeProb P ρ j then outcomeProb P ρ j * E (postState A C P ρ j) else 0

/-- The localizable entanglement (Eq. (5)) `L^E_{A,C}(ρ) = sup_P ∑_j p_j E(ρ^{(j)}_{AC})`, the
supremum over measurements on `B = (A ∪ C)ᶜ` separable across its single sites. -/
def localizableEnt (A C : Finset (Fin N))
    (E : Matrix ((A ∪ C : Finset (Fin N)) → Fin 2) ((A ∪ C : Finset (Fin N)) → Fin 2) ℂ → ℝ)
    (ρ : Op N) : ℝ :=
  sSup {v : ℝ | ∃ P : SiteSepMeasurement ((A ∪ C)ᶜ), v = avgEntanglement A C E P ρ}

/-- The distance `min(|a - c|, N - |a - c|)` between two sites of the ring. -/
def cycDist (N : ℕ) (a c : Fin N) : ℕ :=
  min (Int.natAbs ((a.val : ℤ) - c.val)) (N - Int.natAbs ((a.val : ℤ) - c.val))

end GibbsBlockSep


