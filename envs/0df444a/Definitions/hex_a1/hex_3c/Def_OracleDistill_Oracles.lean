-- Prove2me | Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
-- name    : OracleDistill_Oracles
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:32:16.084581+00:00
-- url     : https://prove2.me/theorems/a13c2746-e4bd-5c38-bb78-67bd7db8c6b9
-- title:
--   Boolean oracles, weight-w_P noise, i.i.d. noisy oracles, repetition code and stage 1, fractional and continuous-time oracles
-- statement:
--   O_f|x⟩|y⟩ = |x⟩Z^{f(x)}|y⟩ on n index and m response qubits; weight-w_P (phase-)noise channels (Kraus operators in the span of Pauli (Z) strings of weight ≤ w_P); noisy oracles E_f ∘ O_f with E_f on the index register; D_p^{⊗(n+m)} ∘ O_f and (D^Z_p)^{⊗(n+m)} ∘ O_f; the repetition code V = |000⟩⟨0| + |111⟩⟨1|, its recovery with Kraus operators V†ΠX_s, and stage 1 (the oracle acting on the third qubit of each block) on k qubits, on the index register only, or on all n + m qubits; O_f(θ) = e^{−iθH_f}, the two-sided noisy fractional oracle D_{p_θ}^{⊗} ∘ O_f(θ) ∘ D_{p_θ}^{⊗}, the Lindbladian L_f and e^{θL_f}.
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Sec. IV A, p. 7; Eqs. (B1)-(B4), p. 33; Eqs. (H1)-(H4), p. 97

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels

/-!
# Oracle Distillation — Boolean, noisy, fractional and continuous-time oracles; stage 1

R. Shen and S. Choi, *Oracle Distillation*, arXiv:2609.31596v1: Sec. IV A (PDF 7), Eq. (B1)-(B4)
(PDF 33), Appendix H, Eqs. (H1)-(H4) (PDF 97).

The oracle register is `Bits n × Bits m`: the first `n` qubits are the index register, the last
`m` qubits the response register. The Boolean oracle uses the phase convention
`O_f|x⟩|y⟩ = |x⟩ Z^{f(x)} |y⟩ = (-1)^{f(x)·y} |x⟩|y⟩` (Eq. (10)).
-/

noncomputable section
open Matrix
open scoped Kronecker

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- The unitary `O_f|x⟩|y⟩ = |x⟩ Z^{f(x)} |y⟩` of a Boolean function `f : {0,1}^n → {0,1}^m`
(Eq. (10), PDF 7). -/
def boolOracleU {n m : ℕ} (f : Bits n → Bits m) : Matrix (Bits n × Bits m) (Bits n × Bits m) ℂ :=
  diagonal fun xy => sgn (f xy.1) xy.2

/-- The Boolean oracle `O_f(·) = O_f (·) O_f†` (Eq. (10), PDF 7). -/
def boolOracle {n m : ℕ} (f : Bits n → Bits m) : Superop (Bits n × Bits m) (Bits n × Bits m) :=
  conjChan (boolOracleU f)

/-- The span of the Pauli strings `X^a Z^b` of weight `|supp a ∪ supp b| ≤ w` on `k` qubits. -/
def pauliSpan (k w : ℕ) : Submodule ℂ (Matrix (Bits k) (Bits k) ℂ) :=
  Submodule.span ℂ {M | ∃ a b : Bits k, weight (orB a b) ≤ w ∧ M = xStr a * zStr b}

/-- The span of the `Z` strings `Z^b` of weight `|b| ≤ w` on `k` qubits. -/
def zSpan (k w : ℕ) : Submodule ℂ (Matrix (Bits k) (Bits k) ℂ) :=
  Submodule.span ℂ {M | ∃ b : Bits k, weight b ≤ w ∧ M = zStr b}

/-- A weight-`w_P` noise channel on `k` qubits (Sec. IV A, PDF 7; Eq. (B2), PDF 33): a channel
admitting a Kraus representation in which every Kraus operator is a linear combination of Pauli
strings of weight at most `w_P`. -/
def IsWeightNoise {k : ℕ} (wP : ℕ) (E : Superop (Bits k) (Bits k)) : Prop :=
  IsChannel E ∧ ∃ (j : ℕ) (K : Fin j → Matrix (Bits k) (Bits k) ℂ),
    E = krausMap K ∧ ∀ i, K i ∈ pauliSpan k wP

/-- A weight-`w_P` phase-noise channel on `k` qubits (PDF 7, 33): every Kraus operator of some
Kraus representation is a linear combination of `Z` strings of weight at most `w_P`. -/
def IsWeightPhaseNoise {k : ℕ} (wP : ℕ) (E : Superop (Bits k) (Bits k)) : Prop :=
  IsChannel E ∧ ∃ (j : ℕ) (K : Fin j → Matrix (Bits k) (Bits k) ℂ),
    E = krausMap K ∧ ∀ i, K i ∈ zSpan k wP

/-- The noisy Boolean oracle `Õ_f = E_f ∘ O_f` whose noise channel `E_f` acts on the index register
(Eq. (11), PDF 7): `(E_f ⊗ I_response) ∘ O_f`. -/
def idxNoisyOracle {n m : ℕ} (E : Superop (Bits n) (Bits n)) (f : Bits n → Bits m) :
    Superop (Bits n × Bits m) (Bits n × Bits m) :=
  tensorMap E (idS (Bits m)) ∘ₗ boolOracle f

/-- The i.i.d.-depolarizing Boolean oracle `Õ^iid_f = D_p^{⊗(n+m)} ∘ O_f` (Eq. (12), PDF 7). -/
def iidDepolOracle {n m : ℕ} (p : ℝ) (f : Bits n → Bits m) :
    Superop (Bits n × Bits m) (Bits n × Bits m) :=
  iidOn (depol p) n m ∘ₗ boolOracle f

/-- The i.i.d.-dephasing Boolean oracle `Õ^{iid,Z}_f = (D^Z_p)^{⊗(n+m)} ∘ O_f` (PDF 7). -/
def iidDephOracle {n m : ℕ} (p : ℝ) (f : Bits n → Bits m) :
    Superop (Bits n × Bits m) (Bits n × Bits m) :=
  iidOn (dephase p) n m ∘ₗ boolOracle f

/-! ## The repetition code and the stage 1 gadget (Sec. B 1, PDF 33-35) -/

/-- A 3-qubit repetition-code block; the right `Bool` is the third qubit, on which the noisy oracle
acts. -/
abbrev Blk := (Bool × Bool) × Bool

/-- The encoding isometry `V = |000⟩⟨0| + |111⟩⟨1|` (Eq. (B3), PDF 33). -/
def repV : Matrix Blk Bool ℂ := fun x b => if x = ((b, b), b) then 1 else 0

/-- Pauli `X_s` on qubit `s ∈ {1,2,3}` of a block, `X_0 = I` (Eq. (B4)). -/
def blkFlip (s : Fin 4) (x : Blk) : Blk :=
  match s.val with
  | 1 => ((!x.1.1, x.1.2), x.2)
  | 2 => ((x.1.1, !x.1.2), x.2)
  | 3 => ((x.1.1, x.1.2), !x.2)
  | _ => x

/-- The operator `X_s` on a block. -/
def blkX (s : Fin 4) : Matrix Blk Blk ℂ := fun x' x => if x' = blkFlip s x then 1 else 0

/-- The recovery Kraus operators `D_s = V† Π X_s`, `Π = |000⟩⟨000| + |111⟩⟨111| = V V†`
(Eq. (B4), PDF 33). -/
def repRecKraus (s : Fin 4) : Matrix Bool Blk ℂ := repVᴴ * (repV * repVᴴ) * blkX s

/-- `Enc_rep^{⊗k}`. -/
def encPow (k : ℕ) : Superop (Bits k) (Fin k → Blk) := piMap fun _ : Fin k => conjChan repV

/-- `Rec_rep^{⊗k}`, `Rec_rep = ∑_s D_s (·) D_s†`. -/
def recPow (k : ℕ) : Superop (Fin k → Blk) (Bits k) := piMap fun _ : Fin k => krausMap repRecKraus

/-- Splitting `k` blocks into their first two qubits and their third qubits. -/
def eThird (k : ℕ) : (Fin k → Blk) ≃ (Fin k → Bool × Bool) × Bits k :=
  Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Bool × Bool) (fun _ => Bool)

/-- `E ⊗ I`: `E` on the third qubit of each of `k` code blocks, identity on the rest. -/
def onThird (k : ℕ) (E : Superop (Bits k) (Bits k)) : Superop (Fin k → Blk) (Fin k → Blk) :=
  reindexChan (eThird k).symm ∘ₗ tensorMap (idS (Fin k → Bool × Bool)) E ∘ₗ reindexChan (eThird k)

/-- Stage 1 on `k` qubits (Lemma 8, PDF 34): `Rec_rep^{⊗k} ∘ (E ⊗ I) ∘ Enc_rep^{⊗k}`. -/
def stage1 (k : ℕ) (E : Superop (Bits k) (Bits k)) : Superop (Bits k) (Bits k) :=
  recPow k ∘ₗ onThird k E ∘ₗ encPow k

/-- Regrouping for stage 1 on the index register only. -/
def eIdx (n m : ℕ) : (Fin n → Blk) × Bits m ≃ (Fin n → Bool × Bool) × (Bits n × Bits m) :=
  (Equiv.prodCongr (eThird n) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)

/-- Stage 1 with the `n` index qubits encoded and the response register unencoded
(Corollary 8.1, PDF 34): `Rec_rep^{⊗n} ∘ (Õ ⊗ I) ∘ Enc_rep^{⊗n}`, where `Õ ⊗ I` acts as `Õ` on the
third qubit of each index block and on the response register. -/
def stage1Idx (n m : ℕ) (Λ : Superop (Bits n × Bits m) (Bits n × Bits m)) :
    Superop (Bits n × Bits m) (Bits n × Bits m) :=
  tensorMap (recPow n) (idS (Bits m)) ∘ₗ reindexChan (eIdx n m).symm ∘ₗ
    tensorMap (idS (Fin n → Bool × Bool)) Λ ∘ₗ reindexChan (eIdx n m) ∘ₗ
    tensorMap (encPow n) (idS (Bits m))

/-- Regrouping for stage 1 on all `n + m` oracle qubits. -/
def eAll (n m : ℕ) : (Fin n → Blk) × (Fin m → Blk) ≃
    ((Fin n → Bool × Bool) × (Fin m → Bool × Bool)) × (Bits n × Bits m) :=
  (Equiv.prodCongr (eThird n) (eThird m)).trans (Equiv.prodProdProdComm _ _ _ _)

/-- Stage 1 with all `n + m` oracle qubits encoded (Corollary 8.2, PDF 35; Eq. (H9), PDF 98):
`Rec_rep^{⊗(n+m)} ∘ (Λ ⊗ I) ∘ Enc_rep^{⊗(n+m)}`, `Λ` on the third qubit of each block. -/
def stage1All (n m : ℕ) (Λ : Superop (Bits n × Bits m) (Bits n × Bits m)) :
    Superop (Bits n × Bits m) (Bits n × Bits m) :=
  tensorMap (recPow n) (recPow m) ∘ₗ reindexChan (eAll n m).symm ∘ₗ
    tensorMap (idS ((Fin n → Bool × Bool) × (Fin m → Bool × Bool))) Λ ∘ₗ
    reindexChan (eAll n m) ∘ₗ tensorMap (encPow n) (encPow m)

/-! ## Fractional and continuous-time oracles (Appendix H, PDF 97) -/

/-- The oracle Hamiltonian `H_f = ∑_x |x⟩⟨x| ⊗ ∑_j f(x)_j |1⟩⟨1|_j`, eigenvalue `f(x)·y` on
`|x⟩|y⟩` (Eq. (H1)). -/
def oracleHam {n m : ℕ} (f : Bits n → Bits m) : Matrix (Bits n × Bits m) (Bits n × Bits m) ℂ :=
  diagonal fun xy => (dotB (f xy.1) xy.2 : ℂ)

/-- The fractional oracle unitary `O_f(θ) = e^{-iθH_f}`, diagonal with entries `e^{-iθ f(x)·y}`
(Eq. (H1)). -/
def fracOracleU {n m : ℕ} (f : Bits n → Bits m) (θ : ℝ) :
    Matrix (Bits n × Bits m) (Bits n × Bits m) ℂ :=
  diagonal fun xy => Complex.exp (-(θ : ℂ) * Complex.I * (dotB (f xy.1) xy.2 : ℂ))

/-- The fractional oracle channel `O_f(θ)`. -/
def fracOracle {n m : ℕ} (f : Bits n → Bits m) (θ : ℝ) :
    Superop (Bits n × Bits m) (Bits n × Bits m) :=
  conjChan (fracOracleU f θ)

/-- The two-sided i.i.d.-depolarizing fractional oracle
`Õ_f(θ) = D_{p_θ}^{⊗(n+m)} ∘ O_f(θ) ∘ D_{p_θ}^{⊗(n+m)}` (Eq. (H2)), with per-qubit rate `p_θ` of
each layer given as a parameter (Eq. (H3) sets `p_θ = θp/(2π)`). -/
def twoSidedFrac {n m : ℕ} (f : Bits n → Bits m) (θ pθ : ℝ) :
    Superop (Bits n × Bits m) (Bits n × Bits m) :=
  iidOn (depol pθ) n m ∘ₗ fracOracle f θ ∘ₗ iidOn (depol pθ) n m

/-- A single-qubit operator on qubit `q` of the oracle register (`inl i`: index qubit `i`,
`inr j`: response qubit `j`). -/
def opOn {n m : ℕ} (q : Fin n ⊕ Fin m) (P : Matrix Bool Bool ℂ) :
    Matrix (Bits n × Bits m) (Bits n × Bits m) ℂ :=
  match q with
  | Sum.inl i => onQubit i P ⊗ₖ (1 : Matrix (Bits m) (Bits m) ℂ)
  | Sum.inr j => (1 : Matrix (Bits n) (Bits n) ℂ) ⊗ₖ onQubit j P

/-- The Lindbladian `L_f(ρ) = -i[H_f, ρ] + (Γ/3) ∑_{j=1}^{n+m} ∑_{P∈{X,Y,Z}} (P_j ρ P_j - ρ)`
(Eq. (H4), PDF 97). -/
def lindblad {n m : ℕ} (f : Bits n → Bits m) (Γ : ℝ) :
    Superop (Bits n × Bits m) (Bits n × Bits m) :=
  (-Complex.I) • (LinearMap.mulLeft ℂ (oracleHam f) - LinearMap.mulRight ℂ (oracleHam f)) +
    ((Γ / 3 : ℝ) : ℂ) • ∑ q : Fin n ⊕ Fin m,
      (conjChan (opOn q pX) + conjChan (opOn q pY) + conjChan (opOn q pZ) -
        (3 : ℂ) • idS (Bits n × Bits m))

/-- The continuous-time i.i.d.-depolarizing oracle `e^{θ L_f}` (Eq. (H4), PDF 97). -/
def ctOracle {n m : ℕ} (f : Bits n → Bits m) (Γ θ : ℝ) :
    Superop (Bits n × Bits m) (Bits n × Bits m) :=
  superExp ((θ : ℂ) • lindblad f Γ)

end OracleDistill


