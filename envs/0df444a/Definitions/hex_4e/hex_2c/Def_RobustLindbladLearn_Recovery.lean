-- Prove2me | Definitions.hex_4e.hex_2c.Def_RobustLindbladLearn_Recovery
-- name    : RobustLindbladLearn_Recovery
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:33:23.866538+00:00
-- url     : https://prove2.me/theorems/4e2cb6be-961b-5bd4-b359-5b3f2a821ebe
-- title:
--   Local marginals, Algorithms 1 and 2, supplied-candidate recursion, Z and Z^{−1}, thresholding, Ω_τ, r_τ, β_τ, Ext_Ω, d_Ω, D_Ω, ρ_Ω, Ω_E, D_{k,Δ}
-- statement:
--   PTM-estimate accuracy; the local Fierz inversion (20) of an estimate family; diagonal extensions; Z (y = Zχ, p. 13) and the inclusion–exclusion inverse (18); the descending recursion of Algorithm 1 (fuel k) and its output; the supplied-candidate recursion on Ω and its PTM queries; Algorithm 2 (corrected estimates with accepted strict extensions, output set and estimates); thresholding and the threshold-before-inversion estimator of Lemma 3.7; Ω_τ, r_τ (24), β_τ (25), Ext_Ω, d_Ω (28), D_Ω, ρ_Ω (29); Ω_E, intersection degree and D_{k,Δ}; the Hamiltonian estimator of Corollary 4.12; the sandwich/exact-support predicates of Corollary 4.8; the rank-decay condition of Corollary 3.14; the accuracy event of Theorem 4.6.
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, eqs. (16)–(20), (24)–(25), (28)–(29), Algorithms 1–2, pp. 13–25

import Mathlib
import Definitions.hex_9b.hex_ec.Def_RobustLindbladLearn_Generator

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

/-!
# Local inversion: marginals, Algorithms 1 and 2, the supplied-candidate recursion, `Z`, `Z⁻¹`,
# thresholding, and the sparsity and tail quantities

Möbus, Bergamaschi, Stilck França, Rouzé, arXiv:2606.23652v2: the local maps and marginals
(16)–(17) and `y = Zχ` (pp. 13–14), the local inversion formula (20) (p. 14), Algorithm 1
(p. 15), thresholding (Lemma 3.7, p. 18), `Ω_τ`, `r_τ`, `β_τ` (24)–(25) (p. 17), `F°_k`,
`Ext_Ω`, `d_Ω`, `D_Ω`, `ρ_Ω` (28)–(29) (pp. 18–19, 23), Algorithm 2 (p. 20) and the
supplied-candidate recursion (pp. 23–24).

A triple `(S, P_S, Q_S) ∈ F°_k` is represented by the pair `(P, Q) = (P_S ⊗ I, Q_S ⊗ I) ∈ I°_k`
(then `S = supp P ∪ supp Q`); a diagonal extension `(P_S ⊗ A_{S̄}, Q_S ⊗ A_{S̄})` is
`(addP P A, addP Q A)` with `supp A ∩ S = ∅`. All algorithms are written as functions of the
estimate family `L̂_{A,B}` (`A, B` supported in a common region of size `≤ k`).
-/

noncomputable section

namespace RobustLindbladLearn

open LindbladTolerant.Testing

variable {n : ℕ}

/-- The estimates `L̂_{A_R ⊗ I, B_R ⊗ I}` are `ε_L`-accurate: `|L̂_{A,B} − L_{A,B}| ≤ ε_L` for every
region `R` with `|R| ≤ k` and all `A, B ∈ P_R` (Lemma 3.5, Lemma 3.9). -/
def PTMAcc (k : ℕ) (εL : ℝ) (L : SOp n) (Lh : Arr n) : Prop :=
  ∀ A B : Pauli n, (suppPair A B).card ≤ k → ‖Lh A B - ptm L A B‖ ≤ εL

/-- `Tr_R(A_R Q_R B_R P_R)` for strings supported in `R` (the trace on the qubits of `R`). -/
def trR (R : Finset (Fin n)) (A Q B P : Pauli n) : ℂ :=
  (pm A * pm Q * pm B * pm P).trace / (2 : ℂ) ^ (n - R.card)

/-- The local inversion formula (20) applied to an estimate family (Algorithm 1, line 1):
`χ̂^{(R)}_{P_R,Q_R} = 2^{−3|R|} Σ_{A,B ∈ P_R} L̂_{A⊗I, B⊗I} Tr(A_R Q_R B_R P_R)`. -/
def localChi (Lh : Arr n) (R : Finset (Fin n)) (P Q : Pauli n) : ℂ :=
  ((2 : ℂ) ^ (3 * R.card))⁻¹ *
    ∑ A ∈ paulisOn R, ∑ B ∈ paulisOn R, Lh A B * trR R A Q B P

/-- The nonidentity diagonal extensions `A_{S̄} ≠ I` of `(P, Q)` with `|S ∪ supp A| ≤ k`,
`S = supp P ∪ supp Q` (Algorithm 1, line 6). -/
def extSet (k : ℕ) (P Q : Pauli n) : Finset (Pauli n) :=
  Finset.univ.filter (fun A : Pauli n => A ≠ 0 ∧ Disjoint (support A) (suppPair P Q) ∧
    (suppPair P Q ∪ support A).card ≤ k)

/-- All diagonal extensions `A_{S̄}` (including `A = I`) with `|S ∪ supp A| ≤ k`. -/
def extSet0 (k : ℕ) (P Q : Pauli n) : Finset (Pauli n) :=
  Finset.univ.filter (fun A : Pauli n => Disjoint (support A) (suppPair P Q) ∧
    (suppPair P Q ∪ support A).card ≤ k)

/-- The local coefficient sums `y_v = χ^{(S_v)}_{P_S,Q_S} = (Zχ)_v = Σ_{A_{S̄}} χ_{P_S⊗A, Q_S⊗A}`
(p. 13), restricted by `k`-locality to `|S ∪ supp A| ≤ k`. -/
def Zmap (k : ℕ) (χ : Arr n) : Arr n :=
  fun P Q => ∑ A ∈ extSet0 k P Q, χ (addP P A) (addP Q A)

/-- The inclusion–exclusion inverse (18):
`(Z⁻¹y)_v = Σ_{A_{S̄} : wt(A) ≤ k − |S|} (−1)^{wt(A)} y_{(P_S⊗A, Q_S⊗A)}`. -/
def Zinv (k : ℕ) (y : Arr n) : Arr n :=
  fun P Q => ∑ A ∈ extSet0 k P Q, (-1 : ℂ) ^ weight A * y (addP P A) (addP Q A)

/-- The descending recursion of Algorithm 1 (lines 3–9) and of the supplied-candidate recursion,
with fuel `f`: `χ̂_{P,Q} = y_{P,Q} − Σ_{A ∈ extSet, allow(P⊗A, Q⊗A)} χ̂_{P⊗A, Q⊗A}`. Every
extension has strictly larger support, so fuel `k` computes the recursion exactly. -/
def descRec (k : ℕ) (allow : Pauli n → Pauli n → Prop) (y : Arr n) : ℕ → Arr n
  | 0 => y
  | f + 1 => fun P Q => y P Q - ∑ A ∈ (extSet k P Q).filter (fun A => allow (addP P A) (addP Q A)),
      descRec k allow y f (addP P A) (addP Q A)

/-- The local marginals `χ̂^{(S_v)}_{P_S,Q_S}` of an estimate family, indexed by `v = (P, Q)`. -/
def marg (Lh : Arr n) : Arr n := fun P Q => localChi Lh (suppPair P Q) P Q

/-- The output of Algorithm 1: the estimates `χ̂_{P,Q}` for `(P, Q) ∈ I°_k` (`0` elsewhere). -/
def alg1 (k : ℕ) (Lh : Arr n) : Arr n :=
  fun P Q => if (P, Q) ∈ Iok n k then descRec k (fun _ _ => True) (marg Lh) k P Q else 0

/-- The supplied-candidate recursion (pp. 23–24): the descending recursion restricted to the
diagonal-extension graph on `Ω`, `χ̂ = 0` off `Ω`. -/
def candRec (k : ℕ) (Ω : Finset (Pauli n × Pauli n)) (Lh : Arr n) : Arr n :=
  fun P Q => if (P, Q) ∈ Ω then
    descRec k (fun P' Q' => (P', Q') ∈ Ω) (marg Lh) k P Q else 0

/-- The PTM entries queried by the supplied-candidate recursion on `Ω`: the local entries
`(A ⊗ I, B ⊗ I)`, `A, B ∈ P_{S_u}`, of every `u ∈ Ω`. -/
def candQueries (Ω : Finset (Pauli n × Pauli n)) : Finset (Pauli n × Pauli n) :=
  Ω.biUnion (fun u => (paulisOn (suppPair u.1 u.2)) ×ˢ (paulisOn (suppPair u.1 u.2)))

/-- The corrected estimates of Algorithm 2 with fuel `f` (lines 5–10):
`χ̃_{P,Q} = χ̂^{(S)}_{P_S,Q_S} − R(S, P_S, Q_S)`, where the correction register collects the
accepted (`|χ̃| > λ`) strict diagonal extensions of `(P, Q)`. -/
def guardTilde (k : ℕ) (lam : ℝ) (y : Arr n) : ℕ → Arr n
  | 0 => y
  | f + 1 => fun P Q => y P Q - ∑ A ∈ extSet k P Q,
      (if lam < ‖guardTilde k lam y f (addP P A) (addP Q A)‖ then
        guardTilde k lam y f (addP P A) (addP Q A) else 0)

/-- The output support `Ω̂_λ` of Algorithm 2 run with decision threshold `λ`. -/
def alg2Set (k : ℕ) (lam : ℝ) (Lh : Arr n) : Finset (Pauli n × Pauli n) :=
  (Iok n k).filter (fun v => lam < ‖guardTilde k lam (marg Lh) k v.1 v.2‖)

/-- The accepted estimates `χ̂_{P,Q} = χ̃_{P,Q}` of Algorithm 2 (`0` off `Ω̂_λ`). -/
def alg2Est (k : ℕ) (lam : ℝ) (Lh : Arr n) : Arr n :=
  fun P Q => if (P, Q) ∈ alg2Set k lam Lh then guardTilde k lam (marg Lh) k P Q else 0

/-- Thresholding: `ỹ_v = ŷ_v 1{|ŷ_v| > 2ν}` (Lemma 3.7). -/
def thresh (ν : ℝ) (y : Arr n) : Arr n := fun P Q => if 2 * ν < ‖y P Q‖ then y P Q else 0

/-- The threshold-before-inversion estimate `χ̂ = Z⁻¹ỹ` on `I°_k` (`0` elsewhere), Lemma 3.7. -/
def thrInvChi (k : ℕ) (ν : ℝ) (y : Arr n) : Arr n :=
  fun P Q => if (P, Q) ∈ Iok n k then Zinv k (thresh ν y) P Q else 0

/-- The outputs of the threshold-before-inversion estimator: `χ̂` and the symmetrized physical
coefficients `x̂ = (Re ĥ, (Ĝ + Ĝ†)/2)` of `(ĥ, Ĝ) = Ψχ̂`. -/
def thrInvert (k : ℕ) (ν : ℝ) (y : Arr n) : Arr n × CoeffArray n :=
  (thrInvChi k ν y, realHerm (extract (thrInvChi k ν y)))

/-! ## Sparsity and tail quantities -/

/-- The threshold support `Ω_τ = {v ∈ I°_k : |χ_v| > τ}`, eq. (24). -/
def OmegaT (k : ℕ) (χ : Arr n) (τ : ℝ) : Finset (Pauli n × Pauli n) :=
  (Iok n k).filter (fun v => τ < ‖χ v.1 v.2‖)

/-- The clipped local sparsity `r_τ = max{1, max_u Σ_{v ∈ I°_k, u ∈ S_v} min(1, |χ_v|²/τ²)}`,
eq. (24). -/
def rT (k : ℕ) (χ : Arr n) (τ : ℝ) : ℝ :=
  max 1 (⨆ u : Fin n, ∑ v ∈ (Iok n k).filter (fun v => u ∈ suppPair v.1 v.2),
    min 1 (‖χ v.1 v.2‖ ^ 2 / τ ^ 2))

/-- The sitewise subthreshold tail `β_τ = max_u Σ_{v ∈ I°_k ∖ Ω_τ, u ∈ S_v} |χ_v|`, eq. (25). -/
def betaT (k : ℕ) (χ : Arr n) (τ : ℝ) : ℝ :=
  ⨆ u : Fin n, ∑ v ∈ ((Iok n k) \ OmegaT k χ τ).filter (fun v => u ∈ suppPair v.1 v.2),
    ‖χ v.1 v.2‖

/-- `Ext_Ω(S, P_S, Q_S) = {A_{S̄} ≠ I : (P_S ⊗ A, Q_S ⊗ A) ∈ Ω}` (p. 18). -/
def ExtO (Ω : Finset (Pauli n × Pauli n)) (P Q : Pauli n) : Finset (Pauli n) :=
  Finset.univ.filter (fun A : Pauli n => A ≠ 0 ∧ Disjoint (support A) (suppPair P Q) ∧
    (addP P A, addP Q A) ∈ Ω)

/-- The diagonal-extension degree `d_Ω = max_{F°_k} |Ext_Ω|`, eq. (28). -/
def dO (k : ℕ) (Ω : Finset (Pauli n × Pauli n)) : ℕ :=
  (Iok n k).sup (fun v => (ExtO Ω v.1 v.2).card)

/-- The recursive amplification factor `D_Ω = Σ_{ℓ=0}^k d_Ω^ℓ` (p. 19, p. 23). -/
def DO (k : ℕ) (Ω : Finset (Pauli n × Pauli n)) : ℕ := ∑ ℓ ∈ Finset.range (k + 1), dO k Ω ^ ℓ

/-- The unresolved diagonal-extension tail
`ρ_Ω = max_{F°_k} Σ_{A_{S̄} ≠ I, (P_S⊗A, Q_S⊗A) ∉ Ω} |χ_{P_S⊗A, Q_S⊗A}|`, eq. (29). -/
def rhoO (k : ℕ) (χ : Arr n) (Ω : Finset (Pauli n × Pauli n)) : ℝ :=
  ⨆ v : Iok n k, ∑ A ∈ Finset.univ.filter (fun A : Pauli n => A ≠ 0 ∧
      Disjoint (support A) (suppPair v.1.1 v.1.2) ∧ (addP v.1.1 A, addP v.1.2 A) ∉ Ω),
    ‖χ (addP v.1.1 A) (addP v.1.2 A)‖

/-- The candidate set `Ω_E = {(P, Q) ∈ I°_k : supp P ∪ supp Q ⊆ e for some e ∈ E}`
(Corollary 3.12). -/
def OmegaE (k : ℕ) (E : Finset (Finset (Fin n))) : Finset (Pauli n × Pauli n) :=
  (Iok n k).filter (fun v => ∃ e ∈ E, suppPair v.1 v.2 ⊆ e)

/-- The intersection degree of a hypergraph `E` is at most `Δ`:
`max_{e ∈ E} |{e' ∈ E : e' ≠ e, e' ∩ e ≠ ∅}| ≤ Δ` (Corollary 3.12). -/
def InterDegLE (E : Finset (Finset (Fin n))) (Δ : ℕ) : Prop :=
  ∀ e ∈ E, (E.filter (fun e' => e' ≠ e ∧ ¬ Disjoint e' e)).card ≤ Δ

/-- `D_{k,Δ} = B_{k,Δ} = Σ_{ℓ=0}^k ((Δ + 1)(4^k − 1))^ℓ` (Corollaries 3.12, 3.13). -/
def Dkd (k Δ : ℕ) : ℕ := ∑ ℓ ∈ Finset.range (k + 1), ((Δ + 1) * (4 ^ k - 1)) ^ ℓ

/-- The Hamiltonian estimator of Corollary 4.12: `ĥ_P = (i/2)(χ̂^{(S)}_{P,I} − χ̂^{(S)}_{I,P})`,
`S = supp P`, from the local Fierz inversion of the estimates. -/
def hamEst (Lh : Arr n) (P : Pauli n) : ℂ :=
  (Complex.I / 2) * (localChi Lh (support P) P 0 - localChi Lh (support P) 0 P)

/-- The threshold sandwich of Corollary 4.8 for χ-arrays on `I°_k`:
`{v : |z_v| > λ + ε} ⊆ {v : |ẑ_v| > λ} ⊆ {v : |z_v| > λ − ε}`. -/
def SandArr (k : ℕ) (lam ε : ℝ) (zh z : Arr n) : Prop :=
  (Iok n k).filter (fun v => lam + ε < ‖z v.1 v.2‖) ⊆ (Iok n k).filter (fun v => lam < ‖zh v.1 v.2‖) ∧
  (Iok n k).filter (fun v => lam < ‖zh v.1 v.2‖) ⊆ (Iok n k).filter (fun v => lam - ε < ‖z v.1 v.2‖)

/-- Exact support recovery by thresholding for χ-arrays: if every nonzero entry of `z` exceeds
`λ + ε` in absolute value, then `{v : |ẑ_v| > λ} = {v : z_v ≠ 0}`. -/
def ExactArr (k : ℕ) (lam ε : ℝ) (zh z : Arr n) : Prop :=
  (∀ v ∈ Iok n k, z v.1 v.2 ≠ 0 → lam + ε < ‖z v.1 v.2‖) →
    (Iok n k).filter (fun v => lam < ‖zh v.1 v.2‖) = (Iok n k).filter (fun v => z v.1 v.2 ≠ 0)

/-- The threshold sandwich of Corollary 4.8 for physical arrays (Hamiltonian coordinates
`P°_{≤k}` and dissipative coordinates `V_G`). -/
def SandCoeff (k : ℕ) (lam ε : ℝ) (xh x : CoeffArray n) : Prop :=
  ((hIdx n k).filter (fun P => lam + ε < ‖x.1 P‖) ⊆ (hIdx n k).filter (fun P => lam < ‖xh.1 P‖) ∧
   (hIdx n k).filter (fun P => lam < ‖xh.1 P‖) ⊆ (hIdx n k).filter (fun P => lam - ε < ‖x.1 P‖)) ∧
  ((GIdx n k).filter (fun v => lam + ε < ‖x.2 v.1 v.2‖) ⊆
      (GIdx n k).filter (fun v => lam < ‖xh.2 v.1 v.2‖) ∧
   (GIdx n k).filter (fun v => lam < ‖xh.2 v.1 v.2‖) ⊆
      (GIdx n k).filter (fun v => lam - ε < ‖x.2 v.1 v.2‖))

/-- Exact support recovery by thresholding for physical arrays. -/
def ExactCoeff (k : ℕ) (lam ε : ℝ) (xh x : CoeffArray n) : Prop :=
  ((∀ P ∈ hIdx n k, x.1 P ≠ 0 → lam + ε < ‖x.1 P‖) ∧
    ∀ v ∈ GIdx n k, x.2 v.1 v.2 ≠ 0 → lam + ε < ‖x.2 v.1 v.2‖) →
  (hIdx n k).filter (fun P => lam < ‖xh.1 P‖) = (hIdx n k).filter (fun P => x.1 P ≠ 0) ∧
  (GIdx n k).filter (fun v => lam < ‖xh.2 v.1 v.2‖) = (GIdx n k).filter (fun v => x.2 v.1 v.2 ≠ 0)

/-- Algebraically decaying diagonal-extension tails (Corollary 3.14): for every
`(S, P_S, Q_S) ∈ F°_k`, the nonincreasing rearrangement `(a_j)_{j ≥ 1}` of
`{|χ_{P_S⊗A, Q_S⊗A}| : A_{S̄} ≠ I}` satisfies `a_j ≤ C j^{−p}`; equivalently, for every `j ≥ 1`
fewer than `j` extensions have absolute value larger than `C j^{−p}`. -/
def RankDecay (k : ℕ) (C p : ℝ) (χ : Arr n) : Prop :=
  ∀ v ∈ Iok n k, ∀ j : ℕ, 1 ≤ j →
    (Finset.univ.filter (fun A : Pauli n => A ≠ 0 ∧ Disjoint (support A) (suppPair v.1 v.2) ∧
      C * (j : ℝ) ^ (-p) < ‖χ (addP v.1 A) (addP v.2 A)‖)).card < j

/-- The accuracy event of Theorem 4.6 / Corollary 4.7 for the outputs `(χ̂, x̂)` against the true
χ-coefficients `χ` and `(h, G) = Ψχ`: `‖χ̂ − χ‖_{loc,1} ≤ ε`, `‖(2(ĥ − h), Ĝ − G)‖_{loc,1} ≤ ε`, and
every independent coefficient (of `χ̂` on `I°_k` and of `x̂` on `P°_{≤k}`, `V_G`) has error at
most `ε`. -/
def LocAcc (k : ℕ) (ε : ℝ) (o : Arr n × CoeffArray n) (χ : Arr n) : Prop :=
  locNormChi k (o.1 - χ) ≤ ε ∧ locNorm k (dblH (o.2 - extract χ)) ≤ ε ∧
  (∀ v ∈ Iok n k, ‖o.1 v.1 v.2 - χ v.1 v.2‖ ≤ ε) ∧ CoeffClose k ε o.2 (extract χ)

end RobustLindbladLearn


