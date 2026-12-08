-- Prove2me | Definitions.hex_9b.hex_29.Def_FermiLindbladLearn_Shadow
-- name    : FermiLindbladLearn_Shadow
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:17.532518+00:00
-- url     : https://prove2.me/theorems/9b29b81e-155e-5ac6-b844-d5e0521fd2b7
-- title:
--   Pair-block shadows: $\mathcal E^{\mathrm{ev}}_b$, pairings, $Z_{P,Q}$ (49), block frames (Definition 6.2), the Appendix D construction
-- statement:
--   Pair-block process shadows. Even axes $\mathcal E^{\mathrm{ev}}_b$ (44), perfect pairings and near-pairings (one singleton when $|W|$ is odd), $p$-compatibility, weights $w_p$ and signs $\sigma_p$ (45), the axis-and-sign seeds of one shot and its setting, the single-shot variable $Z_{P,Q}$ (49), shot expectations and i.i.d. probabilities for a law on pairs of pairings, Definition 6.2 (local internal block frame: an even randomized scheme on $W$ with maximally mixed average input and unbiased estimators of the curves (66)–(67) with second moments at most $\kappa$, uniformly over a class of generators), the curve family of a region, and the ancillary construction of Appendix D: the layer swap, the vertical pairing, the support of the target-independent output distribution, the query family $\mathcal Q_k$, $\Xi_A$ (114), $Q_D$ and $P_{C|D}$ (115).
--
--   **Formalization Note** The output distribution of Appendix D.2 is uniform on its support (the map from $(T$, matching, orientations$)$ to pairings is injective), which `appDPairings` lists: swap-invariant perfect pairings with exactly $2\lfloor m/4\rfloor$ non-vertical columns for $m\ge4k$, all perfect pairings of the $2m$ modes otherwise.
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, eqs. (44)–(49), pp. 14–15; Lemma 5.6, pp. 15–16; Definition 6.2, p. 19; Proposition 6.3, p. 20; eqs. (114)–(115) and Appendix D.2, pp. 42–43

import Mathlib
import Definitions.hex_f4.hex_2a.Def_FermiLindbladLearn_Protocol
import Definitions.hex_a1.hex_66.Def_FermiLindbladLearn_Generator

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

/-!
# Pair-block process shadows, block frames and the ancillary output distribution

Möbus, Stilck França, Rouzé, arXiv:2610.00448v1: eqs. (44)–(49) (pp. 14–15), the randomized
pairings of Lemma 5.6 (pp. 15–16), Definition 6.2 (p. 19), the scheme of Proposition 6.3
(p. 20), and the ancillary construction (114)–(115) with the output distribution of Appendix D.2
(pp. 42–43).

A pairing of a mode set `W` is a set of disjoint blocks covering `W`. A single pair-block shot
with input pairing `p_in` and output pairing `p_out` draws, independently and uniformly, an even
input axis `R_b ∈ ℰ^{ev}_b` and a sign `S_b` for every input block and an even output axis
`L_a ∈ ℰ^{ev}_a` for every output block (`AxisSeed`), prepares `∏_b (1 + S_b R_b)/4` (maximally
mixed elsewhere) and measures every `L_a`.
-/

noncomputable section

namespace FermiLindbladLearn

open LindbladTolerant.Testing

variable {M : ℕ}

/-- `ℰ^{ev}_b = {Γ_A : A ⊆ ℳ(b), π(A) = 0, A ≠ ∅}`, eq. (44) (seven axes for a two-mode block, the
parity `Z_j` (up to sign) for a single mode). -/
def evenAxes (b : Finset (Fin M)) : Finset (Lab M) :=
  (Mset b).powerset.filter (fun A => A ≠ ∅ ∧ par A = 0)

/-- `p` is a perfect pairing of `W`: disjoint two-mode blocks covering `W`. -/
def IsPairing (W : Finset (Fin M)) (p : Finset (Finset (Fin M))) : Prop :=
  (∀ b ∈ p, b.card = 2 ∧ b ⊆ W) ∧ ∀ j ∈ W, ∃! b, b ∈ p ∧ j ∈ b

/-- `p` pairs `W` into two-mode blocks with one unpaired single mode exactly when `|W|` is odd
(Proposition 6.3). -/
def IsNearPairing (W : Finset (Fin M)) (p : Finset (Finset (Fin M))) : Prop :=
  (∀ b ∈ p, (b.card = 1 ∨ b.card = 2) ∧ b ⊆ W) ∧ (∀ j ∈ W, ∃! b, b ∈ p ∧ j ∈ b) ∧
    (p.filter (fun b => b.card = 1)).card = W.card % 2

/-- All near-pairings of `W`. -/
def nearPairings (W : Finset (Fin M)) : Finset (Finset (Finset (Fin M))) :=
  Finset.univ.filter (IsNearPairing W)

/-- A monomial `Γ_A` is `p`-compatible: every block contains an even number of its labels (45). -/
def Compatible (p : Finset (Finset (Fin M))) (A : Lab M) : Prop :=
  ∀ b ∈ p, par (A ∩ Mset b) = 0

/-- The number `w_p(Γ_A)` of nonidentity block factors (p. 14). -/
def wgt (p : Finset (Finset (Fin M))) (A : Lab M) : ℕ := (p.filter (fun b => A ∩ Mset b ≠ ∅)).card

/-- The sign `σ_p(Γ_A)` of the factorization `Γ_A = σ_p ∏_{b ∈ p} Γ_{A ∩ ℳ(b)}`, eq. (45), computed
as `2^{−M} tr[Γ_A ∏_b Γ_{A∩ℳ(b)}]` (the block factors are even and commute). -/
def sigmaComp (p : Finset (Finset (Fin M))) (A : Lab M) : ℝ :=
  (((2 : ℂ) ^ M)⁻¹ * (Gam M A * (p.toList.map (fun b => Gam M (A ∩ Mset b))).prod).trace).re

/-- A pair of pairings `(p_in, p_out)`. -/
abbrev PairPair (M : ℕ) : Type := Finset (Finset (Fin M)) × Finset (Finset (Fin M))

/-- The random axes and signs of one shot: input axes `R_b`, input signs `S_b`, output axes
`L_a` (as functions of the block; canonical values `∅`/`false` off the pairings). -/
abbrev AxisSeed (M : ℕ) : Type :=
  (Finset (Fin M) → Lab M) × (Finset (Fin M) → Bool) × (Finset (Fin M) → Lab M)

/-- The uniform axis-and-sign seeds of a shot with pairings `(p_in, p_out)`. -/
def axisSeeds (pin pout : Finset (Finset (Fin M))) : Finset (AxisSeed M) :=
  Finset.univ.filter (fun a : AxisSeed M =>
    (∀ b, (b ∈ pin → a.1 b ∈ evenAxes b) ∧ (b ∉ pin → a.1 b = ∅ ∧ a.2.1 b = false)) ∧
    ∀ b, (b ∈ pout → a.2.2 b ∈ evenAxes b) ∧ (b ∉ pout → a.2.2 b = ∅))

/-- The setting of a shot: prepare `(1 + S_b R_b)` on every input block, measure `L_a` on every
output block, evolution time `t`. -/
def shotSetting (s : PairPair M) (a : AxisSeed M) (t : ℝ) : Setting M :=
  ⟨t, s.1.image (fun b => (b, a.1 b, a.2.1 b)), s.2.image (fun b => (b, a.2.2 b))⟩

/-- The real sign `(−1)^σ`. -/
def rsign (σ : Bool) : ℝ := if σ then -1 else 1

/-- The single-shot variable `Z_{P,Q}` of eq. (49) for `P = s_P Γ_{A_P}` (`p_out`-compatible) and
`Q = s_Q Γ_{A_Q}` (`p_in`-compatible): on the hit event `H_{P,Q}` (`L_a = P_a` for every active
output block, `R_b = Q_b` for every active input block),
`Z = σ_{p_out}(P) σ_{p_in}(Q) 7^{w(P)+w(Q)} ∏_{b active} S_b ∏_{a active} Y_a`, and `0` otherwise. -/
def Zstat (s : PairPair M) (sP : ℤ) (AP : Lab M) (sQ : ℤ) (AQ : Lab M) (a : AxisSeed M)
    (y : Outcome M) : ℝ :=
  if (∀ b ∈ s.2, AP ∩ Mset b ≠ ∅ → a.2.2 b = AP ∩ Mset b) ∧
      (∀ b ∈ s.1, AQ ∩ Mset b ≠ ∅ → a.1 b = AQ ∩ Mset b) then
    (sP : ℝ) * sigmaComp s.2 AP * (sQ : ℝ) * sigmaComp s.1 AQ *
      (7 : ℝ) ^ (wgt s.2 AP + wgt s.1 AQ) *
      (∏ b ∈ s.1.filter (fun b => AQ ∩ Mset b ≠ ∅), rsign (a.2.1 b)) *
      ∏ b ∈ s.2.filter (fun b => AP ∩ Mset b ≠ ∅), rsign (y b)
  else 0

/-- The expectation of a shot statistic `f` when the pairings are drawn from the finitely
supported law `w` on `PP` and the axes and signs uniformly, under the channel `Φ`. -/
def shotExpect (PP : Finset (PairPair M)) (w : PairPair M → ℝ) (Φ : SOp M)
    (f : PairPair M → AxisSeed M → Outcome M → ℝ) : ℝ :=
  ∑ s ∈ PP, w s * seedExpect (axisSeeds s.1 s.2) (fun a => shotSetting s a 0) Φ (f s)

/-- The probability that a statistic of `N` independent shots (pairings from `w` on `PP`, uniform
axes and signs, Born outcomes under `Φ`; pairings redrawn per shot) satisfies `E`. -/
def shotIidProb (PP : Finset (PairPair M)) (w : PairPair M → ℝ) (Φ : SOp M) (N : ℕ)
    (E : (Fin N → (PairPair M × AxisSeed M) × Outcome M) → Prop) : ℝ :=
  ∑ ρ : Fin N → (PairPair M × AxisSeed M) × Outcome M,
    (∏ i : Fin N,
      (if (ρ i).1.1 ∈ PP ∧ (ρ i).1.2 ∈ axisSeeds (ρ i).1.1.1 (ρ i).1.1.2 then
        w (ρ i).1.1 * ((axisSeeds (ρ i).1.1.1 (ρ i).1.1.2).card : ℝ)⁻¹ else 0) *
      bornProb Φ (shotSetting (ρ i).1.1 (ρ i).1.2 0) (ρ i).2) * (if E ρ then 1 else 0)

/-- The seeds of a shot whose pairings are drawn uniformly from `PP` (for pairing sets whose
members all have the same numbers of two-mode and one-mode blocks this is the uniform pairing
law followed by uniform axes and signs). -/
def shotSeeds (PP : Finset (PairPair M)) : Finset (PairPair M × AxisSeed M) :=
  PP.biUnion (fun s => (axisSeeds s.1 s.2).image (fun a => (s, a)))

/-- The setting of a shot seed (time `0`; the channel is supplied separately). -/
def shotSet (x : PairPair M × AxisSeed M) : Setting M := shotSetting x.1 x.2 0

/-! ## Definition 6.2 and the scheme of Proposition 6.3 -/

/-- Definition 6.2 (local internal block frame on `W`), for a class `cls` of generators and a
family of curves `curve L q t` indexed by `q ∈ Qs`: an even randomized
preparation-and-measurement scheme (seeds uniform on `Ωs`) acting only on `W` (maximally mixed
input and no measurement on `Wᶜ`), whose average input is maximally mixed, with unbiased
estimators `Z_q` of the records — independent of the generator and the time — satisfying
`E Z_q² ≤ κ` for every generator of the class, curve and time `t ≥ 0`. -/
def IsBlockFrame {m : ℕ} {Ω Q : Type} (W : Finset (Fin m)) (Ωs : Finset Ω)
    (setting : Ω → Setting m) (cls : SOp m → Prop) (Qs : Set Q)
    (curve : SOp m → Q → ℝ → ℂ) (κ : ℝ) : Prop :=
  (∀ ω ∈ Ωs, WellFormed (setting ω) ∧ (∀ x ∈ (setting ω).prep, x.1 ⊆ W) ∧
      ∀ x ∈ (setting ω).meas, x.1 ⊆ W) ∧
  ((Ωs.card : ℂ)⁻¹ • ∑ ω ∈ Ωs, prepState (setting ω) = ((2 : ℂ) ^ m)⁻¹ • (1 : MOp m)) ∧
  ∃ Z : Q → Ω → Outcome m → ℝ, ∀ L, cls L → ∀ q ∈ Qs, ∀ t : ℝ, 0 ≤ t →
    ((seedExpect Ωs setting (evolution L t) (Z q) : ℝ) : ℂ) = curve L q t ∧
      seedExpect Ωs setting (evolution L t) (fun ω y => Z q ω y ^ 2) ≤ κ

/-- The curves (66)–(67) of a region `S` with marker Majoranas `a i` (`i = 0,1,2` for the paper's
`1,2,3`): `inl (i, C, D)` is `M^{S|i}_{C,D}(t)`, `inr (i, j)` is `2^{−m} tr[O_ij e^{tL}(O_ij)]`. -/
def frameCurve {m : ℕ} (a : Fin 3 → Fin (2 * m)) (L : SOp m) :
    (Fin 3 × Lab m × Lab m) ⊕ (Fin 3 × Fin 3) → ℝ → ℂ
  | Sum.inl (i, C, D), t => McurveInt L t (a i) C D
  | Sum.inr (i, j), t => pairCurve L t (a i) (a j)

/-- The queried curves of a region `S`: (66) for `C, D ⊆ ℳ(S)` and (67) for `i < j`. -/
def frameQueries {m : ℕ} (S : Finset (Fin m)) : Set ((Fin 3 × Lab m × Lab m) ⊕ (Fin 3 × Fin 3)) :=
  {q | match q with
    | Sum.inl (_, C, D) => C ⊆ Mset S ∧ D ⊆ Mset S
    | Sum.inr (i, j) => i < j}

/-! ## The ancillary construction of Appendix D -/

/-- The layer swap `j_sys ↔ j_aux` on the `m` system modes followed by `m` ancillary modes. -/
def swapLayer {m : ℕ} (u : Fin (m + m)) : Fin (m + m) :=
  if h : u.val < m then ⟨u.val + m, by omega⟩ else ⟨u.val - m, by have := u.isLt; omega⟩

/-- The vertical pairing `{{j_sys, j_aux} : j ∈ [m]}`. -/
def verticalPairing (m : ℕ) : Finset (Finset (Fin (m + m))) :=
  Finset.univ.image (fun j : Fin m => ({Fin.castAdd m j, Fin.natAdd m j} : Finset (Fin (m + m))))

/-- The support of the target-independent output distribution of Appendix D.2: for `m ≥ 4k`, the
perfect pairings of the `2m` modes that are invariant under the layer swap and leave exactly
`m₀ = 2⌊m/4⌋` columns non-vertical (equivalently: a set `T` of `m₀` columns, a perfect matching of
`T`, and for each matched `{j, ℓ}` one of the two orientations); for `m < 4k`, all perfect
pairings of the `2m` modes. Each member is equally likely. -/
def appDPairings (m k : ℕ) : Finset (Finset (Finset (Fin (m + m)))) :=
  if 4 * k ≤ m then
    Finset.univ.filter (fun p => IsPairing Finset.univ p ∧
      (∀ b ∈ p, b.image swapLayer ∈ p) ∧
      (Finset.univ.filter (fun j : Fin m =>
        ({Fin.castAdd m j, Fin.natAdd m j} : Finset (Fin (m + m))) ∉ p)).card = 2 * (m / 4))
  else Finset.univ.filter (fun p => IsPairing Finset.univ p)

/-- The pairing law of the Appendix D experiment: vertical input pairing, output pairing uniform
on `appDPairings m k`. -/
def appDPairs (m k : ℕ) : Finset (PairPair (m + m)) :=
  {verticalPairing m} ×ˢ appDPairings m k

/-- The query family `𝒬_k = {(C, D) : |supp_f(C, D)| ≤ k}` (Appendix D.2). -/
def Qk (m k : ℕ) : Finset (Lab m × Lab m) :=
  Finset.univ.filter (fun p : Lab m × Lab m => (suppF2 p.1 p.2).card ≤ k)

/-- The ancillary Majorana `ξ_j` (first Majorana of the ancillary mode `j_aux`). -/
def xiLab (m : ℕ) (j : Fin m) : Fin (2 * (m + m)) := ⟨2 * (m + j.val), by omega⟩

/-- `Ξ_A = i^{r_A(r_A−1)/2} ∏_{j : q_j(A)=1} ξ_j` (ancillary-mode order), eq. (114). -/
def XiOp {m : ℕ} (A : Lab m) : MOp (m + m) :=
  Gam (m + m) (Finset.univ.filter (fun c : Fin (2 * (m + m)) =>
    ∃ j : Fin m, qj j A = 1 ∧ c = xiLab m j))

/-- `Q_D = i^p Γ_D Ξ_D`, eq. (115) (`p = π(D)`). -/
def QD {m : ℕ} (D : Lab m) : MOp (m + m) :=
  (Complex.I ^ par D) • (Gam (m + m) (embedLab m m D) * XiOp D)

/-- `P_{C|D} = i^p Γ_C Ξ_D`, eq. (115) (`p = π(C) = π(D)`). -/
def PCD {m : ℕ} (C D : Lab m) : MOp (m + m) :=
  (Complex.I ^ par C) • (Gam (m + m) (embedLab m m C) * XiOp D)

end FermiLindbladLearn


