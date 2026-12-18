-- Prove2me | Definitions.hex_f3.hex_70.Def_MlDsaCore
-- name    : MlDsaCore
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-18T02:20:15.599184+00:00
-- url     : https://prove2.me/theorems/f370bdb1-a638-5ea4-9c34-15c2f2c606dd
-- title:
--   ML-DSA coefficientwise rounding on the ring and the verification decision (FIPS 204 Algorithms 7, 8)
-- statement:
--   **Coordinatewise rounding on the ML-DSA ring, and the verifier's decision.** FIPS 204 applies Power2Round, HighBits, LowBits, MakeHint and UseHint to every coefficient of an element of $R_q=\mathbb Z_q[X]/(X^{256}+1)$ (Section 7.4). Here $R_q$ is modeled by any commutative $\mathbb Z_q$-algebra `Rq` with a finite basis $b$; the coordinates of an element are its coefficients, and the real ring is an instance. For $x\in R_q$ and a coordinate $i$:
--
--   * `coeff`: the coordinate $x_i$ as the integer in $[0,q)$. `normInf` is $\|x\|_\infty=\max_i|x_i\bmod^\pm q|$ (Section 2.3). `ofInts v` is the element with coordinates $v_i \bmod q$.
--   * `p2rHigh`, `p2rLow`: the elements $t_1$ and $t_0$ whose coordinates are the two components of Power2Round of the coordinates of $x$ (Algorithm 35). `highPart`, `lowPart`: the coordinates of HighBits and LowBits (Algorithms 37, 38).
--   * `hintOf z r`: the coordinatewise MakeHint$(z,r)$ (Algorithm 39), where the coordinates of $z$ enter as centered residues. `useHintOf h r`: the coordinatewise UseHint$(h,r)$ (Algorithm 40).
--   * `verifyAccepts`: the decision of ML-DSA.Verify_internal (Algorithm 8, lines 8 to 13) on a decoded signature $(\tilde c,\mathbf z,\mathbf h)$, with the public values $A$, $\mathbf t_1$, the message representative $\mu$, the hash $H$, the commitment encoding and the challenge sampler as parameters. It says: $\|\mathbf z\|_\infty<\gamma_1-\beta$ for every entry, and $\tilde c=H(\mu,\mathrm{w1Encode}(\mathbf w_1'))$ where $c=\mathrm{SampleInBall}(\tilde c)$, $\mathbf w'=A\mathbf z-c\,\mathbf t_1\,2^d$ and $\mathbf w_1'=\mathrm{UseHint}(\mathbf h,\mathbf w')$.
--
--   Not modeled: the NTT (the standard computes the same products with it), SHAKE-256 and the hash $H$, ExpandA, ExpandS, ExpandMask, SampleInBall, all byte encodings and decoding (including the rejection of malformed hints), and the signing rejection loop itself.
-- source:
--   NIST FIPS 204 (Aug 13 2024), https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf, Algorithms 6, 7 and 8 (Sections 6.1 to 6.3), Section 7.4 (Algorithms 35 to 40); RFC 9964 Section 4 (JOSE use of Algorithm 2)

import Mathlib
import Definitions.hex_82.hex_ea.Def_MlDsaRound
import Definitions.hex_c2.hex_a6.Def_MlDsaRing

/-!
# ML-DSA core: coordinatewise rounding on a coefficient ring and one signing iteration

`Rq` stands for `R_q = Z_q[X]/(X^256 + 1)`: any commutative `Z_q`-algebra with a finite basis `b`
(the monomials); the coordinates of an element are its coefficients. FIPS 204 applies Power2Round,
HighBits, LowBits, MakeHint and UseHint coefficientwise (Section 7.4); `coeff` gives the integer
representative in `[0, q)` of a coordinate. Not modeled: the NTT, hashing, sampling, encodings.
-/

namespace MlDsaCore

noncomputable section

variable (q : ℕ) {Rq : Type*} [CommRing Rq] [Algebra (ZMod q) Rq] {ι : Type*} [Fintype ι]

/-- The coordinate `i` of `x` in the basis `b`, as an integer in `[0, q)`. -/
def coeff (b : Module.Basis ι (ZMod q) Rq) (x : Rq) (i : ι) : ℤ := ((b.repr x i).val : ℤ)

/-- FIPS 204 Section 2.3: `‖x‖∞ = max_i |x_i mod± q|`. -/
def normInf (b : Module.Basis ι (ZMod q) Rq) (x : Rq) : ℕ :=
  Finset.univ.sup (fun i => MlDsaRing.normQ q (coeff q b x i))

/-- The element whose coordinates are the residues mod `q` of the integers `v i`. -/
def ofInts (b : Module.Basis ι (ZMod q) Rq) (v : ι → ℤ) : Rq :=
  ∑ i, ((v i : ℤ) : ZMod q) • b i

/-- `t₁` of `Power2Round`, coefficientwise (FIPS 204 Algorithm 35). -/
def p2rHigh (d : ℕ) (b : Module.Basis ι (ZMod q) Rq) (x : Rq) : Rq :=
  ofInts q b (fun i => (MlDsaRound.power2Round q d (coeff q b x i)).1)

/-- `t₀` of `Power2Round`, coefficientwise. -/
def p2rLow (d : ℕ) (b : Module.Basis ι (ZMod q) Rq) (x : Rq) : Rq :=
  ofInts q b (fun i => (MlDsaRound.power2Round q d (coeff q b x i)).2)

/-- `HighBits`, coefficientwise (Algorithm 37). -/
def highPart (γ2 : ℕ) (b : Module.Basis ι (ZMod q) Rq) (x : Rq) : ι → ℤ :=
  fun i => MlDsaRound.highBits q γ2 (coeff q b x i)

/-- `LowBits`, coefficientwise (Algorithm 38). -/
def lowPart (γ2 : ℕ) (b : Module.Basis ι (ZMod q) Rq) (x : Rq) : ι → ℤ :=
  fun i => MlDsaRound.lowBits q γ2 (coeff q b x i)

/-- `MakeHint(z, r)`, coefficientwise (Algorithm 39); `z` enters through its centered coordinates. -/
def hintOf (γ2 : ℕ) (b : Module.Basis ι (ZMod q) Rq) (z r : Rq) : ι → Bool :=
  fun i => MlDsaRound.makeHint q γ2 (MlDsaRound.modPM (coeff q b z i) q) (coeff q b r i)

/-- `UseHint(h, r)`, coefficientwise (Algorithm 40). -/
def useHintOf (γ2 : ℕ) (b : Module.Basis ι (ZMod q) Rq) (h : ι → Bool) (r : Rq) : ι → ℤ :=
  fun i => MlDsaRound.useHint q γ2 (h i) (coeff q b r i)

/-- The decision of `ML-DSA.Verify_internal` (FIPS 204 Algorithm 8, lines 8 to 13) on a decoded signature
`(c̃, z, h)`, with `t₁ = t1`, message representative `μ`, hash `H`, commitment encoding `enc` and
challenge sampler `sampleInBall` abstract. `true` iff `‖z‖∞ < γ₁ - β` and `c̃ = H(μ, w1Encode(w₁'))`,
where `w' = A z - c t₁ 2^d` and `w₁' = UseHint(h, w')`. -/
def verifyAccepts {M C W : Type*} (γ2 d γ1 β : ℕ) (b : Module.Basis ι (ZMod q) Rq) {k l : ℕ}
    (A : Matrix (Fin k) (Fin l) Rq) (t1 : Fin k → Rq) (μ : M) (H : M → W → C)
    (enc : (Fin k → ι → ℤ) → W) (sampleInBall : C → Rq) (ctilde : C) (z : Fin l → Rq)
    (h : Fin k → ι → Bool) : Prop :=
  (∀ i, (normInf q b (z i) : ℤ) < (γ1 : ℤ) - β) ∧
    ctilde = H μ (enc (fun j => useHintOf q γ2 b (h j)
      ((A.mulVec z - sampleInBall ctilde • (fun j => (2 : Rq) ^ d * t1 j)) j)))

end

end MlDsaCore


