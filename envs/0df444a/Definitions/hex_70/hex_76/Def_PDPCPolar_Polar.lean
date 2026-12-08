-- Prove2me | Definitions.hex_70.hex_76.Def_PDPCPolar_Polar
-- name    : PDPCPolar_Polar
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:21:03.617481+00:00
-- url     : https://prove2.me/theorems/7076f65e-b8d1-5942-bffc-a29ed7badeca
-- title:
--   The $d$-ary polar EACSS code: $K_m$, synthesized amplitude and phase channels (40), (42), good sets (44), registers (47), SC decoders (52), (58)
-- statement:
--   Setting of Sec. 4: $\sigma_{AB}=N_B[\chi_{AB}]$ with $N$ the PDPC channel with coefficients $\alpha$ and $|\chi\rangle=\sum_k\sqrt{p_k}|k\rangle|k\rangle$; $m=2^n$, indices $[m]$ written $0,\dots,m-1$.
--
--   * $K_m=B_mK_2^{\otimes n}$ over $\mathbb F_d$ with $K_2=\begin{pmatrix}1&0\\1&1\end{pmatrix}$ and $B_m$ the bit reversal: $(K_m)_{ij}=1$ iff every binary digit $b$ of $j$ is a digit $n-1-b$ of $i$. $H=K_m^T$, $G=(H^T)^{-1}=K_m^{-1}$ (35).
--   * $W^{(i)}_{A,m}$ (40): input $U_i$, output $U^{i-1}B^m$, with $U^m=HK^m$ and $\Pr[K^m=k,B^m=b]=\prod_tp_{k_t}W_A(b_t|k_t)$ (52), $p_kW_A(b|k)=\langle k,b|\sigma_{AB}|k,b\rangle$; `ZA` $=Z(W^{(i)}_{A,m})$.
--   * $W^{(i)}_{P,m}$ (42): uniform input $V_i$, output $V^m_{i+1}A'^mB^m$, branches $d^{-m}\sum_{x:(Gx)_i=v}|(Gx)^m_{i+1}\rangle\langle(Gx)^m_{i+1}|\otimes Z^x\sigma^{\otimes m}_{A'B}Z^{-x}$; `FP` $=F(W^{(i)}_{P,m})$.
--   * $G_A=\{i:Z(W^{(i)}_{A,m})<2^{-m^\beta}\}$, $G_P=\{i:F(W^{(i)}_{P,m})<2^{-m^\beta}\}$ (44); registers (47) $\bar A=G_A\cap G_P$, $\check A=B_A\cap G_P$, $\hat A=G_A\cap B_P$, $\underline A=B_A\cap B_P$; the polar code $(H=K_m^T,(47))$, so $F_Z=B_A$ and $F_X=B_P$.
--   * **SC amplitude decoder** (p. 12): a rule $\hat u^m=\mathrm{dec}(b^m,y)$ with $\hat u_i=u_i$ on $F_Z$ and, for $i\in G_A$, $\hat u_i$ a maximizer of $\Pr[U^{i-1}=\hat u^{i-1},U_i=u,B^m=b^m]$ (any tie-breaking); its POVM elements project onto $\{b^m:\mathrm{dec}(b^m,y)_{G_A}=w\}$.
--   * **SC phase decoder** (pp. 13-14): projective measurements $\Pi^{(i)}_{v|v^m_{i+1}}$ ($i\in G_P$) attaining $P_{\rm err}(W^{(i)}_{P,m})$ (the measurement that reads $v^m_{i+1}$ and then applies $\Pi^{(i)}$ is optimal in (37)); the POVM element (58) $\Gamma^{(v_{F_X})}_{v_{G_P}}=\Pi^{(m)}\cdots\Pi^{(1)}\cdots\Pi^{(m)}$ with $\Pi^{(i)}=I$ on $F_X$.
--   * `schemeFid`, `scFid`: output fidelity of the Theorem 1 scheme with the polar code and given (resp. SC) decoders; `polarRate` $=(|\bar A|-|\underline A|)\log_2d/m$.
--
--   **Formalization Note.** $Z(W^{(i)}_{A,m})$ is computed from the joint distribution after measuring $B^m$ in the standard basis, which is the paper's classical description (p. 10: for PDPC channels this measurement loses no information and $F(W^{(i)}_{A,m})=Z(W^{(i)}_{A,m})$).
-- source:
--   Mandal, Piveteau, Pfister, Renes, Efficient capacity-achieving entanglement generation with application to pure-loss Bosonic channels, arXiv:2610.03674v1, Secs. 4.1-4.7, Eqs. (35), (40), (42), (44)-(47), (52), (58), pp. 9-14

import Mathlib
import Definitions.hex_2f.hex_e3.Def_PDPCPolar_Basic
import Definitions.hex_c6.hex_d4.Def_PDPCPolar_PDPC
import Definitions.hex_dc.hex_19.Def_PDPCPolar_CQ
import Definitions.hex_b5.hex_f9.Def_PDPCPolar_EACSS
import Definitions.hex_97.hex_c2.Def_PDPCPolar_LOCC

open Matrix
open scoped ComplexOrder

noncomputable section

namespace PDPCPolar

/-!
# The `d`-ary polar EACSS code on a PDPC channel: polar transform, synthesized amplitude and phase
# channels, good sets, registers and the successive-cancellation decoders

arXiv:2610.03674v1, Secs. 4.1–4.7, Eqs. (35), (40), (42), (44)–(47), (50)–(58), pp. 9–14.

Setting (Sec. 4): `σ_AB = N_B[χ_AB]` with `N` the PDPC channel with coefficients `α` and
`|χ⟩ = ∑_k √p_k |k⟩|k⟩` (`sigmaVec α p`, Bob's `B ≅ ℂ^d`, environment `E ≅ ℂ^d`); `m = 2^n`;
indices `[m] = {1, …, m}` are `Fin (2^n)` (`i` ↔ `i + 1`).

* `Km n = B_m K_2^{⊗n}` over `F_d`, `K_2 = [[1,0],[1,1]]`, `B_m` the bit-reversal permutation:
  `K_2^{⊗n}(i, j) = 1` iff the binary digits of `j` are a subset of those of `i`, and
  `(B_m A)(i, j) = A(rev i, j)`; so `Km n i j = 1` iff `∀ b < n, bit_b(j) → bit_{n−1−b}(i)`.
  `H = K_m^T` and `G = (H^T)^{−1} = K_m^{−1}` (35).
* `ampJoint n α p i w u b = Pr[U^{i−1} = w, U_i = u, B^m = b]` with `U^m = H K^m`,
  `Pr[K^m = k, B^m = b] = ∏_t p_{k_t} W_A(b_t|k_t)` (52), `p_k W_A(b|k) = ⟨k,b|σ_AB|k,b⟩`; this is the
  joint distribution of the synthesized amplitude channel `W^{(i)}_{A,m}` (40) with its output
  `U^{i−1} B^m` measured in the standard basis of `B^m` (lossless for PDPC channels, p. 10), and
  `ZA n α p i = Z(W^{(i)}_{A,m})`.
* `phaseBranch n α p i v` is the branch `d^{−1} ρ^{(i)}_{P,v}` of the synthesized phase channel
  `W^{(i)}_{P,m}` (42) (uniform input), on the output `V^m_{i+1} A′^m B^m`; `FP = F(W^{(i)}_{P,m})`.
* `thr n β = 2^{−m^β}`; `goodA`, `goodP` are `G_A`, `G_P` (44) (strict inequality);
  `regPolar` assigns the registers (47): `Ā = G_A ∩ G_P`, `Ǎ = B_A ∩ G_P`, `Â = G_A ∩ B_P`,
  `A̲ = B_A ∩ B_P`; `polarCode` is the EACSS code `(H = K_m^T, (47))`, so that `F_Z = Ǎ ∪ A̲ = B_A`
  and `F_X = Â ∪ A̲ = B_P`.
* **SC amplitude decoder** (p. 12): a decision rule `dec b y ∈ F_d^m` (estimate `û^m` from the
  standard-basis outcomes `b` of `B^m` and the frozen values `y = u_{F_Z}`) is successive
  cancellation when `û_i = y_i` on `F_Z` and, for `i ∈ G_A`, `û_i` maximizes
  `Pr[U^{i−1} = û^{i−1}, U_i = u, B^m = b]` over `u` (MAP of `u_i` given `û^{i−1}` and `b^m`; any
  tie-breaking). Its POVM elements are the projectors onto `{b : (dec b y)_{G_A} = w}`.
* **SC phase decoder** (pp. 13–14): projective measurements `Π^{(i)}_{v|v^m_{i+1}}` on `A′^mB^m`
  (`i ∈ G_P`) that attain `P_err(W^{(i)}_{P,m})`, i.e. the measurement that reads `V^m_{i+1}` and
  then applies `Π^{(i)}_{·|v^m_{i+1}}` is optimal in (37); the POVM element (58)
  `Γ^{(v_{F_X})}_{v_{G_P}} = Π^{(m)} ⋯ Π^{(1)} ⋯ Π^{(m)}` (each `Π^{(i)}` conditioned on `v^m_{i+1}`,
  `Π^{(i)} = I` for `i ∈ F_X`).
-/

variable {d : ℕ} [NeZero d]

attribute [local instance] Classical.propDecidable

/-- The polar transform `K_m = B_m K_2^{⊗n}` over `F_d`, `m = 2^n` (Sec. 4.1). -/
def Km (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod d) :=
  fun i j => if ∀ b < n, (j : ℕ).testBit b → (i : ℕ).testBit (n - 1 - b) then 1 else 0

/-- `H = K_m^T`. -/
def Hpol (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod d) := (Km (d := d) n)ᵀ

/-- `G = (H^T)^{−1} = K_m^{−1}`. -/
def Gpol (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod d) := ((Hpol (d := d) n)ᵀ)⁻¹

/-- `Pr[U^{i−1} = w, U_i = u, B^m = b]` for `U^m = H K^m`, `Pr[K^m = k, B^m = b] = ∏_t ⟨k_t,b_t|σ_AB|k_t,b_t⟩`
(52); the joint distribution of the synthesized amplitude channel `W^{(i)}_{A,m}` (40) measured in
the standard basis of `B^m`. -/
def ampJoint (n : ℕ) (α : ZMod d → ZMod d → ℂ) (p : ZMod d → ℝ) (i : Fin (2 ^ n))
    (w : {j : Fin (2 ^ n) // j < i} → ZMod d) (u : ZMod d) (b : Fin (2 ^ n) → ZMod d) : ℝ :=
  ∑ k : Fin (2 ^ n) → ZMod d,
    if (Hpol n *ᵥ k) i = u ∧ ∀ j : {j : Fin (2 ^ n) // j < i}, (Hpol n *ᵥ k) j.1 = w j then
      ∏ t, (sigmaAB α p (k t, b t) (k t, b t)).re
    else 0

/-- `Z(W^{(i)}_{A,m})`: the Bhattacharyya parameter of the `i`th synthesized amplitude channel,
input `U_i`, output `(U^{i−1}, B^m)`. -/
def ZA (n : ℕ) (α : ZMod d → ZMod d → ℂ) (p : ZMod d → ℝ) (i : Fin (2 ^ n)) : ℝ :=
  bhatt (fun u (y : ({j : Fin (2 ^ n) // j < i} → ZMod d) × (Fin (2 ^ n) → ZMod d)) =>
    ampJoint n α p i y.1 u y.2)

/-- Output system `V^m_{i+1} A′^m B^m` of the `i`th synthesized phase channel. -/
abbrev PhaseOut (d : ℕ) (n : ℕ) (i : Fin (2 ^ n)) : Type :=
  ({j : Fin (2 ^ n) // i < j} → ZMod d) × ((Fin (2 ^ n) → ZMod d) × (Fin (2 ^ n) → ZMod d))

/-- The branch `d^{−1} ρ^{(i)}_{P,v}` of the `i`th synthesized phase channel (42):
`d^{−m} ∑_{x : (Gx)_i = v} |(Gx)^m_{i+1}⟩⟨(Gx)^m_{i+1}| ⊗ Z^x_{A′^m} σ^{⊗m}_{A′B} Z^{−x}_{A′^m}`. -/
def phaseBranch (n : ℕ) (α : ZMod d → ZMod d → ℂ) (p : ZMod d → ℝ) (i : Fin (2 ^ n))
    (v : ZMod d) : Matrix (PhaseOut d n i) (PhaseOut d n i) ℂ :=
  fun y y' => ((1 / (d : ℝ) ^ (2 ^ n) : ℝ) : ℂ) *
    ∑ x : Fin (2 ^ n) → ZMod d,
      if (Gpol n *ᵥ x) i = v ∧ (∀ j, y.1 j = (Gpol n *ᵥ x) j.1) ∧ (∀ j, y'.1 j = (Gpol n *ᵥ x) j.1)
      then zConjPow x (sigmaABPow (m := 2 ^ n) (sigmaVec α p)) y.2 y'.2 else 0

/-- `F(W^{(i)}_{P,m})`: the pairwise fidelity (36) of the `i`th synthesized phase channel (uniform
input). -/
def FP (n : ℕ) (α : ZMod d → ZMod d → ℂ) (p : ZMod d → ℝ) (i : Fin (2 ^ n)) : ℝ :=
  pairFid (phaseBranch n α p i)

/-- The threshold `2^{−m^β}`, `m = 2^n`. -/
def thr (n : ℕ) (β : ℝ) : ℝ := (2 : ℝ) ^ (-(((2 : ℝ) ^ n) ^ β))

/-- The good set `G_A = {i : Z(W^{(i)}_{A,m}) < 2^{−m^β}}` (44). -/
def goodA (n : ℕ) (α : ZMod d → ZMod d → ℂ) (p : ZMod d → ℝ) (β : ℝ) : Finset (Fin (2 ^ n)) :=
  Finset.univ.filter fun i => ZA n α p i < thr n β

/-- The good set `G_P = {i : F(W^{(i)}_{P,m}) < 2^{−m^β}}` (44). -/
def goodP (n : ℕ) (α : ZMod d → ZMod d → ℂ) (p : ZMod d → ℝ) (β : ℝ) : Finset (Fin (2 ^ n)) :=
  Finset.univ.filter fun i => FP n α p i < thr n β

/-- The registers (47): `Ā = G_A ∩ G_P`, `Ǎ = B_A ∩ G_P`, `Â = G_A ∩ B_P`, `A̲ = B_A ∩ B_P`. -/
def regPolar (n : ℕ) (α : ZMod d → ZMod d → ℂ) (p : ZMod d → ℝ) (β : ℝ) (i : Fin (2 ^ n)) : Reg :=
  if i ∈ goodA n α p β then (if i ∈ goodP n α p β then Reg.bar else Reg.hat)
  else (if i ∈ goodP n α p β then Reg.check else Reg.under)

/-- The polar EACSS code of Theorem 2: `H = K_m^T` and the registers (47). -/
def polarCode (n : ℕ) (α : ZMod d → ZMod d → ℂ) (p : ZMod d → ℝ) (β : ℝ) : EACSSCode d (2 ^ n) :=
  ⟨Hpol n, regPolar n α p β⟩

/-! ### Successive-cancellation amplitude decoder (Sec. 4.6) -/

/-- A decision rule for the transformed amplitude information: from the standard-basis outcomes
`b^m` of `B^m` and the frozen values `y = u_{F_Z}`, an estimate `û^m ∈ F_d^m`. -/
abbrev AmpDecRule (n : ℕ) (α : ZMod d → ZMod d → ℂ) (p : ZMod d → ℝ) (β : ℝ) : Type :=
  (Fin (2 ^ n) → ZMod d) → ((polarCode n α p β).ZIdx → ZMod d) → Fin (2 ^ n) → ZMod d

/-- `dec` is a successive-cancellation decoder for the transformed amplitude information:
`û_i = u_i` (the frozen value) for `i ∈ F_Z`, and for `i ∈ G_A`, `û_i` is a maximum a posteriori
estimate of `u_i` given `û^{i−1}` and the standard-basis outcomes `b^m` (any tie-breaking). -/
def IsSCAmp (n : ℕ) (α : ZMod d → ZMod d → ℂ) (p : ZMod d → ℝ) (β : ℝ)
    (dec : AmpDecRule n α p β) :
    Prop :=
  ∀ b y, (∀ i : (polarCode n α p β).ZIdx, dec b y i.1 = y i) ∧
    ∀ i : (polarCode n α p β).GAIdx, ∀ u : ZMod d,
      ampJoint n α p i.1 (fun j => dec b y j.1) u b ≤
        ampJoint n α p i.1 (fun j => dec b y j.1) (dec b y i.1) b

/-- The POVM of the SC amplitude decoder: `Λ^{(y)}_w` is the projector onto the strings `b^m`
(standard basis of `B^m`) with `(dec b y)_{G_A} = w`. -/
def scAmpPOVM (n : ℕ) (α : ZMod d → ZMod d → ℂ) (p : ZMod d → ℝ) (β : ℝ)
    (dec : AmpDecRule n α p β)
    (y : (polarCode n α p β).ZIdx → ZMod d) (w : (polarCode n α p β).GAIdx → ZMod d) :
    Matrix (Fin (2 ^ n) → ZMod d) (Fin (2 ^ n) → ZMod d) ℂ :=
  Matrix.diagonal fun b => if restrGA (polarCode n α p β) (dec b y) = w then 1 else 0

/-! ### Successive-cancellation phase decoder (Sec. 4.7) -/

/-- A family of measurements `Π^{(i)}_{v|v^m_{i+1}}` on `A′^m B^m`, one for each index `i` and each
value `v^m_{i+1}` of the later transformed phase information, with outcomes `v ∈ F_d`. -/
abbrev PhaseMeasFamily (d : ℕ) (n : ℕ) : Type :=
  (i : Fin (2 ^ n)) → ({j : Fin (2 ^ n) // i < j} → ZMod d) → ZMod d →
    Matrix ((Fin (2 ^ n) → ZMod d) × (Fin (2 ^ n) → ZMod d))
      ((Fin (2 ^ n) → ZMod d) × (Fin (2 ^ n) → ZMod d)) ℂ

/-- The measurement on `V^m_{i+1} A′^m B^m` that reads `v^m_{i+1}` and then applies
`{Π^{(i)}_{v|v^m_{i+1}}}_v`. -/
def blockMeas {n : ℕ} (Pm : PhaseMeasFamily d n) (i : Fin (2 ^ n)) (v : ZMod d) :
    Matrix (PhaseOut d n i) (PhaseOut d n i) ℂ :=
  fun y y' => if y.1 = y'.1 then Pm i y.1 v y.2 y'.2 else 0

/-- For every `i ∈ G_P` and every `v^m_{i+1}`, `{Π^{(i)}_{v|v^m_{i+1}}}_v` is a projective
measurement, and together they attain `P_err(W^{(i)}_{P,m})` (37). -/
def IsOptPhaseProj (n : ℕ) (α : ZMod d → ZMod d → ℂ) (p : ZMod d → ℝ) (β : ℝ)
    (Pm : PhaseMeasFamily d n) : Prop :=
  ∀ i ∈ goodP n α p β, (∀ w, IsProjMeas (Pm i w)) ∧
    ∑ v, (((1 - blockMeas Pm i v) * phaseBranch n α p i v).trace).re = perr (phaseBranch n α p i)

omit [NeZero d] in
/-- On `F_X = Â ∪ A̲` the complement `G_P = Ā ∪ Ǎ`. -/
theorem reg_gp_of_not_x {m : ℕ} (C : EACSSCode d m) (i : Fin m)
    (h : ¬ (C.reg i = Reg.hat ∨ C.reg i = Reg.under)) : C.reg i = Reg.bar ∨ C.reg i = Reg.check := by
  cases hr : C.reg i <;> simp_all

/-- The full transformed phase information `v^m` from the frozen values `y = v_{F_X}` and the
decoded values `w = v_{G_P}`. -/
def mergeXP {m : ℕ} (C : EACSSCode d m) (y : C.XIdx → ZMod d) (w : C.GPIdx → ZMod d) :
    Fin m → ZMod d :=
  fun i => if h : C.reg i = Reg.hat ∨ C.reg i = Reg.under then y ⟨i, h⟩
    else w ⟨i, reg_gp_of_not_x C i h⟩

/-- The POVM element (58) of the SC phase decoder:
`Γ^{(v_{F_X})}_{v_{G_P}} = Π^{(m)} ⋯ Π^{(1)} ⋯ Π^{(m)} = K† K` with `K = Π^{(1)} Π^{(2)} ⋯ Π^{(m)}`,
`Π^{(i)} = Π^{(i)}_{v_i|v^m_{i+1}}` for `i ∈ G_P` and `Π^{(i)} = I` for `i ∈ F_X`. -/
def scPhasePOVM (n : ℕ) (α : ZMod d → ZMod d → ℂ) (p : ZMod d → ℝ) (β : ℝ)
    (Pm : PhaseMeasFamily d n) (y : (polarCode n α p β).XIdx → ZMod d)
    (w : (polarCode n α p β).GPIdx → ZMod d) :
    Matrix ((Fin (2 ^ n) → ZMod d) × (Fin (2 ^ n) → ZMod d))
      ((Fin (2 ^ n) → ZMod d) × (Fin (2 ^ n) → ZMod d)) ℂ :=
  let v := mergeXP (polarCode n α p β) y w
  let P : Fin (2 ^ n) → Matrix ((Fin (2 ^ n) → ZMod d) × (Fin (2 ^ n) → ZMod d))
      ((Fin (2 ^ n) → ZMod d) × (Fin (2 ^ n) → ZMod d)) ℂ :=
    fun i => if i ∈ goodP n α p β then Pm i (fun j => v j.1) (v i) else 1
  let K := ((List.finRange (2 ^ n)).map P).prod
  Kᴴ * K

/-! ### The scheme of Theorem 2 -/

/-- Output fidelity `F(Φ_{ĀR̄}, Ψ_{ĀR̄})` of the scheme of Theorem 1 with the polar code, built from
decoders `Λ^{(y)}_w`, `Γ^{(y)}_w` through (50) and the negated (55). -/
def schemeFid (n : ℕ) (α : ZMod d → ZMod d → ℂ) (p : ZMod d → ℝ) (β : ℝ)
    (Λdec : ((polarCode n α p β).ZIdx → ZMod d) → ((polarCode n α p β).GAIdx → ZMod d) →
      Matrix (Fin (2 ^ n) → ZMod d) (Fin (2 ^ n) → ZMod d) ℂ)
    (Γdec : ((polarCode n α p β).XIdx → ZMod d) → ((polarCode n α p β).GPIdx → ZMod d) →
      Matrix ((Fin (2 ^ n) → ZMod d) × (Fin (2 ^ n) → ZMod d))
        ((Fin (2 ^ n) → ZMod d) × (Fin (2 ^ n) → ZMod d)) ℂ) : ℝ :=
  outFid (polarCode n α p β) (sigmaVec α p) (lamOfDec (polarCode n α p β) Λdec)
    (gamOfDecNeg (polarCode n α p β) Γdec)

/-- Output fidelity of the scheme with the successive-cancellation decoders `dec`, `Π`. -/
def scFid (n : ℕ) (α : ZMod d → ZMod d → ℂ) (p : ZMod d → ℝ) (β : ℝ)
    (dec : AmpDecRule n α p β)
    (Pm : PhaseMeasFamily d n) : ℝ :=
  schemeFid n α p β (scAmpPOVM n α p β dec) (scPhasePOVM n α p β Pm)

/-- The net rate `(|Ā| − |A̲|) log₂ d / m` of the polar scheme at `m = 2^n`. -/
def polarRate (n : ℕ) (α : ZMod d → ZMod d → ℂ) (p : ZMod d → ℝ) (β : ℝ) : ℝ :=
  netRate (polarCode n α p β)

end PDPCPolar


