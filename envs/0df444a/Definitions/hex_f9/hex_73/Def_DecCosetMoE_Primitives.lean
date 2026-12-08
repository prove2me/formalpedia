-- Prove2me | Definitions.hex_f9.hex_73.Def_DecCosetMoE_Primitives
-- name    : DecCosetMoE_Primitives
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:42:50.970404+00:00
-- url     : https://prove2.me/theorems/f973915f-844e-589d-bd94-2950dc1d90ff
-- title:
--   Classical circuits, post-quantum iO, subspace-hiding obfuscation, one-way functions, puncturable PRFs, injective/lossy functions and the LWE reading, universal hashing, min-entropy (Definitions 1–8)
-- statement:
--   Classical circuits are the published Boolean circuits. **iO** (Definition 4): a PPT obfuscator, perfectly correct, and for every QPT sampler outputting two same-size circuits with quantum auxiliary information that are functionally equivalent except with negligible probability, every QPT adversary distinguishes $\mathrm{iO}(C_0)$ from $\mathrm{iO}(C_1)$ (with the auxiliary state) with negligible advantage. **shO** (Definition 5) for $d_0<d_1\le N$: PPT, correct on subspaces of dimension $d_0$ or $d_1$ except with negligible probability, and $(R,\mathrm{shO}(S_0))\approx_c(R,\mathrm{shO}(S_1))$ for a uniform $d_1$-dimensional superspace $S_1$; subspaces are input as their reduced row echelon bases. **OWF**: deterministic polynomial time, negligible inversion probability for QPT inverters. **Puncturable PRF** (Definitions 1–2): punctured correctness and pseudorandomness at the punctured points against QPT distinguishers. **Injective/lossy functions** (Definition 8): injective mode injective, lossy mode image at most $2^{\ell_{img}}$, modes indistinguishable. **LWELossy**: for every $c>0$ and polynomially bounded $\ell_{in}\ge\lambda^c$ there is an injective/lossy family with $\ell_{img}\le\lambda^{2c/3}$ (Theorem 11's conclusion). **Universal hashing** (Definition 7) and **average conditional min-entropy** $\tilde H_\infty(X\mid Z)=-\log_2\sum_z\max_x\Pr[X=x,Z=z]$ (Definition 6).
--
--   **Formalization Note** "Quantum hardness of LWE" is never defined in the paper; its only use is Theorem 11, so the assumption is stated as Theorem 11's conclusion (LWE implies it by the quoted Theorem 11). "Post-quantum one-way function" uses the standard definition.
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Definitions 1–8 and Theorems 9, 11, pp. 22–26

import Mathlib
import Definitions.hex_aa.hex_7d.Def_PPADSIS_SubexpSIS_Circuit
import Definitions.hex_f4.hex_dd.Def_DecCosetMoE_Compute

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-! # Cryptographic primitives: classical circuits, iO, subspace-hiding obfuscation, one-way
functions, puncturable PRFs, injective/lossy functions, universal hashing, min-entropy

arXiv:2608.18841v2, §3.2 (Definitions 1–2, pp. 22–23), §3.4 (Definition 4, p. 24), §3.5
(Definition 5, p. 25), §3.6 (Definitions 6–7, p. 25), §3.7 (Definition 8 and Theorem 11, p. 26).
Every assumption is post-quantum (§3.1, p. 21): distinguishers, inverters and samplers are uniform
QPT algorithms (`QAlg`). Classical circuits are the published Boolean circuits
`PPADSIS.SubexpSIS.Circuit` (gates `const`, `not`, `and`, `or`; size = inputs + gates) with their
published injective description `enc`. -/

variable {G : GateSet}

/-- Classical (Boolean) circuits, the published `PPADSIS.SubexpSIS.Circuit`. -/
abbrev BCirc := PPADSIS.SubexpSIS.Circuit

open Classical in
/-- Decoding of circuit descriptions (`none` if the string describes no well-formed circuit). -/
def decBC (s : Str) : Option BCirc :=
  if h : ∃ C : BCirc, C.WF ∧ C.enc = s then some h.choose else none

/-- Two circuits compute the same function: same input and output lengths and equal outputs on
every input. -/
def FunEq (C0 C1 : BCirc) : Prop :=
  C0.nIn = C1.nIn ∧ C0.outs.length = C1.outs.length ∧
    ∀ x : Str, x.length = C0.nIn → C0.eval x = C1.eval x

/-- The output distribution of a classical PPT algorithm, as a function of its input. -/
abbrev runDist (M : UPPT) (x : Str) : FDist := pptDist M x

/-- The output distribution of a QPT algorithm with classical input `x`, no quantum input,
relative to the oracle `O`. -/
def QAlg.outDist (A : QAlg G) (O : Str → Bool) (x : Str) : FDist :=
  A.runSplit O x QSt.unit fun y σ => Finsupp.single y σ.tr

/-! ### Indistinguishability obfuscation (Definition 4) -/

/-- An obfuscator for classical circuits: a classical PPT algorithm (published `UPPT`) run on
`(1^λ, ⟨C⟩)`; its output is the description of the obfuscated circuit `C̃`. -/
abbrev Obfuscator := UPPT

/-- The distribution of `iO(1^λ, C)`. -/
def obfDist (O : Obfuscator) (lam : ℕ) (C : BCirc) : FDist := pptDist O (pair (unary lam) C.enc)

open Classical in
/-- **Correctness of iO** (Definition 4, p. 24): for all `λ`, every circuit `C` and every input
`x`, `Pr[C̃(x) = C(x) : C̃ ← iO(1^λ, C)] = 1`. -/
def ObfCorrect (O : Obfuscator) : Prop :=
  ∀ lam (C : BCirc), C.WF → ∀ x : Str, x.length = C.nIn →
    (obfDist O lam C).exp (fun s => if (decBC s).map (fun D => D.eval x) = some (C.eval x)
      then 1 else 0) = 1

open Classical in
/-- The sampler's classical output describes two well-formed circuits `C0, C1` of the same size
computing the same function. -/
def IOSampOK (y : Str) : Prop :=
  ∃ C0 C1 : BCirc, decBC (comp y 0) = some C0 ∧ decBC (comp y 1) = some C1 ∧
    C0.size = C1.size ∧ FunEq C0 C1

open Classical in
/-- `Pr[∀x C0(x) = C1(x) (and the circuits are valid and of equal size) : (C0, C1, R_aux) ← B(1^λ)]`. -/
def ioSampGood (Bs : QAlg G) (lam : ℕ) : ℝ :=
  Bs.runSplit noO (unary lam) QSt.unit fun y σ => if IOSampOK y then σ.tr else 0

/-- `Pr[A(iO(1^λ, C_b), R_aux) = 1 : (C0, C1, R_aux) ← B(1^λ)]`: the sampler outputs
`⟨C0⟩, ⟨C1⟩` as the first two tuple components of its classical output and the auxiliary
quantum information in its register `R1`. -/
def ioAcc (O : Obfuscator) (Bs D : QAlg G) (b : Bool) (lam : ℕ) : ℝ :=
  Bs.runSplit noO (unary lam) QSt.unit fun y σ =>
    match decBC (comp y (if b then 1 else 0)) with
    | some Cb => (obfDist O lam Cb).exp fun obf =>
        reTr (D.povm noO (tup [unary lam, obf]) σ.n1 (· = bstr true) * σ.lmat)
    | none => 0

/-- **Post-quantum security of iO** (Definition 4, p. 24): for every QPT sampler `B` outputting
two same-size circuits and quantum auxiliary information, with `Pr[∀x C0(x) = C1(x)] ≥ 1 − negl`,
and every QPT adversary `A`, the advantage
`|Pr[A(iO(C0), R_aux) = 1] − Pr[A(iO(C1), R_aux) = 1]|` is negligible. -/
def ObfSecure (G : GateSet) (O : Obfuscator) : Prop :=
  ∀ Bs : QAlg G, (∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam, 1 - μ lam ≤ ioSampGood Bs lam) →
    ∀ D : QAlg G, IsNegl fun lam => ioAcc O Bs D false lam - ioAcc O Bs D true lam

/-- **Post-quantum secure indistinguishability obfuscation** (Definition 4): a PPT obfuscator for
all (polynomial-size) classical circuits that is perfectly correct and secure against QPT
samplers and adversaries. -/
def IsIO (G : GateSet) (O : Obfuscator) : Prop := ObfCorrect O ∧ ObfSecure G O

/-- The assumption "post-quantum secure iO exists". -/
def IOExists (G : GateSet) : Prop := ∃ O : Obfuscator, IsIO G O

/-! ### Subspaces as strings -/

/-- A vector of `𝔽₂^N` as an `N`-bit string. -/
def f2Str {N : ℕ} (v : F2V N) : Str := List.ofFn fun i => decide (v i = 1)

/-- An `N`-bit string as a vector of `𝔽₂^N` (missing bits are `0`). -/
def strF2 (N : ℕ) (s : Str) : F2V N := fun i => if s.getD i.val false then 1 else 0

open Classical in
/-- The pivot (first nonzero coordinate) of a vector, `N` for the zero vector. -/
def pivotIdx {N : ℕ} (v : F2V N) : ℕ :=
  if h : ∃ k, ∃ hk : k < N, v ⟨k, hk⟩ ≠ 0 then Nat.find h else N

/-- `L` is the reduced row echelon basis of the subspace `S`: nonzero vectors with strictly
increasing pivots, each pivot coordinate zero in the other vectors, spanning `S` (an element is in
`S` iff it is an `𝔽₂`-combination of `L`). It is unique. -/
def IsRREFBasis {N : ℕ} (L : List (F2V N)) (S : Finset (F2V N)) : Prop :=
  (∀ x, x ∈ S ↔ ∃ c : Fin L.length → ZMod 2, x = ∑ i, c i • L.get i) ∧
    (∀ i, L.get i ≠ 0) ∧
    (∀ i j : Fin L.length, i < j → pivotIdx (L.get i) < pivotIdx (L.get j)) ∧
    (∀ i j : Fin L.length, i ≠ j → ∀ hp : pivotIdx (L.get i) < N,
      L.get j ⟨pivotIdx (L.get i), hp⟩ = 0)

open Classical in
/-- **The canonical description of a subspace** `S ≤ 𝔽₂^N` given to algorithms: the tuple of its
reduced row echelon basis vectors. -/
def subDesc {N : ℕ} (S : Finset (F2V N)) : Str :=
  if h : ∃ L : List (F2V N), IsRREFBasis L S then tup (h.choose.map f2Str) else []

/-! ### Subspace-hiding obfuscation (Definition 5) -/

open Classical in
/-- The obfuscated circuit `Ŝ` decides membership in `S`: `Ŝ(x) = 1` iff `x ∈ S`, for every
`x ∈ 𝔽₂^N`. -/
def DecidesMem {N : ℕ} (S : Finset (F2V N)) (s : Str) : Prop :=
  ∃ C : BCirc, decBC s = some C ∧ ∀ x : F2V N, (C.eval (f2Str x) = [true] ↔ x ∈ S)

open Classical in
/-- `Pr[D(R, Ŝ) = 1]` where `(S0, R) ← B(1^λ)` and `Ŝ ← shO(1^λ, S)` with `S = S0` (`up = false`)
or `S` a uniform `d1`-dimensional superspace of `S0` (`up = true`) (Definition 5, eq. (8)). The
sampler outputs the description of `S0` as the first tuple component and `R` in `R1`. -/
def shoAcc (sho : UPPT) (N d1 : ℕ → ℕ) (Bs D : QAlg G) (up : Bool) (lam : ℕ) : ℝ :=
  Bs.runSplit noO (unary lam) QSt.unit fun y σ =>
    let S0 : Finset (F2V (N lam)) :=
      if h : ∃ S : Finset (F2V (N lam)), subDesc S = comp y 0 then h.choose else ∅
    let acc : Finset (F2V (N lam)) → ℝ := fun S =>
      (pptDist sho (pair (unary lam) (subDesc S))).exp fun obf =>
        reTr (D.povm noO (tup [unary lam, obf]) σ.n1 (· = bstr true) * σ.lmat)
    if up then avg ((subspacesDim (N lam) (d1 lam)).filter fun S => S0 ⊆ S) acc else acc S0

open Classical in
/-- **A post-quantum secure subspace-hiding obfuscator** (Definition 5, p. 25) for dimensions
`d0 < d1 ≤ N` (polynomially bounded): a PPT algorithm `shO(1^λ, S)` such that (correctness) for
every subspace of dimension `d0` or `d1`, except with negligible probability over its coins,
`Ŝ(x) = 1 ⟺ x ∈ S` for every `x`; and (security) for every QPT `B` that always outputs a
`d0`-dimensional subspace `S0` with quantum auxiliary information `R`, the distributions
`(R, shO(S0))` and `(R, shO(S1))`, `S1` a uniform `d1`-dimensional superspace of `S0`, are
computationally indistinguishable by QPT distinguishers. -/
def IsSHO (G : GateSet) (sho : UPPT) (N d0 d1 : ℕ → ℕ) : Prop :=
  (∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam (S : Finset (F2V (N lam))),
      (S ∈ subspacesDim (N lam) (d0 lam) ∨ S ∈ subspacesDim (N lam) (d1 lam)) →
      1 - μ lam ≤ (pptDist sho (pair (unary lam) (subDesc S))).exp
        (fun s => if DecidesMem S s then 1 else 0)) ∧
    ∀ Bs : QAlg G,
      (∀ lam, Bs.allSplit noO (unary lam) QSt.unit fun y _ =>
        ∃ S ∈ subspacesDim (N lam) (d0 lam), subDesc S = comp y 0) →
      ∀ D : QAlg G, IsNegl fun lam => shoAcc sho N d1 Bs D false lam - shoAcc sho N d1 Bs D true lam

/-- The assumption "post-quantum secure subspace-hiding obfuscation for `N = 4n`, `d0 = 2n`,
`d1 = 3n` exists" (Theorem 9's parameters, used in Theorem 22, p. 25). -/
def SHOExists (G : GateSet) (n : ℕ → ℕ) : Prop :=
  ∃ sho : UPPT, IsSHO G sho (fun l => 4 * n l) (fun l => 2 * n l) (fun l => 3 * n l)

/-! ### One-way functions -/

/-- **Post-quantum one-way function** (standard; §3.1: "one-way functions means post-quantum
secure one-way functions"): `f` is computable in deterministic polynomial time and every QPT
inverter `A`, given `(1^m, f(x))` for uniform `x ∈ {0,1}^m`, outputs a preimage of `f(x)` with
probability negligible in `m`. -/
def IsPQOWF (G : GateSet) (f : Str → Str) : Prop :=
  PolyTimeComputable f ∧ ∀ A : QAlg G, Negligible fun m =>
    (unifBits m).exp fun x => A.expect noO (tup [unary m, f x]) fun x' => if f x' = f x then 1 else 0

/-- The assumption "post-quantum one-way functions exist". -/
def OWFExists (G : GateSet) : Prop := ∃ f : Str → Str, IsPQOWF G f

/-! ### Puncturable PRFs (Definitions 1–2) -/

/-- **A puncturable PRF scheme** (Definitions 1–2, pp. 22–23) with key, input and output lengths
`c(λ), m(λ), n(λ)`: a PPT key generator `Gen(1^λ)`, a deterministic polynomial-time evaluation
`F(K, x)` (also used for punctured keys) and a PPT puncturing algorithm `Puncture(K, S)` (`S` given
as the tuple of its elements). -/
structure PPRF where
  /-- Input length `m(λ)`. -/
  inLen : ℕ → ℕ
  /-- Output length `n(λ)`. -/
  outLen : ℕ → ℕ
  /-- `PRF.Gen(1^λ)`. -/
  gen : UPPT
  /-- `F(K, x)`, run on `pair K x`. -/
  eval : Str → Str
  eval_poly : PolyTimeComputable eval
  /-- `PRF.Puncture(K, S)`, run on `pair K ⟨S⟩`. -/
  punct : UPPT

open Classical in
/-- `Pr[A(K{S}, v) = 1]` with `K ← Gen(1^λ)`, `K{S} ← Puncture(K, S)` and `v` the tuple of
`F_K(x)` over `x ∈ S` (listed in a fixed order) (`real = true`) or of independent uniform strings
of length `n(λ)` (`real = false`). -/
def pprfAcc (F : PPRF) (S : ℕ → List Str) (D : QAlg G) (real : Bool) (lam : ℕ) : ℝ :=
  (pptDist F.gen (unary lam)).exp fun K =>
    (pptDist F.punct (pair K (tup (S lam)))).exp fun KS =>
      if real then D.expect noO (tup [unary lam, KS, tup ((S lam).map fun x => F.eval (pair K x))])
          (fun o => if o = bstr true then 1 else 0)
      else (List.foldr (fun _ (k : (List Str → ℝ) → ℝ) (g : List Str → ℝ) =>
          (unifBits (F.outLen lam)).exp fun u => k fun us => g (u :: us))
          (fun g => g []) (S lam))
        (fun us => D.expect noO (tup [unary lam, KS, tup us])
          (fun o => if o = bstr true then 1 else 0))

open Classical in
/-- **A post-quantum secure puncturable PRF** (Definitions 1–2): punctured correctness (for every
polynomial-size `S ⊆ {0,1}^{m(λ)}` and `x ∉ S`, `F_{K{S}}(x) = F_K(x)` with probability one) and
pseudorandomness at the punctured points against QPT distinguishers, for every polynomial-size
family of sets `S_λ` (listed without repetition). -/
def IsPPRF (G : GateSet) (F : PPRF) : Prop :=
  (∀ lam (S : List Str) (x : Str), (∀ s ∈ S, s.length = F.inLen lam) →
      x.length = F.inLen lam → x ∉ S →
      (pptDist F.gen (unary lam)).exp (fun K => (pptDist F.punct (pair K (tup S))).exp
        fun KS => if F.eval (pair KS x) = F.eval (pair K x) then 1 else 0) = 1) ∧
    ∀ S : ℕ → List Str, (∀ lam, (S lam).Nodup ∧ ∀ s ∈ S lam, s.length = F.inLen lam) →
      PolyBounded (fun lam => (S lam).length) →
      ∀ D : QAlg G, IsNegl fun lam => pprfAcc F S D true lam - pprfAcc F S D false lam

/-! ### Injective/lossy functions (Definition 8) and the LWE reading -/

/-- **An injective/lossy function family** (Definition 8, p. 26) with domain `{0,1}^{ℓin(λ)}`:
two PPT algorithms outputting descriptions (circuits) of deterministic functions. -/
structure LossyFam where
  /-- `LF.Gen_inj`. -/
  genInj : UPPT
  /-- `LF.Gen_loss`. -/
  genLoss : UPPT

open Classical in
/-- `LF` is a post-quantum secure injective/lossy family on `{0,1}^{ℓin(λ)}` with image bound
`ℓimg`: (1) every function output by `Gen_inj(1^λ)` is injective on `{0,1}^{ℓin}`, (2) every
function output by `Gen_loss(1^λ)` has image of size at most `2^{ℓimg(λ)}`, (3) the two output
distributions are computationally indistinguishable against QPT algorithms. -/
def IsLossyFam (G : GateSet) (LF : LossyFam) (lin : ℕ → ℕ) (limg : ℕ → ℝ) : Prop :=
  (∀ lam, ∀ s ∈ (pptDist LF.genInj (unary lam)).support, ∃ L : BCirc, decBC s = some L ∧
      L.nIn = lin lam ∧ ∀ x x' : Bits (lin lam),
        L.eval (List.ofFn x) = L.eval (List.ofFn x') → x = x') ∧
    (∀ lam, ∀ s ∈ (pptDist LF.genLoss (unary lam)).support, ∃ L : BCirc, decBC s = some L ∧
      L.nIn = lin lam ∧
      ((Finset.univ : Finset (Bits (lin lam))).image fun x => L.eval (List.ofFn x)).card ≤
        (2 : ℝ) ^ limg lam) ∧
    ∀ D : QAlg G, IsNegl fun lam =>
      (pptDist LF.genInj (unary lam)).exp (fun s => D.expect noO (tup [unary lam, s])
          (fun o => if o = bstr true then 1 else 0)) -
        (pptDist LF.genLoss (unary lam)).exp (fun s => D.expect noO (tup [unary lam, s])
          (fun o => if o = bstr true then 1 else 0))

/-- **The LWE assumption, read through its only use** (Theorem 11, p. 26: "This is the parameter
setting used in the proof of Theorem 24"): for every constant `c > 0` and every polynomially
bounded `ℓin ≥ λ^c` there is a post-quantum secure injective/lossy family on `{0,1}^{ℓin}` with
`ℓimg ≤ λ^{2c/3}`. -/
def LWELossy (G : GateSet) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ lin : ℕ → ℕ, PolyBounded lin → (∀ lam : ℕ, (lam : ℝ) ^ c ≤ lin lam) →
    ∃ LF : LossyFam, IsLossyFam G LF lin fun lam => (lam : ℝ) ^ (2 * c / 3)

/-! ### Universal hashing and min-entropy (Definitions 6–7) -/

/-- **A universal hash family** from `{0,1}^ℓ` to `{0,1}^m` (Definition 7, p. 25): an efficiently
sampleable key (PPT `keyGen(1^λ)`), a polynomial-time evaluation `h_k(x) = ev(pair k x)` with
`m`-bit outputs, and `Pr_h[h(x) = h(x')] ≤ 2^{−m}` for all distinct `x, x' ∈ {0,1}^ℓ`. -/
structure HashFam where
  /-- Key sampler. -/
  keyGen : UPPT
  /-- Evaluation `h_k(x)`, run on `pair k x`. -/
  ev : Str → Str
  ev_poly : PolyTimeComputable ev

open Classical in
/-- `H` is universal from `{0,1}^{ℓ(λ)}` to `{0,1}^{m(λ)}`. -/
def IsUniversalHash (H : HashFam) (l m : ℕ → ℕ) : Prop :=
  ∀ lam, (∀ k ∈ (pptDist H.keyGen (unary lam)).support, ∀ x : Bits (l lam),
      (H.ev (pair k (List.ofFn x))).length = m lam) ∧
    ∀ x x' : Bits (l lam), x ≠ x' →
      (pptDist H.keyGen (unary lam)).exp
        (fun k => if H.ev (pair k (List.ofFn x)) = H.ev (pair k (List.ofFn x')) then 1 else 0) ≤
        1 / (2 : ℝ) ^ m lam

/-- The maximum of `f` over a finite set (`0` on the empty set). -/
def fmax {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ := if h : s.Nonempty then s.sup' h f else 0

open Classical in
/-- **Average conditional min-entropy** (Definition 6, eq. (9), p. 25) of `X(ω)` given `Z(ω)` for
`ω ← d`: `H̃∞(X | Z) = −log₂ Σ_z max_x Pr[X = x, Z = z]` (`= −log₂ Σ_z Pr[Z = z] max_x
Pr[X = x | Z = z]`). With `Z` constant it is the min-entropy of `X`. -/
def avgMinEnt {α : Type*} (d : α →₀ ℝ) (X Z : α → Str) : ℝ :=
  -Real.logb 2 (∑ z ∈ d.support.image Z, fmax (d.support.image X) fun x =>
    ∑ ω ∈ d.support.filter (fun ω => X ω = x ∧ Z ω = z), d ω)

/-- The min-entropy `H̃∞(D)` of a distribution. -/
def minEnt (d : FDist) : ℝ := avgMinEnt d id (fun _ => [])

end DecCosetMoE


