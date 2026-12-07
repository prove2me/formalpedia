-- Prove2me | Definitions.hex_f5.hex_77.Def_QIPCPQMA_Setup
-- name    : QIPCPQMA_Setup
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:11.785066+00:00
-- url     : https://prove2.me/theorems/f5770dd3-67e3-5920-999c-bfe82cbf29dd
-- title:
--   The code conventions of Section 3: qLTC, logical bases, generator matrices, local decoders, $W''_{f,W}$
-- statement:
--   This definition bundles the notation that Section 3 fixes for the rest of the paper (Notation 3.1). A **code setup** consists of
--
--   1. a CSS code $C=\mathrm{CSS}(H_X,H_Z)$ on $M$ qubits that is a quantum LTC with soundness $\rho>0$: both $C_X=\ker H_X$ and $C_Z=\ker H_Z$ are locally testable with soundness $\rho$ (Definition 2.17);
--   2. its dimension $B_q$ (number of logical qubits) and logical bases $F,G$ as in Lemma 2.9; $K_X=F$, $K_Z=G$;
--   3. generator matrices $E_W\in\mathbb F_2^{M\times B_W}$ of $C_W$ (injective, image exactly $C_W$);
--   4. decoders $D_W:\mathbb F_2^M\to\mathbb F_2^{B_W}$ that are **local** with parameter $\eta_W>0$ (Fact 2.19): for every $e$ with $|e|<\eta_Wd_{q,W}$ and every $z$,
--   $$|E_Wz+E_WD_W(E_Wz+e)|\le\frac{1}{\eta_W}|e|;$$
--   5. the tester parameters $\varepsilon\in(0,1)$ and $\kappa_W>\rho$ of the testers $L_W$ of Lemma 2.3, which sample $N_W=\lceil(\kappa_W/\rho)\log(1/\varepsilon)/(1-\varepsilon)\rceil$ rows of $H_W$.
--
--   Derived quantities: $\eta_q=\min(\eta_X,\eta_Z)$, $\kappa=\min(\kappa_X,\kappa_Z)$, $d_q=\min(d_{q,X},d_{q,Z})$. Finally, with $\tilde f(x)=f(KE_Wx)$, the observable $W''_{f,W}=S_W^{\dagger}D_{W}^{\dagger}(Z_{\tilde f})_TD_{W}S_W$ of Notation 3.4 acts, with the register $T$ in $|0\rangle$, as $S_W^{\dagger}\big(\sum_w(-1)^{f(KE_WD_W(w))}|w\rangle\langle w|\big)S_W$.
--
--   The paper instantiates $C$ with the codes of [DLV24] (Theorem 2.18) and takes Fact 2.19 as a property of their decoder; the lemmas of Sections 6-9 use only the properties listed here, and the mission states them for every code setup.
--
--   **Formalization Note** $|e|<\eta_Wd_{q,W}$ is compared in $[0,\infty]$, so it holds for every $e$ when $d_{q,W}=\infty$. The register $T$ is kept implicit (it starts and ends in $|0\rangle$).
-- source:
--   Baocheng Sun, Thomas Vidick, Probabilistically Checking Quantum Proofs, with Interaction, arXiv:2606.09588v1, p. 14, PDF 17, Definition 2.17; p. 15, PDF 18, Fact 2.19; p. 18, PDF 21, Notation 3.1; p. 19, PDF 22, Notation 3.4 (W'')

import Definitions.hex_ac.hex_95.Def_QIPCPQMA_CSS

/-!
# The code conventions of Section 3: qLTC, logical bases, generator matrices, local decoders

Baocheng Sun, Thomas Vidick, *Probabilistically Checking Quantum Proofs, with Interaction*,
arXiv:2606.09588v1, Definition 2.17 (p. 14, PDF 17), Fact 2.19 (p. 15, PDF 18), Notation 3.1
(p. 18, PDF 21) and the operator `W''_{f,W}` of Notation 3.4 (p. 19, PDF 22).

`CodeSetup` bundles exactly the data and properties that Notation 3.1 fixes for the rest of the
paper: a CSS code `C = CSS(H_X, H_Z)` on `M` qubits that is locally testable with soundness
`ρ > 0` (Definition 2.17), with `B_q` logical qubits and logical bases `F, G` (Lemma 2.9),
generator matrices `E_W` of `C_W = ker H_W`, decoders `D_W` that are local with parameter `η_W`
in the sense of Fact 2.19, and the parameters `ε ∈ (0,1)`, `κ_W > ρ` of the LTC testers `L_W`
of Lemma 2.3. Notation 3.1 instantiates `C` with the [DLV24] codes; the lemmas that use
`CodeSetup` are stated for every code with these properties.
-/

namespace QIPCPQMA

open Matrix

/-- `E ∈ 𝔽₂^{M×B}` is a generator matrix of `ker H`: its columns form a basis of `ker H`
(`E` is injective and its image is exactly `ker H`). -/
def IsGenerator {c M B : ℕ} (H : Matrix (Fin c) (Fin M) (ZMod 2))
    (E : Matrix (Fin M) (Fin B) (ZMod 2)) : Prop :=
  (∀ v, H *ᵥ (E *ᵥ v) = 0) ∧ Function.Injective (fun v => E *ᵥ v) ∧
    ∀ x, H *ᵥ x = 0 → ∃ v, E *ᵥ v = x

/-- `t < η · d` for a real `t ≥ 0`, a real `η > 0` and a distance `d ∈ ℕ ∪ {∞}`
(true for every `t` when `d = ∞`). -/
def BelowEtaD (η : ℝ) (d : ℕ∞) (t : ℝ) : Prop :=
  ENNReal.ofReal t < ENNReal.ofReal η * (d : ENNReal)

/-- Fact 2.19 (locality of the decoder `D_W : 𝔽₂^M → 𝔽₂^{B_W}` with parameter `η_W > 0`):
for every `e ∈ 𝔽₂^M` with `|e| < η_W d_{q,W}` and every `z ∈ 𝔽₂^{B_W}`,
`|E_W z + E_W D_W(E_W z + e)| ≤ (1/η_W)|e|`. Here `d_{q,W} = dqW H_W H_{W'}`. -/
def IsLocalDecoder {c c' M B : ℕ} (HW : Matrix (Fin c) (Fin M) (ZMod 2))
    (HW' : Matrix (Fin c') (Fin M) (ZMod 2)) (E : Matrix (Fin M) (Fin B) (ZMod 2))
    (D : F2Vec M → F2Vec B) (η : ℝ) : Prop :=
  0 < η ∧ ∀ (e : F2Vec M) (z : F2Vec B), BelowEtaD η (dqW HW HW') (hw e) →
    (hw (E *ᵥ z + E *ᵥ D (E *ᵥ z + e)) : ℝ) ≤ (hw e : ℝ) / η

/-- Notation 3.1: the code `C`, its classical codes `C_X = ker H_X`, `C_Z = ker H_Z`, logical
bases, generator matrices, local decoders and LTC tester parameters. -/
structure CodeSetup where
  /-- Codeword length `M`. -/
  M : ℕ
  /-- Number of rows of `H_X`. -/
  cX : ℕ
  /-- Number of rows of `H_Z`. -/
  cZ : ℕ
  /-- `X`-check matrix. -/
  HX : Matrix (Fin cX) (Fin M) (ZMod 2)
  /-- `Z`-check matrix. -/
  HZ : Matrix (Fin cZ) (Fin M) (ZMod 2)
  /-- `C = CSS(H_X, H_Z)` (Definition 2.7). -/
  css : IsCSS HX HZ
  /-- The soundness `ρ` of the qLTC. -/
  ρ : ℝ
  ρ_pos : 0 < ρ
  /-- Definition 2.17: `C_X` and `C_Z` are locally testable with soundness `ρ`. -/
  ltcX : IsLTC HX ρ
  ltcZ : IsLTC HZ ρ
  /-- The code dimension `B_q`. -/
  B : ℕ
  hB : B = logicalDim HX HZ
  /-- Logical bases `F, G` (Lemma 2.9). -/
  F : Matrix (Fin B) (Fin M) (ZMod 2)
  G : Matrix (Fin B) (Fin M) (ZMod 2)
  logical : IsLogicalBasis HX HZ F G
  /-- Dimensions `B_X`, `B_Z` of `C_X`, `C_Z`. -/
  BX : ℕ
  BZ : ℕ
  /-- Generator matrices `E_X`, `E_Z`. -/
  EX : Matrix (Fin M) (Fin BX) (ZMod 2)
  EZ : Matrix (Fin M) (Fin BZ) (ZMod 2)
  genX : IsGenerator HX EX
  genZ : IsGenerator HZ EZ
  /-- Decoders `D_X`, `D_Z`. -/
  DX : F2Vec M → F2Vec BX
  DZ : F2Vec M → F2Vec BZ
  /-- Locality parameters `η_X`, `η_Z` (Fact 2.19). -/
  ηX : ℝ
  ηZ : ℝ
  locX : IsLocalDecoder HX HZ EX DX ηX
  locZ : IsLocalDecoder HZ HX EZ DZ ηZ
  /-- The tester parameter `ε` of Lemma 2.3 (a small constant). -/
  ε : ℝ
  ε_pos : 0 < ε
  ε_lt_one : ε < 1
  /-- The tester soundness parameters `κ_X`, `κ_Z` (Lemma 2.3 requires `κ_W > ρ`). -/
  κX : ℝ
  κZ : ℝ
  ρ_lt_κX : ρ < κX
  ρ_lt_κZ : ρ < κZ

namespace CodeSetup

variable (C : CodeSetup)

/-- Number of rows of `H_W`. -/
def c : PauliBasis → ℕ
  | .X => C.cX
  | .Z => C.cZ

/-- Number of rows of `H_{W'}` (`W'` the complementary basis). -/
def c' : PauliBasis → ℕ
  | .X => C.cZ
  | .Z => C.cX

/-- `H_W`: the check matrix of `C_W`. -/
def H : (W : PauliBasis) → Matrix (Fin (C.c W)) (Fin C.M) (ZMod 2)
  | .X => C.HX
  | .Z => C.HZ

/-- `H_{W'}`: the complementary check matrix. -/
def H' : (W : PauliBasis) → Matrix (Fin (C.c' W)) (Fin C.M) (ZMod 2)
  | .X => C.HZ
  | .Z => C.HX

/-- `B_W = dim C_W`. -/
def BW : PauliBasis → ℕ
  | .X => C.BX
  | .Z => C.BZ

/-- `E_W`. -/
def E : (W : PauliBasis) → Matrix (Fin C.M) (Fin (C.BW W)) (ZMod 2)
  | .X => C.EX
  | .Z => C.EZ

/-- `D_W`. -/
def D : (W : PauliBasis) → F2Vec C.M → F2Vec (C.BW W)
  | .X => C.DX
  | .Z => C.DZ

/-- `K_W = F` for `W = X` and `K_W = G` for `W = Z`. -/
def K : PauliBasis → Matrix (Fin C.B) (Fin C.M) (ZMod 2)
  | .X => C.F
  | .Z => C.G

/-- `η_W`. -/
def η : PauliBasis → ℝ
  | .X => C.ηX
  | .Z => C.ηZ

/-- `κ_W`. -/
def κW : PauliBasis → ℝ
  | .X => C.κX
  | .Z => C.κZ

/-- `d_{q,W}` (Definition 2.8). -/
noncomputable def dW (W : PauliBasis) : ℕ∞ := dqW (C.H W) (C.H' W)

/-- `d_q = min(d_{q,X}, d_{q,Z})`, the distance of `C`. -/
noncomputable def dq : ℕ∞ := dqCSS C.HX C.HZ

/-- `η_q = min(η_X, η_Z)`. -/
noncomputable def ηq : ℝ := min C.ηX C.ηZ

/-- `κ = min(κ_X, κ_Z)`. -/
noncomputable def κ : ℝ := min C.κX C.κZ

/-- The number of rows sampled by the tester `L_W` of Lemma 2.3 (second part):
`N_W = ⌈(κ_W/ρ) log(1/ε)/(1 − ε)⌉`. `L_W` rejects `x` with probability
`rowTesterRejProb (C.H W) (C.N W) x`. -/
noncomputable def N (W : PauliBasis) : ℕ := amplifiedSamples (C.κW W) C.ρ C.ε

/-- Notation 3.4 with the register `T` in `|0⟩`: `W''_{f,W} = S_W^† D_W^† (Z_{f̃})_T D_W S_W`
with `f̃(x) = f(K E_W x)`. On `T = |0⟩` it acts on `M` qubits as
`S_W^† (∑_w (-1)^{f(K E_W D_W(w))} |w⟩⟨w|) S_W`. -/
noncomputable def obsWDoublePrime (W : PauliBasis) (f : F2Vec C.B → ZMod 2) :
    Matrix (F2Vec C.M) (F2Vec C.M) ℂ :=
  (basisChange C.M W)ᴴ * phaseOp (fun w => f (C.K W *ᵥ (C.E W *ᵥ C.D W w))) *
    basisChange C.M W

end CodeSetup

end QIPCPQMA


