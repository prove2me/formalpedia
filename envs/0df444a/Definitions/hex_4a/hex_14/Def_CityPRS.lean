-- Prove2me | Definitions.hex_4a.hex_14.Def_CityPRS
-- name    : CityPRS
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-07T20:19:47.135861+00:00
-- url     : https://prove2.me/theorems/4a14ee0a-3be1-5cd0-8ce1-a8ac6055323c
-- title:
--   Pseudorandom quantum states, one-way state generators and one-time signatures with quantum public keys
-- statement:
--   Finite-dimensional model of **pseudorandom quantum states (PRS)**, **one-way state generators (OWSG)** and **one-time signatures with quantum public keys**. One copy lives on $\mathbb{C}^d$, $t$ copies on $(\mathbb{C}^d)^{\otimes t}$.
--
--   - **State generator.** Keys $k$ are uniform in a finite set $K$ and are mapped to pure states $\varphi_k$.
--   - **Ideal $t$-copy state.** $\mathrm{haar}_t=\Pi_{\mathrm{sym}}/\binom{d+t-1}{t}$ with $\Pi_{\mathrm{sym}}=\frac1{t!}\sum_{\sigma\in S_t}P_\sigma$. This is the standard closed form of the Haar moment $\mathbb{E}_\psi|\psi\rangle\langle\psi|^{\otimes t}$, used here as the definition.
--   - **PRS advantage** of an effect $E$ (Ji–Liu–Song, CRYPTO 2018): $|\mathbb{E}_k\langle\varphi_k^{\otimes t}|E|\varphi_k^{\otimes t}\rangle-\operatorname{tr}(E\,\mathrm{haar}_t)|$.
--   - **OWSG advantage** of a POVM inverter $M$ (Morimae–Yamakawa, CRYPTO 2022): $\mathbb{E}_k\sum_{k'}\langle\varphi_k^{\otimes t}|M_{k'}|\varphi_k^{\otimes t}\rangle|\langle\varphi_{k'}|\varphi_k\rangle|^2$.
--   - **Lamport-style one-time signatures** for one-bit messages:
--     - The public key is $\varphi_{k_0}^{\otimes T}\otimes\varphi_{k_1}^{\otimes T}$ and the signature of $b$ is $k_b$.
--     - A forger applies an instrument (whose outcome is the message it asks to have signed), then a POVM depending on the signature; the outcome is its forgery on the other message.
--     - A forgery $\sigma$ is accepted by projecting a fresh copy of the public-key state onto $\varphi_\sigma$.
--   - **Fixed reductions:** `invTest` runs the inverter and tests one extra copy. `otsInv` embeds the challenge in a random public-key slot, answers the forger's query if it asks for the other slot, and outputs the forgery.
-- source:
--   Ji–Liu–Song, Pseudorandom Quantum States, CRYPTO 2018, https://arxiv.org/abs/1711.00385 (PRS); Morimae–Yamakawa, Quantum Commitments and Signatures without One-Way Functions, CRYPTO 2022, https://arxiv.org/abs/2112.06369 (OWSG, OTS with quantum public keys); Harrow, The Church of the Symmetric Subspace, https://arxiv.org/abs/1308.6595 (Haar moment)

import Mathlib

/-!
# Pseudorandom states, one-way state generators and one-time signatures

Finite-dimensional model. One copy of a state lives on `Fin d` (`d` = output dimension,
`d = 2^m` for `m` qubits); `t` copies live on `Fin t → Fin d` (the tensor power
`(ℂ^d)^{⊗t}`). Vectors are functions to `ℂ`, operators are matrices.

* A **state generator** `G` with key space `K` maps each key `k` to a pure state `φ_k` on
  `Fin d`; keys are uniform over the finite type `K`.
* **Ideal world.** `haar t d = Π_sym / dim Sym^t(ℂ^d)`, the normalised projector onto the
  symmetric subspace, where `Π_sym = (1/t!) ∑_σ P_σ`. This is the standard closed form of the
  `t`-copy Haar moment `𝔼_{ψ∼Haar} |ψ⟩⟨ψ|^{⊗t}` (e.g. Harrow, *The church of the symmetric
  subspace*, arXiv:1308.6595); it is used here as the definition of the ideal `t`-copy state.
* **PRS security** (Ji–Liu–Song, CRYPTO 2018): a distinguisher is an effect `E` on `t` copies;
  `prsAdv G t E = |𝔼_k ⟨φ_k^{⊗t}|E|φ_k^{⊗t}⟩ − tr(E · haar t d)|`.
* **OWSG security** (Morimae–Yamakawa, CRYPTO 2022, pure-state version): an inverter is a POVM
  `M` on `t` copies with outcomes in `K`; it wins when a fresh copy of `φ_k` passes the
  projective test onto `φ_{k'}` for its output `k'`:
  `owsgAdv G t M = 𝔼_k ∑_{k'} ⟨φ_k^{⊗t}|M_{k'}|φ_k^{⊗t}⟩ · |⟨φ_{k'}|φ_k⟩|²`.
* **One-time signatures with quantum public keys** for one-bit messages (Morimae–Yamakawa,
  CRYPTO 2022, Lamport-style from an OWSG): secret key `(k₀, k₁)`, public key
  `φ_{k₀}^{⊗T} ⊗ φ_{k₁}^{⊗T}`, signature of `b` is `k_b`; a signature `σ` on `b` is accepted by
  projecting a fresh copy of `φ_{k_b}` onto `φ_σ`. A forger applies an instrument (Kraus
  operators `Kr b j`, outcome `b` = the message it asks to have signed) to the public key, then
  measures a POVM `N b k_b` (depending on the received signature) whose outcome `σ` is its
  forgery on `!b`.

Fixed reductions:
* `invTest G M`: run the inverter `M` on `t` copies, then test copy `t + 1` against the output
  (an effect on `t + 1` copies).
* `otsInv G F`: the inverter that, on `T` copies of `φ_k`, samples `k̃` and a bit `β`, builds
  the public key with `φ_{k̃}^{⊗T}` in slot `β` and the challenge in slot `!β`, runs the forger,
  answers its query with `k̃` if it asks for `β` and otherwise outputs `default`, and outputs the
  forgery.
-/

namespace CityPRS

open scoped BigOperators Matrix ComplexOrder

/-- Inner product `⟨u|v⟩ = ∑ᵢ conj(uᵢ) vᵢ`. -/
def ip {ι : Type*} [Fintype ι] (u v : ι → ℂ) : ℂ := ∑ i, star (u i) * v i

/-- `u` is a unit vector (a pure state). -/
def IsUnitVec {ι : Type*} [Fintype ι] (u : ι → ℂ) : Prop := ip u u = 1

/-- An effect: `0 ≤ E ≤ 1`. -/
def IsEffect {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℂ) : Prop :=
  E.PosSemidef ∧ (1 - E).PosSemidef

/-- A POVM with outcomes in `O`. -/
def IsPOVM {ι O : Type*} [Fintype ι] [DecidableEq ι] [Fintype O] (M : O → Matrix ι ι ℂ) :
    Prop :=
  (∀ o, (M o).PosSemidef) ∧ ∑ o, M o = 1

/-- Uniform average over a finite type. -/
noncomputable def avg {K : Type*} [Fintype K] (f : K → ℂ) : ℂ :=
  ((Fintype.card K : ℂ))⁻¹ * ∑ k, f k

/-- Uniform average of a real-valued function over a finite type. -/
noncomputable def avgR {K : Type*} [Fintype K] (f : K → ℝ) : ℝ :=
  ((Fintype.card K : ℝ))⁻¹ * ∑ k, f k

/-! ## Copies and the ideal (Haar) state -/

/-- `t` copies `|φ⟩^{⊗t}` of a state on `Fin d`. -/
def tens {d t : ℕ} (φ : Fin d → ℂ) : (Fin t → Fin d) → ℂ := fun x => ∏ i, φ (x i)

/-- The permutation operator `P_σ |x₀ … x_{t−1}⟩ = |x_{σ⁻¹(0)} … x_{σ⁻¹(t−1)}⟩`. -/
def permOp (t d : ℕ) (σ : Equiv.Perm (Fin t)) : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ :=
  fun x y => if x = y ∘ σ then 1 else 0

/-- The projector onto the symmetric subspace, `Π_sym = (1/t!) ∑_σ P_σ`. -/
noncomputable def symProj (t d : ℕ) : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ :=
  ((t.factorial : ℂ))⁻¹ • ∑ σ : Equiv.Perm (Fin t), permOp t d σ

/-- The ideal `t`-copy state `Π_sym / dim Sym^t(ℂ^d)`, with `dim Sym^t(ℂ^d) = C(d+t−1, t)`:
the `t`-copy moment of a Haar-random state on `ℂ^d`. -/
noncomputable def haar (t d : ℕ) : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ :=
  (((d + t - 1).choose t : ℂ))⁻¹ • symProj t d

/-! ## State generators: PRS and OWSG -/

/-- A pure-state generator: key `k ↦ φ k`, a state on `Fin d`. -/
structure StateGen (K : Type) (d : ℕ) where
  φ : K → Fin d → ℂ

/-- Every generated state is a unit vector. -/
def StateGen.IsValid {K : Type} {d : ℕ} (G : StateGen K d) : Prop := ∀ k, IsUnitVec (G.φ k)

/-- PRS advantage of a `t`-copy distinguisher `E`:
`|𝔼_k ⟨φ_k^{⊗t}|E|φ_k^{⊗t}⟩ − tr(E · haar t d)|`. -/
noncomputable def prsAdv {K : Type} [Fintype K] {d : ℕ} (G : StateGen K d) (t : ℕ)
    (E : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) : ℝ :=
  ‖avg (fun k => ip (tens (G.φ k)) (E *ᵥ tens (G.φ k))) - (E * haar t d).trace‖

/-- OWSG advantage of a `t`-copy inverter `M` (a POVM with outcomes in `K`): the probability
that a fresh copy of `φ_k` passes the projective test onto `φ_{k'}` for its output `k'`. -/
noncomputable def owsgAdv {K : Type} [Fintype K] {d : ℕ} (G : StateGen K d) (t : ℕ)
    (M : K → Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) : ℝ :=
  avgR (fun k => ∑ k', (ip (tens (G.φ k)) (M k' *ᵥ tens (G.φ k))).re *
    Complex.normSq (ip (G.φ k') (G.φ k)))

/-- Fixed reduction (PRS ⇒ OWSG): run `M` on the first `t` copies and test copy `t + 1`
against the output, `∑_{k'} M_{k'} ⊗ |φ_{k'}⟩⟨φ_{k'}|`. -/
noncomputable def invTest {K : Type} [Fintype K] {d t : ℕ} (G : StateGen K d)
    (M : K → Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) :
    Matrix (Fin (t + 1) → Fin d) (Fin (t + 1) → Fin d) ℂ :=
  fun x y => ∑ k', M k' (Fin.init x) (Fin.init y) *
    (G.φ k' (x (Fin.last t)) * star (G.φ k' (y (Fin.last t))))

/-- `1^{⊗t} ⊗ P` on `t + 1` copies (`P` acts on the last copy). -/
def onLast {d t : ℕ} (P : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (t + 1) → Fin d) (Fin (t + 1) → Fin d) ℂ :=
  fun x y => (if Fin.init x = Fin.init y then 1 else 0) * P (x (Fin.last t)) (y (Fin.last t))

/-! ## One-time signatures with quantum public keys -/

/-- Index type of the public key: `T` copies for key slot `0` and `T` copies for slot `1`. -/
abbrev PK (T d : ℕ) := (Fin T → Fin d) × (Fin T → Fin d)

/-- The public key `φ_{k₀}^{⊗T} ⊗ φ_{k₁}^{⊗T}`. -/
def pkVec {K : Type} {d : ℕ} (G : StateGen K d) (T : ℕ) (k₀ k₁ : K) : PK T d → ℂ :=
  fun x => tens (G.φ k₀) x.1 * tens (G.φ k₁) x.2

/-- A one-time forger: internal register `Sx`; instrument with Kraus operators `Kr b j`
(outcome `b`: the message it asks to have signed); then, given the signature `k_b`, a POVM
`N b k_b` on `Sx` whose outcome is its forged signature on `!b`. -/
structure OTSForger (K : Type) (d T : ℕ) where
  Sx : Type
  J : Type
  [fintypeSx : Fintype Sx]
  [decEqSx : DecidableEq Sx]
  [fintypeJ : Fintype J]
  Kr : Bool → J → Matrix Sx (PK T d) ℂ
  N : Bool → K → K → Matrix Sx Sx ℂ

attribute [instance] OTSForger.fintypeSx OTSForger.decEqSx OTSForger.fintypeJ

/-- The instrument is trace preserving and each `N b k` is a POVM. -/
def OTSForger.IsValid {K : Type} [Fintype K] {d T : ℕ} (F : OTSForger K d T) : Prop :=
  (∑ b, ∑ j, (F.Kr b j)ᴴ * F.Kr b j = 1) ∧ ∀ b k, IsPOVM (F.N b k)

/-- The key in slot `b`. -/
def slot {K : Type} (k₀ k₁ : K) (b : Bool) : K := if b then k₁ else k₀

/-- One-time forgery probability: `𝔼_{k₀,k₁} ∑_{b,j,σ} ⟨Kr pk|N_{b,k_b,σ}|Kr pk⟩ ·
|⟨φ_σ|φ_{k_{!b}}⟩|²`. -/
noncomputable def otsAdv {K : Type} [Fintype K] {d T : ℕ} (G : StateGen K d)
    (F : OTSForger K d T) : ℝ :=
  avgR (fun kk : K × K => ∑ b, ∑ j, ∑ σ,
    (ip (F.Kr b j *ᵥ pkVec G T kk.1 kk.2)
      (F.N b (slot kk.1 kk.2 b) σ *ᵥ (F.Kr b j *ᵥ pkVec G T kk.1 kk.2))).re *
    Complex.normSq (ip (G.φ σ) (G.φ (slot kk.1 kk.2 (!b)))))

/-- The isometry that places `φ_{k̃}^{⊗T}` in slot `β` of the public key and its input in slot
`!β`. -/
def embed {K : Type} {d : ℕ} (G : StateGen K d) (T : ℕ) (kt : K) (β : Bool) :
    Matrix (PK T d) (Fin T → Fin d) ℂ :=
  fun x y => if β then (if x.1 = y then 1 else 0) * tens (G.φ kt) x.2
    else tens (G.φ kt) x.1 * (if x.2 = y then 1 else 0)

/-- Fixed reduction (OWSG ⇒ one-time signatures): the `T`-copy inverter built from a forger.
Outcome `k'` collects the runs (averaged over `k̃, β`) in which the forger asks for `β`, is
answered with `k̃`, and forges `k'`; when the forger asks for `!β` the inverter outputs
`default`. -/
noncomputable def otsInv {K : Type} [Fintype K] [DecidableEq K] [Inhabited K] {d T : ℕ}
    (G : StateGen K d) (F : OTSForger K d T) (k' : K) :
    Matrix (Fin T → Fin d) (Fin T → Fin d) ℂ :=
  ((2 * Fintype.card K : ℂ))⁻¹ • ∑ kt : K, ∑ β : Bool, ∑ j : F.J,
    ((F.Kr β j * embed G T kt β)ᴴ * F.N β kt k' * (F.Kr β j * embed G T kt β) +
      (if k' = default then (F.Kr (!β) j * embed G T kt β)ᴴ * (F.Kr (!β) j * embed G T kt β)
        else 0))

end CityPRS


