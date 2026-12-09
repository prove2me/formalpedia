-- Prove2me | Definitions.hex_38.hex_ce.Def_DupuisDecoupling_Coding_Codes
-- name    : DupuisDecoupling_Coding_Codes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:19.2517+00:00
-- url     : https://prove2.me/theorems/38cec141-5727-5790-8666-c6c1e4345f4a
-- title:
--   Composition and tensor powers of channels, $(n,R)$-codes and achievable rates (Def. 2.16-2.17), rate-limited entanglement-assisted achievability (p. 51)
-- statement:
--   - An $(n,R)$-code for $\mathcal N^{A'\to C}$: an encoder $\mathcal E^{M\to A'^n}$ and a decoder $\mathcal D^{C^n\to M}$, $M$ of dimension $2^{nR}$ (Definition 2.16). $R$ is **achievable** if there are $(n,R)$-codes with $\lim_n\|\mathcal D_n\circ\mathcal N^{\otimes n}\circ\mathcal E_n-\mathbb I^M\|_\diamond=0$ (Definition 2.17).
--   - p. 51: $(Q,E)$ is **achievable** (rate-limited entanglement assistance) if there are encoders $\mathcal E_n^{M_n\tilde A_n\to A'^n}$ and decoders $\mathcal D_n^{C^nB_n\to M_n}$ with $|M_n|=|R_n|=2^{nQ}$, $|\tilde A_n|=|B_n|=2^{nE}$ and
--   $$\lim_{n\to\infty}\big\|(\mathcal D_n\circ\mathcal N^{\otimes n}\circ\mathcal E_n)(\Phi^{R_nM_n}\otimes\Phi^{\tilde A_nB_n})-\Phi^{R_nM_n}\big\|_1=0;$$
--   $Q$ is achievable for entanglement-assisted transmission if $(Q,E)$ is achievable for some $E\ge0$.
--
--   **Formalization Note** Channels are the published `WildeQIT.QChannel` Kraus families; composition has Kraus operators $M_jK_i$ and $\mathcal N^{\otimes n}$ the products $K_{i_1}\otimes\dots\otimes K_{i_n}$ on $A'^n$ (`Fin n → a'`). Encoders and decoders are channels (CPTP); see the `reading` in theorems 2.5 and 3.15. The dimension $2^{nR}$ is $\lfloor2^{nR}\rfloor$ (`codeDim`). The diamond norm is the published `WildeQIT.diamondNorm` (unhalved), the trace norm the published `WildeQIT.traceNorm` (unhalved). $\Phi$ is the maximally entangled state in canonical bases.
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Definitions 2.16-2.17, p. 23, and §3.4, p. 51

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_93.hex_a5.Def_WildeQIT_diamondNorm
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_73.hex_e7.Def_DupuisDecoupling_Coding_Basic

/-!
Dupuis, *The decoupling approach to quantum information theory*, arXiv:1004.1641v1,
§2.5.2, Definitions 2.16-2.17, p. 23 (PDF 35), and §3.4, p. 51 (PDF 63).

* Definition 2.16: "An (n, R)-code for a quantum channel N^{A′→C} is an encoding superoperator
  E^{M→A′ⁿ} and a decoding superoperator D^{Cⁿ→M}, where M is a 2^{nR}-dimensional quantum
  system."
* Definition 2.17: "A rate R is said to be achievable for a channel N^{A′→C} if there exists a
  sequence of (n, R)-codes (E_n, D_n) such that lim_{n→∞} ‖(D_n ∘ N^{⊗n} ∘ E_n) − 𝕀^M‖_⋄ = 0."
* p. 51: "We will say that a pair (Q, E) is achievable if there exists a sequence of codes of
  length n, with encoders E_n^{M_nÃ_n→A′ⁿ} and decoders D_n^{CⁿB_n→M_n}, with
  |M_n| = |R_n| = 2^{nQ}, |Ã_n| = |B_n| = 2^{nE}, such that
  lim_{n→∞} ‖(D_n ∘ N^{⊗n} ∘ E_n)(Φ^{R_nM_n} ⊗ Φ^{Ã_nB_n}) − Φ^{R_nM_n}‖₁ = 0.
  A rate Q is achievable for entanglement-assisted transmission if there exists an E ⩾ 0 such
  that (Q, E) is achievable".

**Formalization Note.**
* Channels are the published Kraus families `WildeQIT.QChannel` (CPTP maps); `N^{⊗n}` has the
  Kraus operators `K_{i₁} ⊗ ⋯ ⊗ K_{iₙ}` on `A′ⁿ` (indexed by `Fin n → a'`).
* Encoders and decoders of codes are channels (CPTP). The thesis's proof of Theorem 3.15 builds an
  isometric encoder and a CPTP decoder (pp. 52-53); with merely trace-non-increasing decoders the
  criterion would admit post-selection (the erasure channel with erasure probability `p > 1/2`
  followed by the CP map `Y ↦ (1 − p)⁻¹ P Y P` is exactly the identity). Achievability with
  CPTP codes implies achievability with CP codes.
* Dimensions: `2^{nR}` is not an integer in general; the code dimension is `⌊2^{nR}⌋`
  (`codeDim n R`), which is `⩾ 1` for `R ⩾ 0` and has the same exponential rate.
* The diamond norm is the published `WildeQIT.diamondNorm` (supremum over all reference
  dimensions of the unhalved trace norm); for a difference of channels it equals the thesis's
  Definition 2.3 (maximum over states on `A ⊗ A′`, `A′ ≅ A`, of the unhalved trace norm).
* `|Φ⟩^{RM}` and `|Φ⟩^{ÃB}` are the maximally entangled vectors in canonical bases.
-/

open Matrix Filter Topology
open scoped Kronecker

namespace DupuisDecoupling.Coding

/-- The identity channel `𝕀^M` (one Kraus operator, the identity). -/
def idCh (m : Type) [Fintype m] [DecidableEq m] : WildeQIT.QChannel m m where
  ι := Unit
  K := fun _ => 1
  complete := by simp

/-- The composition `M ∘ N` of channels `N : A → B` and `M : B → C`, Kraus operators `M_j K_i`. -/
def compCh {a b c : Type} [Fintype a] [Fintype b] [Fintype c] [DecidableEq a]
    [DecidableEq b] (M : WildeQIT.QChannel b c) (N : WildeQIT.QChannel a b) :
    WildeQIT.QChannel a c where
  ι := N.ι × M.ι
  K := fun p => M.K p.2 * N.K p.1
  complete := by
    rw [Fintype.sum_prod_type]
    have h : ∀ i, ∑ j, (M.K j * N.K i)ᴴ * (M.K j * N.K i) = (N.K i)ᴴ * N.K i := by
      intro i
      have : ∀ j, (M.K j * N.K i)ᴴ * (M.K j * N.K i) =
          (N.K i)ᴴ * ((M.K j)ᴴ * M.K j) * N.K i := by
        intro j
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [Finset.sum_congr rfl (fun j _ => this j), ← Matrix.sum_mul, ← Matrix.mul_sum,
        M.complete, Matrix.mul_one]
    simp_rw [h]
    exact N.complete

/-- The tensor-power channel `N^{⊗n}` on `A′ⁿ` (indexed by `Fin n → a`), with Kraus operators
`K_f = K_{f 1} ⊗ ⋯ ⊗ K_{f n}`, entries `∏_k K_{f k}(y_k, x_k)`. -/
def tpowCh {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] (N : WildeQIT.QChannel a b)
    (n : ℕ) : WildeQIT.QChannel (Fin n → a) (Fin n → b) where
  ι := Fin n → N.ι
  K f := Matrix.of fun y x => ∏ k, N.K (f k) (y k) (x k)
  complete := by
    ext x x'
    have h : ∀ k, ∑ iy : N.ι × b, star (N.K iy.1 iy.2 (x k)) * N.K iy.1 iy.2 (x' k)
        = (1 : Matrix a a ℂ) (x k) (x' k) := by
      intro k
      rw [← N.complete, Fintype.sum_prod_type, Matrix.sum_apply]
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hone : (1 : Matrix (Fin n → a) (Fin n → a) ℂ) x x' =
        ∏ k, (1 : Matrix a a ℂ) (x k) (x' k) := by
      by_cases hx : x = x'
      · subst hx; simp
      · obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
        rw [Matrix.one_apply_ne hx]
        exact (Finset.prod_eq_zero (Finset.mem_univ k)
          (show (1 : Matrix a a ℂ) (x k) (x' k) = 0 from Matrix.one_apply_ne hk)).symm
    rw [hone]
    simp_rw [← h]
    rw [Finset.prod_univ_sum, Matrix.sum_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]
    rw [Fintype.piFinset_univ, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm _ _ ?_
    intro cj
    simp [Finset.prod_mul_distrib, Equiv.arrowProdEquivProdArrow]

/-- The dimension `⌊2^{nR}⌋` of the `2^{nR}`-dimensional systems of a code of length `n` and rate
`R`. -/
noncomputable def codeDim (n : ℕ) (R : ℝ) : ℕ :=
  ⌊(2 : ℝ) ^ ((n : ℝ) * R)⌋₊

/-- Definitions 2.16-2.17: the rate `R` is achievable for the channel `N^{A′→C}`: there are
`(n, R)`-codes, encoders `E_n : M → A′ⁿ` and decoders `D_n : Cⁿ → M` with `|M| = ⌊2^{nR}⌋`,
such that `‖D_n ∘ N^{⊗n} ∘ E_n − 𝕀^M‖_⋄ → 0`. -/
def IsAchievableRate {a' c : Type} [Fintype a'] [DecidableEq a'] [Fintype c] [DecidableEq c]
    (N : WildeQIT.QChannel a' c) (R : ℝ) : Prop :=
  ∃ (E : ∀ n : ℕ, WildeQIT.QChannel (Fin (codeDim n R)) (Fin n → a'))
    (D : ∀ n : ℕ, WildeQIT.QChannel (Fin n → c) (Fin (codeDim n R))),
    Tendsto (fun n => WildeQIT.diamondNorm (compCh (D n) (compCh (tpowCh N n) (E n)))
      (idCh (Fin (codeDim n R)))) atTop (𝓝 0)

/-- The output `(D ∘ N^{⊗n} ∘ E)(Φ^{RM} ⊗ Φ^{ÃB})` on `R ⊗ M` of an entanglement-assisted code
(p. 51): the encoder acts on `MÃ`, the channel on `A′ⁿ`, the decoder on `CⁿB`; the reference `R`
is untouched. Index order `R × ((M × Ã) × B)`, with `|R| = |M| = mq`, `|Ã| = |B| = me`. -/
noncomputable def eaOutput {a' c : Type} [Fintype a'] [DecidableEq a'] [Fintype c]
    [DecidableEq c] {mq me : ℕ} (N : WildeQIT.QChannel a' c) (n : ℕ)
    (Enc : WildeQIT.QChannel (Fin mq × Fin me) (Fin n → a'))
    (Dec : WildeQIT.QChannel ((Fin n → c) × Fin me) (Fin mq)) :
    Matrix (Fin mq × Fin mq) (Fin mq × Fin mq) ℂ :=
  let v : Fin mq × ((Fin mq × Fin me) × Fin me) → ℂ :=
    fun p => maxEntVec (Equiv.refl (Fin mq)) (p.1, p.2.1.1) *
      maxEntVec (Equiv.refl (Fin me)) (p.2.1.2, p.2.2)
  onSecond Dec.apply
    (onSecond (onFirst (tpowCh N n).apply) (onSecond (onFirst Enc.apply) (ketbra v)))

/-- p. 51: the rate pair `(Q, E)` is achievable for quantum transmission with rate-limited
entanglement assistance through `N`: there are codes of every length `n` (encoders
`E_n : M_nÃ_n → A′ⁿ`, decoders `D_n : CⁿB_n → M_n`, `|M_n| = |R_n| = ⌊2^{nQ}⌋`,
`|Ã_n| = |B_n| = ⌊2^{nE}⌋`) with `‖(D_n ∘ N^{⊗n} ∘ E_n)(Φ^{R_nM_n} ⊗ Φ^{Ã_nB_n}) − Φ^{R_nM_n}‖₁ → 0`. -/
def IsAchievablePair {a' c : Type} [Fintype a'] [DecidableEq a'] [Fintype c] [DecidableEq c]
    (N : WildeQIT.QChannel a' c) (Q E : ℝ) : Prop :=
  ∃ (Enc : ∀ n : ℕ, WildeQIT.QChannel (Fin (codeDim n Q) × Fin (codeDim n E)) (Fin n → a'))
    (Dec : ∀ n : ℕ, WildeQIT.QChannel ((Fin n → c) × Fin (codeDim n E)) (Fin (codeDim n Q))),
    Tendsto (fun n => WildeQIT.traceNorm (eaOutput N n (Enc n) (Dec n) -
      ketbra (maxEntVec (Equiv.refl (Fin (codeDim n Q)))))) atTop (𝓝 0)

/-- p. 51: a rate `Q` is achievable for entanglement-assisted transmission through `N` if there
is an `E ⩾ 0` such that `(Q, E)` is achievable. -/
def IsAchievableEARate {a' c : Type} [Fintype a'] [DecidableEq a'] [Fintype c] [DecidableEq c]
    (N : WildeQIT.QChannel a' c) (Q : ℝ) : Prop :=
  ∃ E : ℝ, 0 ≤ E ∧ IsAchievablePair N Q E

end DupuisDecoupling.Coding


