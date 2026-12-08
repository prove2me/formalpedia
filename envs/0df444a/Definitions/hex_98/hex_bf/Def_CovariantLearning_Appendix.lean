-- Prove2me | Definitions.hex_98.hex_bf.Def_CovariantLearning_Appendix
-- name    : CovariantLearning_Appendix
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:57:26.995601+00:00
-- url     : https://prove2.me/theorems/98bf357b-af66-52fb-884e-f49a26d7af20
-- title:
--   Estimation matrix E_n and λ_max, Stinespring distance, geometric Rényi divergence, binary entropy, Schur-transform gate counts, Wr_n irreps, support isometry J, reconstruction
-- statement:
--   # Objects of the appendices: estimation matrix, Stinespring distance, geometric Rényi divergence,
--   Schur-transform gate counts, support isometry and reconstruction
--
--   Yoshida, Okigami, Posta, Grinko, arXiv:2609.39280v1, Appendix A (p. 59, Eqs. (339)-(341)),
--   Appendix B (pp. 63-64, Eqs. (363)-(366)), Appendix D (p. 79, Eq. (536); p. 82, Eqs. (574),
--   (576)), Sec. 4.1 (p. 21, Eq. (108)), Sec. 4.3 (Eqs. (116), (119)).
-- source:
--   Yoshida, Okigami, Posta, Grinko, arXiv:2609.39280v1, Appendix A (p. 59), Appendix B (pp. 63-64, Eqs. (363)-(366)), Appendix D (pp. 79, 82), Sec. 4.1 (Eq. (108)), Sec. 4.3 (Eqs. (115)-(116))

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_34.hex_c5.Def_CovariantLearning_Wreath
import Definitions.hex_de.hex_40.Def_CovariantLearning_Circuits

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

noncomputable section

/-!
# Objects of the appendices: estimation matrix, Stinespring distance, geometric Rényi divergence,
Schur-transform gate counts, support isometry and reconstruction

Yoshida, Okigami, Posta, Grinko, arXiv:2609.39280v1, Appendix A (p. 59, Eqs. (339)-(341)),
Appendix B (pp. 63-64, Eqs. (363)-(366)), Appendix D (p. 79, Eq. (536); p. 82, Eqs. (574),
(576)), Sec. 4.1 (p. 21, Eq. (108)), Sec. 4.3 (Eqs. (116), (119)).
-/

namespace CovariantLearning

open MeasureTheory

attribute [local instance] Classical.propDecidable

section Estimation

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- Multipartitions `Y^m_n` (Eq. (363)): for every label `λ` a Young diagram `α^λ` with at most
`m_λ` rows (row lengths `α^λ_1 ≥ ⋯ ≥ α^λ_{m_λ}`, `0`-indexed here), total size `n`. -/
abbrev MultiPart (m : Λ → ℕ) (n : ℕ) :=
  {α : ∀ l : Λ, Fin (m l) → Fin (n + 1) // (∀ l, Antitone (α l)) ∧ ∑ l, ∑ i, (α l i : ℕ) = n}

/-- Row `j` (`0`-indexed) of `α^λ`, `0` beyond `m_λ` rows. -/
def rowVal {m : Λ → ℕ} {n : ℕ} (α : MultiPart m n) (l : Λ) (j : ℕ) : ℕ :=
  if h : j < m l then (α.1 l ⟨j, h⟩ : ℕ) else 0

/-- Adding a box to row `i` of `α^λ` gives a Young diagram (with at most `m_λ` rows). -/
def AddValid {m : Λ → ℕ} {n : ℕ} (α : MultiPart m n) (l : Λ) (i : Fin (m l)) : Prop :=
  (i : ℕ) = 0 ∨ rowVal α l ((i : ℕ) - 1) > rowVal α l i

/-- Row lengths of `α + e^λ_i`. -/
def addBox {m : Λ → ℕ} {n : ℕ} (α : MultiPart m n) (l : Λ) (i : Fin (m l)) : Λ → ℕ → ℕ :=
  fun l' j => rowVal α l' j + if l' = l ∧ j = (i : ℕ) then 1 else 0

/-- `f_λ(x) = √((x + m_λ + 1)/(x + M_λ + 1))` (Eq. (366)). -/
def fEst (ml Ml : ℕ) (x : ℝ) : ℝ := Real.sqrt ((x + ml + 1) / (x + Ml + 1))

/-- The estimation matrix `E_n` (Eq. (365)), indexed by `Y^m_n`:
`(E_n)_{αβ} = d_I⁻² Σ_{λ,µ} Σ_{i,j} δ_{α+e^λ_i, β+e^µ_j} d_λ d_µ f_λ(α^λ_i - i) f_µ(β^µ_j - j)`,
the sum over rows `i ≤ m_λ`, `j ≤ m_µ` (`1`-indexed in the paper) where adding the box is valid. -/
def estMatrix (dim m M : Λ → ℕ) (n : ℕ) : Matrix (MultiPart m n) (MultiPart m n) ℝ :=
  Matrix.of fun α β => (pardI dim m)⁻¹ ^ 2 *
    ∑ l, ∑ l', ∑ i : Fin (m l), ∑ j : Fin (m l'),
      if AddValid α l i ∧ AddValid β l' j ∧ addBox α l i = addBox β l' j then
        (dim l : ℝ) * dim l' * fEst (m l) (M l) ((rowVal α l i : ℝ) - ((i : ℕ) + 1)) *
          fEst (m l') (M l') ((rowVal β l' j : ℝ) - ((j : ℕ) + 1))
      else 0

/-- Largest eigenvalue of a real symmetric matrix, as the maximum of its Rayleigh quotient. -/
def lamMax {α : Type*} [Fintype α] (A : Matrix α α ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : α → ℝ, ∑ i, x i ^ 2 = 1 ∧ r = x ⬝ᵥ (A *ᵥ x)}

end Estimation

section Channels

variable {G : Type*} [Group G]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The Stinespring distance (Eq. (536)):
`d_Stin([W], [W′]) = inf_{V ∈ U_G(E)} ‖W - (V ⊗ 1_O) W′‖_∞`, `E = I ⊗ Ō` with `U₁ ⊗ Ū₂`. -/
def dStin (f₁ : G → Matrix ι ι ℂ) (f₂ : G → Matrix κ κ ℂ)
    (W W' : Matrix ((ι × κ) × κ) ι ℂ) : ℝ :=
  sInf {r : ℝ | ∃ V ∈ UG (envRep f₁ f₂),
    r = opNorm (W - ((V : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) * W')}

/-- Geometric Rényi divergence of order 2 between channels (Eq. (574)):
`D̂₂(Λ‖Λ⋆) = log ‖Tr_out(J_Λ J_⋆⁻¹ J_Λ)‖_∞`. -/
def geoRenyi2 (Λ Λs : LMap ι κ) : ℝ :=
  Real.log (opNorm (ptrace2 (choi Λ * (choi Λs)⁻¹ * choi Λ)))

/-- Binary entropy with natural logarithms `h₂(η) = -η log η - (1-η) log(1-η)` (Lemma 29). -/
def binEnt (η : ℝ) : ℝ := -η * Real.log η - (1 - η) * Real.log (1 - η)

end Channels

section SchurGates

variable {G : Type*} [Group G]

/-- Concatenation of bit blocks into a configuration of `Fin N` wires (zero-padded). -/
def blocksCfg (N : ℕ) (blocks : List (List (Fin 2))) : Fin N → Fin 2 :=
  fun w => (blocks.flatten).getD w 0

/-- Bits of a function `Fin b → Fin 2` as a list. -/
def bitsList {b : ℕ} (x : Fin b → Fin 2) : List (Fin 2) := List.ofFn x

/-- The local isotypic decomposition `X → ⊕_λ R_λ ⊗ M̃`, `M̃ = ℂ^{m_max}` (Eqs. (340)-(341)) of a
decomposition `T`, as an isometry into label, irrep-basis and multiplicity registers. -/
def localSchurIso {d : ℕ} {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (dim mult : Λ → ℕ)
    (T : Matrix (IsoIdx Λ dim mult) (Fin d) ℂ) (mmax : ℕ) :
    Matrix (Σ l : Λ, Fin (dim l) × Fin mmax) (Fin d) ℂ :=
  Matrix.of fun p x => if h : (p.2.2 : ℕ) < mult p.1 then T ⟨p.1, (p.2.1, ⟨p.2.2, h⟩)⟩ x else 0

/-- `N^{(G↷X)}_Sch(ξ)` (Thm. 8, Eq. (130); `N^{(G)}_Sch(δ)` of Appendix A, Eq. (341)): the least
gate count of a circuit over `gs` on `N` wires that maps the encoded input `|x⟩` (binary, first
`⌈log₂ d⌉` wires, others `|0⟩`) within operator-norm error `ξ` to the encoded output of
`localSchurIso` (label encoded by `encL` on `bL` wires, irrep basis vector by `encR` on `bR`
wires, multiplicity index in binary on `⌈log₂ m_max⌉` wires, then zeros); `⊤` if there is none. -/
def NSch (gs : Set Gate) {d : ℕ} {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (dim mult : Λ → ℕ)
    (T : Matrix (IsoIdx Λ dim mult) (Fin d) ℂ) {bL bR : ℕ} (encL : Λ → (Fin bL → Fin 2))
    (encR : ∀ l, Fin (dim l) → (Fin bR → Fin 2)) (ξ : ℝ) : ℕ∞ :=
  let mmax := Finset.univ.sup mult
  ⨅ (N : ℕ) (c : List (GateApp (Fin N)))
    (_ : OverGates gs c ∧
      opNorm (circU c * encMat (fun x : Fin d => blocksCfg N [bitsList (binEnc d x)]) -
        encMat (fun p : Σ l : Λ, Fin (dim l) × Fin mmax =>
          blocksCfg N [bitsList (encL p.1), bitsList (encR p.1 p.2.1),
            bitsList (binEnc mmax p.2.2)]) * localSchurIso dim mult T mmax) ≤ ξ),
    (c.length : ℕ∞)

/-- Irreducible pairwise inequivalent unitary representations `η_ξ` of `Wr_n` (no completeness;
used for compact `G`). -/
def IsWrIrreps {n : ℕ} {Ξ : Type*} [Fintype Ξ] (dims : Ξ → ℕ)
    (η : ∀ ξ, Wr G n → Matrix (Fin (dims ξ)) (Fin (dims ξ)) ℂ) : Prop :=
  (∀ ξ, η ξ wrOne = 1 ∧ (∀ v w, η ξ (wrMul v w) = η ξ v * η ξ w) ∧
      (∀ w, η ξ w ∈ unitary (Matrix (Fin (dims ξ)) (Fin (dims ξ)) ℂ)) ∧ 0 < dims ξ ∧
      ∀ X, (∀ w, X * η ξ w = η ξ w * X) → ∃ c : ℂ, X = c • 1) ∧
    (∀ ξ ξ', ξ ≠ ξ' → ∀ T : Matrix (Fin (dims ξ')) (Fin (dims ξ)) ℂ,
      (∀ w, T * η ξ w = η ξ' w * T) → T = 0)

end SchurGates

section Reconstruction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The compressed index `⊕_λ M̄_λ ⊗ M_λ` (dimension `D_st = Σ_λ m_λ²`). -/
abbrev KIdx (Λ : Type*) (mult : Λ → ℕ) := Σ l : Λ, Fin (mult l) × Fin (mult l)

/-- The support isometry `J : ⊕_λ M̄_λ ⊗ M_λ → E ⊗ H` (Eq. (108)),
`J(⊕_λ |A_λ⟩⟩) = ⊕_λ |1_{d_λ}⟩⟩/√d_λ ⊗ |A_λ⟩⟩`, written in the computational bases through the
decomposition `T` of `H` and its conjugate `T̄` on `E ≃ H̄`. -/
def supportIso (dim mult : Λ → ℕ) (T : Matrix (IsoIdx Λ dim mult) ι ℂ) :
    Matrix (ι × ι) (KIdx Λ mult) ℂ :=
  Matrix.of fun p a => ∑ r : Fin (dim a.1),
    ((Real.sqrt (dim a.1))⁻¹ : ℂ) * T ⟨a.1, (r, a.2.1)⟩ p.1 * star (T ⟨a.1, (r, a.2.2)⟩ p.2)

/-- The reconstruction `ρ̂ = Tr_E[J|u⟩⟨u|J†] = ⊕_λ 1_{R_λ}/d_λ ⊗ A_λ A_λ†` (Eqs. (108), (116)) of
the unit vector `u = ⊕_λ |A_λ⟩⟩`. -/
def reconstruct (dim mult : Λ → ℕ) (T : Matrix (IsoIdx Λ dim mult) ι ℂ) (u : KIdx Λ mult → ℂ) :
    Matrix ι ι ℂ :=
  ptrace1 (supportIso dim mult T * outer u u * (supportIso dim mult T)ᴴ)

/-- The encoded purified ensemble of step 1 of Theorem 7's protocol (Eq. (115)):
`∫_{Pur_G(ρ)} (J†|Ψ⟩⟨Ψ|J)^{⊗n} dΨ`, the invariant purification `Ψ = (V̄ ⊗ 1)|√ρ⟩⟩` being Haar
random (`V ∈ U_G(H)`), as an operator on `(ℂ^{D_st})^{⊗n}`. -/
def encodedEnsemble {G : Type*} [Group G] (f : G → Matrix ι ι ℂ) (dim mult : Λ → ℕ)
    (T : Matrix (IsoIdx Λ dim mult) ι ℂ) (n : ℕ) (ρ : Matrix ι ι ℂ) :
    Matrix (Fin n → KIdx Λ mult) (Fin n → KIdx Λ mult) ℂ :=
  matIntegral (haarOn (UG f)) fun V =>
    let ψ := (supportIso dim mult T)ᴴ *ᵥ
      ((mconj (V : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ canonPur ρ)
    outer (tpowVec n ψ) (tpowVec n ψ)

end Reconstruction

end CovariantLearning


