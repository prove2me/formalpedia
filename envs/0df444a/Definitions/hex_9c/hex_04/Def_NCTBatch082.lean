-- Prove2me | Definitions.hex_9c.hex_04.Def_NCTBatch082
-- name    : NCTBatch082
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:23:12.102964+00:00
-- url     : https://prove2.me/theorems/9c04f347-ce3e-5534-b7ba-c24c5c2ccb1b
-- title:
--   Verifier proof constraints and local isometries
-- statement:
--   The proof constraints for a bounded decider describe acceptance by local tests. Local isometries of the players and their extensions by ancillas preserve the correlations needed to compare these tests.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/AncillaIsometry.lean
--   Companion modules in the same revision include MIPRE.Foundations.SAT.Pcp, MIPRE.Foundations.LocalIsometry.

import Definitions.hex_3f.hex_38.Def_NCTBatch047
import Definitions.hex_3e.hex_2b.Def_NCTCompose01
import Definitions.hex_d5.hex_51.Def_NCTSof14
import Definitions.hex_47.hex_74.Def_NCTBatch025
import Definitions.hex_10.hex_c1.Def_NCTBatch071
import Definitions.hex_f7.hex_3b.Def_NCTBatch062
import Definitions.hex_c8.hex_33.Def_NCTBatch072

/- MIPRE.Foundations.SAT.Pcp -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# The bespoke PCP for deciders: the statement

`MIPRE.SAT.PcpDecider` is blueprint `thm:pcp-decider` — the paper's theorem of the same name
in `answer_reduction.tex` — the classical half of answer reduction: a verifier that, given a
decider specification and a *PCP view* (a point `z ∈ 𝔽_q^{m'}` and a claimed evaluation of the
proof at `z`), accepts an honest low-degree proof with probability `1` and forces any
low-degree proof accepted with probability more than `1/2` to encode answers the decider
accepts. It consumes `lem:decoupled-5sat` — the decoupled 5SAT description of the decider is
what the proof's constraint polynomials arithmetize — and `lem:schwartz-zippel`.

Stated here, before anything is proved, so that the consumers in chapter 6 (`ld_compiler.tex`'s
typed PCP sampler, and `thm:answer-reduction` through it) can be written against it, exactly as
`SuccinctCookLevin` and `DecoupledDescriber` were stated before being inhabited.

## What the statement needs

* `BinField k` — a field of size `2^k` with a fixed `k`-bit representation of its elements.
  The paper's admissible field size is `q = 2^k` with `k` odd and the representation is the one
  the self-dual normal basis of `lem:self-dual-basis` supplies; all the *statement* needs is the
  size and the representation. `SAT.QuotientField.shoupAdmissibleField` supplies this
  interface in the polynomial power basis, with uniform addition and multiplication
  programs. Consumers requiring a self-dual normal basis still need `lem:self-dual-basis`.
* `PcpParams` — `def:pcpparams`. Only `k, m, s` are data: `d = 7` and `m' = 5m + 5 + s` are
  determined, and the paper's `q` is `2^k`.
* `PcpProof` — `def:pcp-proof`: five `m`-variate polynomials and `m' + 1` `m'`-variate ones,
  all of individual degree at most `d`.
* `PcpProof.ev` — `def:pcp-eval`, the evaluation `(α₁ … α₅, β₀ … β_{m'})` at a point, with
  `αᵢ = gᵢ(xᵢ)` reading the `i`-th of the five `m`-coordinate blocks of `z` (`PcpParams.block`).
* `ViewFormat` — the format check item 1 requires the verifier to perform, and
  `PcpProof.rawView` the honest view in the verifier's bit-level input format.

## Two things this statement carries, and one it does not

It carries the blueprint's repair of a confirmed source defect (`rem:pcp-power-of-two`): both
`m` and `m'` are required to be powers of two dividing `q`, where the source's padding
guarantees it only for the outer `m'`. Without the inner one the conditionally linear functions
of the `m`-variate test's lines are ill defined.

It does *not* carry the source's lower bound on `q` (`eq:pcp-q-choice`,
`q ≥ (max\{Q,2\} · a'(d m'(m'+6))^{a'})^{1/b'}`), which is stated in terms of the universal
constants of `thm:lidt-cl-soundness` and is consumed not here but in `ld_compiler.tex`, where
the answer-reduced verifier's soundness error is assembled. The blueprint's statement of
`thm:pcp-decider` does not state it either; when the consumer is written it will need to be
added here or re-derived there, and that is a deliberate gap rather than an oversight.

## One convention fixed here

The paper identifies `{0,1}^m` with `{1, …, M}`, `M = 2^m`, "using, say, the lexicographic
ordering on strings". Any fixed bijection will do, and the one fixed here is the repository's
existing little-endian `bitsVal`/`bitsOfNat` convention (`Cost.bitsVal (List.ofFn w)`), so that
the low-degree encoding of an answer block agrees with the tape indexing `tapeBits` that
`thm:succinct-sat` and `lem:decoupled-5sat` already use. The choice is invisible to the
statement's content, since the same bijection appears in the encoding and in the decoding.
-/

noncomputable section

namespace MIPRE.SAT

open Cost LowDegree MvPolynomial

/-! ## Admissible fields with a bit representation -/

/-- A field of size `2^k` together with a fixed `k`-bit representation of its elements. -/
structure BinField (k : ℕ) where
  /-- The field. -/
  carrier : Type
  /-- Its field structure. -/
  instField : Field carrier
  /-- It is finite. -/
  instFintype : Fintype carrier
  /-- Equality is decidable, so the decoding map `Coded` is defined. -/
  instDecidableEq : DecidableEq carrier
  /-- It has `2^k` elements. -/
  card_carrier : Fintype.card carrier = 2 ^ k
  /-- The representation of an element as `k` bits. -/
  toBits : carrier → Cost.BitStr
  /-- Reading a representation back. -/
  ofBits : Cost.BitStr → carrier
  length_toBits : ∀ a, (toBits a).length = k
  ofBits_toBits : ∀ a, ofBits (toBits a) = a

attribute [instance] BinField.instField BinField.instFintype BinField.instDecidableEq

namespace BinField

variable {k : ℕ} (E : BinField k)

/-- A vector of field elements as a list of `k`-bit blocks. -/
def vecBits {n : ℕ} (v : Fin n → E.carrier) : List Cost.BitStr :=
  (List.ofFn v).map E.toBits

@[simp] theorem length_vecBits {n : ℕ} (v : Fin n → E.carrier) : (E.vecBits v).length = n := by
  simp [vecBits]

theorem width_vecBits {n : ℕ} (v : Fin n → E.carrier) {b : Cost.BitStr} (hb : b ∈ E.vecBits v) :
    b.length = k := by
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hb
  exact E.length_toBits a

end BinField

/-! ## The parameters -/

/-- The PCP parameters `(q, m, d, m', s) = pcpparams(n, T, Q, σ)` of `def:pcpparams`. Only
`k, m, s` are data: `q = 2^k`, `d = 7` and `m' = 5m + 5 + s`. -/
structure PcpParams where
  /-- `q = 2^k`, `k` odd for an admissible field size. -/
  k : ℕ
  /-- The number of variables of the answer polynomials; `M = 2^m ≥ 2T`. -/
  m : ℕ
  /-- The number of auxiliary variables supplied by the padded succinct describer. -/
  s : ℕ

namespace PcpParams

/-- The individual degree bound of the proof polynomials, `d = 7`. -/
def d : ℕ := 7

variable (P : PcpParams)

/-- The field size `q = 2^k`. -/
def q : ℕ := 2 ^ P.k

/-- The number of variables of the constraint polynomials, `m' = 5m + 5 + s`. -/
def m' : ℕ := 5 * P.m + 5 + P.s

theorem five_mul_m_le : 5 * P.m ≤ P.m' := by simp [m']; omega

/-- The `i`-th of the five `m`-coordinate blocks `x₁, …, x₅` of a point of `F^{m'}`. -/
def block {F : Type*} (i : Fin 5) (z : Fin P.m' → F) : Fin P.m → F := fun j =>
  z ⟨i * P.m + j, by
    have h1 : (i : ℕ) * P.m ≤ 4 * P.m :=
      Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp i.isLt)
    have h2 : (j : ℕ) < P.m := j.isLt
    simp only [m']
    omega⟩

end PcpParams

/-! ## Proofs and views -/

/-- A **low-degree PCP proof** (`def:pcp-proof`): five `m`-variate polynomials `g₁ … g₅` and
`m' + 1` `m'`-variate polynomials `c₀ … c_{m'}`, all of individual degree at most `d`. -/
structure PcpProof (P : PcpParams) (F : Type*) [CommRing F] where
  /-- The answer polynomials `g₁, …, g₅`. -/
  g : Fin 5 → MvPolynomial (Fin P.m) F
  /-- The constraint polynomials `c₀, …, c_{m'}`. -/
  c : Fin (P.m' + 1) → MvPolynomial (Fin P.m') F
  degreeOf_g : ∀ t i, (g t).degreeOf i ≤ PcpParams.d
  degreeOf_c : ∀ t i, (c t).degreeOf i ≤ PcpParams.d

namespace PcpProof

variable {P : PcpParams} {F : Type*} [CommRing F]

/-- `ev_z(Π)` of `def:pcp-eval`: the five `αᵢ = gᵢ(xᵢ)` and the `m' + 1` `βⱼ = cⱼ(z)`. -/
def ev (pf : PcpProof P F) (z : Fin P.m' → F) : (Fin 5 → F) × (Fin (P.m' + 1) → F) :=
  (fun i => eval (P.block i z) (pf.g i), fun j => eval z (pf.c j))

/-- The honest view at `z` in the verifier's input format: the bits of `z`, then the bits of
`ev_z(Π)` with the five `αᵢ` before the `m' + 1` `βⱼ`. -/
def rawView {k : ℕ} (E : BinField k) (pf : PcpProof P E.carrier) (z : Fin P.m' → E.carrier) :
    List Cost.BitStr × List Cost.BitStr :=
  (E.vecBits z, E.vecBits (pf.ev z).1 ++ E.vecBits (pf.ev z).2)

end PcpProof

/-- The verifier's input: a decider specification (`DescInput`) together with a PCP view, the
point and the claimed evaluation each a list of `k`-bit blocks. -/
abbrev PcpInput : Type := DescInput × List Cost.BitStr × List Cost.BitStr

/-- The verifier's input, assembled. -/
def pcpInput (D : Prog) (n T Q σ : ℕ) (x y : Cost.BitStr) (z ev : List Cost.BitStr) : PcpInput :=
  (((D, n, T, Q, σ), x, y), z, ev)

/-- The PCP view is formatted correctly: `m'` blocks for the point, `6 + m'` for the claimed
evaluation, each of `k` bits. Item 1 of the theorem asks the verifier to reject otherwise. -/
structure ViewFormat (P : PcpParams) (z ev : List Cost.BitStr) : Prop where
  length_z : z.length = P.m'
  length_ev : ev.length = 6 + P.m'
  width_z : ∀ b ∈ z, b.length = P.k
  width_ev : ∀ b ∈ ev, b.length = P.k

theorem viewFormat_rawView {P : PcpParams} {k : ℕ} (E : BinField k) (hk : P.k = k)
    (pf : PcpProof P E.carrier) (z : Fin P.m' → E.carrier) :
    ViewFormat P (pf.rawView E z).1 (pf.rawView E z).2 where
  length_z := by simp [PcpProof.rawView]
  length_ev := by simp [PcpProof.rawView]; omega
  width_z b hb := hk ▸ E.width_vecBits _ hb
  width_ev b hb := by
    rcases List.mem_append.mp hb with h | h
    · exact hk ▸ E.width_vecBits _ h
    · exact hk ▸ E.width_vecBits _ h

/-! ## The answer blocks as subcube-indexed vectors -/

/-- The answer block of a string `ap`, as a `{0,1}^m`-indexed vector of field elements: the
tape encoding `tapeBits` read at the little-endian index of the subcube point. This is the
paper's `a = enc_Γ(a_prefix, ⊔^{M/2 - ℓ})`, viewed in `F^M` through `{0,1} ⊆ F`. -/
def answerVec (F : Type*) [CommRing F] (m : ℕ) (ap : Cost.BitStr) : (Fin m → Bool) → F :=
  fun w => ofBool (tapeBits ap (bitsVal (List.ofFn w)))

/-! ## The theorem -/

/-- **The bespoke PCP for deciders** (blueprint `thm:pcp-decider`). An instance of this
structure is the theorem. -/
structure PcpDecider where
  /-- `pcpparams(n, T, Q, σ)`. -/
  params : ℕ → ℕ → ℕ → ℕ → PcpParams
  /-- The field of size `q = 2^k` with its `k`-bit representation, for each admissible
  (odd) extension degree. In particular this excludes `k = 0`, for which `BinField k`
  would require a one-element field. -/
  fld : (k : ℕ) → Odd k → BinField k
  /-- The verifier. -/
  verify : PolyTimeFun PcpInput Bool
  /-- The parameters, in polynomial time from `(n, T, Q, σ)`. -/
  paramsProg : PolyTimeFun (ℕ × ℕ × ℕ × ℕ) (ℕ × ℕ × ℕ)
  paramsProg_eq : ∀ n T Q σ,
    paramsProg (n, T, Q, σ) = ((params n T Q σ).k, (params n T Q σ).m, (params n T Q σ).s)
  /-- The field size is admissible: `k` is odd. -/
  odd_k : ∀ n T Q σ, Odd (params n T Q σ).k
  /-- `m` is chosen so that `M = 2^m ≥ 2T`, as the padded succinct describer chooses it. -/
  two_mul_le : ∀ n T Q σ, 2 * T ≤ 2 ^ (params n T Q σ).m
  /-- `m'` is a power of two: the padding step of the PCP, `def:pcpparams`. -/
  m'_isPow : ∀ n T Q σ, ∃ j, (params n T Q σ).m' = 2 ^ j
  /-- `m' ∣ q`, which the `m'`-variate low-degree test's diagonal lines need. -/
  m'_dvd_q : ∀ n T Q σ, (params n T Q σ).m' ∣ (params n T Q σ).q
  /-- `m` is a power of two as well. This is the blueprint's repair of a confirmed defect in
  the source (`rem:pcp-power-of-two`): the source's padding guarantees a power of two only for
  the outer count `m'`, while the `m`-variate low-degree test applied to the answer
  polynomials needs `m ∣ q` for the inner `m` too. -/
  m_isPow : ∀ n T Q σ, ∃ j, (params n T Q σ).m = 2 ^ j
  /-- `m ∣ q`, the hypothesis `rem:pcp-power-of-two` says a formalization must state. -/
  m_dvd_q : ∀ n T Q σ, (params n T Q σ).m ∣ (params n T Q σ).q
  /-- Item 1: the verifier rejects an invalid specification or a misformatted view. -/
  reject_invalid : ∀ D n T Q σ x y z ev,
    (¬ Valid D n T Q σ x y ∨ ¬ ViewFormat (params n T Q σ) z ev) →
      verify (pcpInput D n T Q σ x y z ev) = false
  /-- Item 2: the verifier runs in time `poly(log T, log n, Q, σ)` on formatted inputs. -/
  time_le : ∃ R : Polynomial ℕ, ∀ D n T Q σ x y z ev, Valid D n T Q σ x y →
    ViewFormat (params n T Q σ) z ev →
      ∃ t ≤ R.eval (Nat.size n + Nat.size T + Q + σ),
        verify.code.Runs (encode (pcpInput D n T Q σ x y z ev))
          (encode (verify (pcpInput D n T Q σ x y z ev))) t
  /-- Item 3 (**completeness**): if the decider accepts `(n, x, y, ap, bp)` within `T`, the
  low-degree proof whose first two answer polynomials are the low-degree encodings of the
  padded answers is accepted at every point. -/
  completeness : ∀ (D : Decider) n T Q σ x y, Valid D.prog n T Q σ x y →
    ∀ ap bp : Cost.BitStr, ap.length ≤ T → bp.length ≤ T → D.AcceptsWithin n x y ap bp T →
      ∃ pf : PcpProof (params n T Q σ) (fld (params n T Q σ).k (odd_k n T Q σ)).carrier,
        pf.g 0 = ldEnc (answerVec _ (params n T Q σ).m ap) ∧
        pf.g 1 = ldEnc (answerVec _ (params n T Q σ).m bp) ∧
        ∀ z, verify (pcpInput D.prog n T Q σ x y
          (pf.rawView (fld (params n T Q σ).k (odd_k n T Q σ)) z).1
          (pf.rawView (fld (params n T Q σ).k (odd_k n T Q σ)) z).2) = true
  /-- Item 4 (**soundness**): a low-degree proof accepted at more than half the points decodes
  to answers the decider accepts within `T`. -/
  soundness : ∀ (D : Decider) n T Q σ x y, Valid D.prog n T Q σ x y →
    ∀ pf : PcpProof (params n T Q σ) (fld (params n T Q σ).k (odd_k n T Q σ)).carrier,
      (params n T Q σ).q ^ (params n T Q σ).m' <
          2 * (Finset.univ.filter
            fun z : Fin (params n T Q σ).m' →
                (fld (params n T Q σ).k (odd_k n T Q σ)).carrier =>
              verify (pcpInput D.prog n T Q σ x y
                (pf.rawView (fld (params n T Q σ).k (odd_k n T Q σ)) z).1
                (pf.rawView (fld (params n T Q σ).k (odd_k n T Q σ)) z).2) = true).card →
        ∃ ap bp : Cost.BitStr, ap.length ≤ T ∧ bp.length ≤ T ∧
          D.AcceptsWithin n x y ap bp T ∧
          coded (pf.g 0) = answerVec _ (params n T Q σ).m ap ∧
          coded (pf.g 1) = answerVec _ (params n T Q σ).m bp

end MIPRE.SAT

end

end

/- MIPRE.Foundations.LocalIsometry -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Local isometries of bipartite models

The conclusion of a rigidity theorem moves a strategy along a pair of local isometries: in the
tensor-product model, `V_A : ℂ^{d_A} → ℂ^{register} ⊗ ℂ^{H_A}` and its partner for the second
player, each player's operator `X` going to `V_A X V_Aᴴ`, and the state `ψ` to
`(V_A ⊗ V_B) ψ` (`MIPRE.Introspection.isometricImage`, `isometricState`). Phase 4 of
`planning/mipco-track.md` needs the same move in any bipartite model, where there is no
factorization of the space into the two players' parts. What survives is this
(`BipartiteModel.LocalIsometry`): a linear isometry `W` of the Hilbert spaces, and for each
player a non-unital `⋆`-homomorphism `Φ` of the player's algebra into the other model's, with
`W` intertwining the two representations,
`π' (πA' (Φ_A a)) ∘ W = W ∘ π (πA a)`, and likewise for the second player.

`X ↦ V_A X V_Aᴴ` is exactly such a `Φ_A`: it is multiplicative because `V_Aᴴ V_A = 1`, and not
unital, `Φ_A 1 = V_A V_Aᴴ` being the projection onto the image. In the commuting-operator model
the isometry built from a player's approximate Pauli operators has its entries in that player's
algebra, and conjugation by it is again multiplicative, for the same reason.

* **Born probabilities are carried over exactly** on the transported state `W ψ`
  (`LocalIsometry.bornProb_withState`), and so are the players' state norms
  (`LocalIsometry.stateSqNorm_withState`). The transported state is a state of the target's
  Hilbert space but not its state, so the statements are about the target with its state
  replaced (`BipartiteModel.withState`).
* **A projective measurement is carried over to a projective measurement**
  (`LocalIsometry.transportA`): `Φ_A` of each element, with the complement `1 - Φ_A 1` of the
  image added at one fixed outcome. It is intertwined with the original by `W`
  (`LocalIsometry.intertwine_transportA`), so a strategy and its transport have the same value
  on the transported state (`LocalIsometry.povmValue_transport`). This is
  `MIPRE.Introspection.isometricPOVM` in any model.
* Local isometries compose (`LocalIsometry.comp`), and exchange with the players
  (`LocalIsometry.swap`).
-/

noncomputable section

namespace MIPRE

open Finset
open scoped InnerProductSpace

universe u u' u''

/-! ## Replacing the state -/

namespace StateModel

variable {𝒞 : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞]

/-- The state model with its state replaced by the vector `φ` of its Hilbert space. -/
def withState (M : StateModel.{u} 𝒞) (φ : M.H) : StateModel.{u} 𝒞 where
  H := M.H
  ψ := φ
  π := M.π

variable (M : StateModel.{u} 𝒞) (φ : M.H)

@[simp]
theorem withState_ψ : (M.withState φ).ψ = φ := rfl

@[simp]
theorem withState_π (T : 𝒞) : (M.withState φ).π T = M.π T := rfl

theorem withState_snorm (T : 𝒞) : (M.withState φ).snorm T = ‖M.π T φ‖ := rfl

theorem withState_qform (T : 𝒞) : (M.withState φ).qform T = (⟪φ, M.π T φ⟫_ℂ).re := rfl

@[simp]
theorem withState_self : M.withState M.ψ = M := rfl

end StateModel

namespace BipartiteModel

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]

/-- The bipartite model with its state replaced by the vector `φ` of its Hilbert space. -/
def withState (M : BipartiteModel.{u} 𝒞 𝒜 ℬ) (φ : M.H) : BipartiteModel.{u} 𝒞 𝒜 ℬ where
  toStateModel := M.toStateModel.withState φ
  πA := M.πA
  πB := M.πB
  commute := M.commute

variable (M : BipartiteModel.{u} 𝒞 𝒜 ℬ) (φ : M.H)

@[simp]
theorem withState_ψ : (M.withState φ).ψ = φ := rfl

@[simp]
theorem withState_πA (a : 𝒜) : (M.withState φ).πA a = M.πA a := rfl

@[simp]
theorem withState_πB (b : ℬ) : (M.withState φ).πB b = M.πB b := rfl

@[simp]
theorem withState_self : M.withState M.ψ = M := rfl

end BipartiteModel

/-! ## Pushing a measurement forward along a unital `⋆`-homomorphism -/

section Pushforward

variable {R S : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [Ring S] [StarRing S] [Algebra ℂ S]
  {X : Type*} [Fintype X]

/-- **The image of a projective measurement under a `⋆`-homomorphism preserving the unit.** -/
theorem IsPVMIn.pushforward {f : R →⋆ₙₐ[ℂ] S} (hf : f 1 = 1) {P : X → R} (hP : IsPVMIn P) :
    IsPVMIn fun x => f (P x) where
  star_eq x := by rw [← map_star, hP.star_eq]
  idem x := by rw [← map_mul, hP.idem]
  sum_eq_one := by rw [← map_sum, hP.sum_eq_one, hf]
  orthogonal hxy := by rw [← map_mul, hP.orthogonal hxy, map_zero]

variable [PartialOrder R] [StarOrderedRing R] [PartialOrder S] [StarOrderedRing S]

/-- **A POVM pushed forward along a `⋆`-homomorphism preserving the unit.** -/
def POVMIn.pushforward (f : R →⋆ₙₐ[ℂ] S) (hf : f 1 = 1) (P : POVMIn X R) : POVMIn X S where
  mats x := ⟨f (P.op x), by rw [selfAdjoint.mem_iff, ← map_star, P.star_op]⟩
  nonneg x := by
    change (0 : S) ≤ f (P.op x)
    simpa only [map_zero] using OrderHomClass.mono f (P.op_nonneg x)
  normalized := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum]
    change ∑ x, f (P.op x) = 1
    rw [← map_sum, P.sum_op, hf])

@[simp]
theorem POVMIn.pushforward_op (f : R →⋆ₙₐ[ℂ] S) (hf : f 1 = 1) (P : POVMIn X R) (x : X) :
    (P.pushforward f hf).op x = f (P.op x) := rfl

theorem POVMIn.isPVMIn_pushforward (f : R →⋆ₙₐ[ℂ] S) (hf : f 1 = 1) {P : POVMIn X R}
    (hP : IsPVMIn P.op) : IsPVMIn (P.pushforward f hf).op :=
  hP.pushforward hf

/-- **A projective measurement, as a POVM**: its elements are nonnegative, being star
projections. -/
def IsPVMIn.toPOVMIn {P : X → R} (hP : IsPVMIn P) : POVMIn X R where
  mats x := ⟨P x, hP.star_eq x⟩
  nonneg x := Subtype.coe_le_coe.mp (hP.nonneg x)
  normalized := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hP.sum_eq_one)

omit [Algebra ℂ R] in
@[simp]
theorem IsPVMIn.toPOVMIn_op {P : X → R} (hP : IsPVMIn P) (x : X) : hP.toPOVMIn.op x = P x := rfl

end Pushforward

/-! ## Local isometries -/

namespace BipartiteModel

variable {𝒞 𝒜 ℬ 𝒞' 𝒜' ℬ' 𝒞'' 𝒜'' ℬ'' : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞]
  [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]
  [Ring 𝒞'] [StarRing 𝒞'] [Algebra ℂ 𝒞'] [Ring 𝒜'] [StarRing 𝒜'] [Algebra ℂ 𝒜']
  [Ring ℬ'] [StarRing ℬ'] [Algebra ℂ ℬ']
  [Ring 𝒞''] [StarRing 𝒞''] [Algebra ℂ 𝒞''] [Ring 𝒜''] [StarRing 𝒜''] [Algebra ℂ 𝒜'']
  [Ring ℬ''] [StarRing ℬ''] [Algebra ℂ ℬ'']

/-- **A local isometry** from the bipartite model `M` into the bipartite model `M'`: a linear
isometry `W` of the Hilbert spaces, and for each player a non-unital `⋆`-homomorphism of the
player's algebra into the other model's, the two representations intertwined by `W`. The states
play no part: how far `W ψ` is from the state of `M'` is the error of whatever produced the
isometry. -/
structure LocalIsometry (M : BipartiteModel.{u} 𝒞 𝒜 ℬ) (M' : BipartiteModel.{u'} 𝒞' 𝒜' ℬ') where
  /-- The isometry of the Hilbert spaces. -/
  W : M.H →ₗᵢ[ℂ] M'.H
  /-- The first player's operators, moved along the isometry. -/
  ΦA : 𝒜 →⋆ₙₐ[ℂ] 𝒜'
  /-- The second player's operators, moved along the isometry. -/
  ΦB : ℬ →⋆ₙₐ[ℂ] ℬ'
  /-- The isometry intertwines the first player's operators with their images. -/
  intertwineA : ∀ (a : 𝒜) (v : M.H), M'.π (M'.πA (ΦA a)) (W v) = W (M.π (M.πA a) v)
  /-- The isometry intertwines the second player's operators with their images. -/
  intertwineB : ∀ (b : ℬ) (v : M.H), M'.π (M'.πB (ΦB b)) (W v) = W (M.π (M.πB b) v)

namespace LocalIsometry

variable {M : BipartiteModel.{u} 𝒞 𝒜 ℬ} {M' : BipartiteModel.{u'} 𝒞' 𝒜' ℬ'}
  {M'' : BipartiteModel.{u''} 𝒞'' 𝒜'' ℬ''}

/-- **The local isometry with the players exchanged.** -/
def swap (Φ : LocalIsometry M M') : LocalIsometry M.swap M'.swap where
  W := Φ.W
  ΦA := Φ.ΦB
  ΦB := Φ.ΦA
  intertwineA := Φ.intertwineB
  intertwineB := Φ.intertwineA

@[simp]
theorem swap_W (Φ : LocalIsometry M M') : Φ.swap.W = Φ.W := rfl

@[simp]
theorem swap_ΦA (Φ : LocalIsometry M M') : Φ.swap.ΦA = Φ.ΦB := rfl

@[simp]
theorem swap_ΦB (Φ : LocalIsometry M M') : Φ.swap.ΦB = Φ.ΦA := rfl

/-- **Local isometries compose.** -/
def comp (Φ' : LocalIsometry M' M'') (Φ : LocalIsometry M M') : LocalIsometry M M'' where
  W := Φ'.W.comp Φ.W
  ΦA := Φ'.ΦA.comp Φ.ΦA
  ΦB := Φ'.ΦB.comp Φ.ΦB
  intertwineA a v := by
    simp only [LinearIsometry.coe_comp, Function.comp_apply, NonUnitalStarAlgHom.comp_apply]
    rw [Φ'.intertwineA, Φ.intertwineA]
  intertwineB b v := by
    simp only [LinearIsometry.coe_comp, Function.comp_apply, NonUnitalStarAlgHom.comp_apply]
    rw [Φ'.intertwineB, Φ.intertwineB]

theorem comp_W_ψ {Φ' : LocalIsometry M' M''} {Φ : LocalIsometry M M'} (h : Φ.W M.ψ = M'.ψ)
    (h' : Φ'.W M'.ψ = M''.ψ) : (Φ'.comp Φ).W M.ψ = M''.ψ := by
  show Φ'.W (Φ.W M.ψ) = M''.ψ
  rw [h, h']

@[simp]
theorem comp_ΦA (Φ' : LocalIsometry M' M'') (Φ : LocalIsometry M M') (a : 𝒜) :
    (Φ'.comp Φ).ΦA a = Φ'.ΦA (Φ.ΦA a) := rfl

@[simp]
theorem comp_ΦB (Φ' : LocalIsometry M' M'') (Φ : LocalIsometry M M') (b : ℬ) :
    (Φ'.comp Φ).ΦB b = Φ'.ΦB (Φ.ΦB b) := rfl

/-- **The inverse of a local isometry** with an inverse isometry and inverse homomorphisms. -/
def symm (Φ : LocalIsometry M M') (W' : M'.H →ₗᵢ[ℂ] M.H) (hW : ∀ v, Φ.W (W' v) = v)
    (ΨA : 𝒜' →⋆ₙₐ[ℂ] 𝒜) (hA : ∀ a, Φ.ΦA (ΨA a) = a) (ΨB : ℬ' →⋆ₙₐ[ℂ] ℬ)
    (hB : ∀ b, Φ.ΦB (ΨB b) = b) : LocalIsometry M' M where
  W := W'
  ΦA := ΨA
  ΦB := ΨB
  intertwineA a v := Φ.W.injective (by rw [← Φ.intertwineA, hA, hW, hW])
  intertwineB b v := Φ.W.injective (by rw [← Φ.intertwineB, hB, hW, hW])

theorem symm_W_ψ (Φ : LocalIsometry M M') (W' : M'.H →ₗᵢ[ℂ] M.H) (hW : ∀ v, Φ.W (W' v) = v)
    (ΨA : 𝒜' →⋆ₙₐ[ℂ] 𝒜) (hA : ∀ a, Φ.ΦA (ΨA a) = a) (ΨB : ℬ' →⋆ₙₐ[ℂ] ℬ)
    (hB : ∀ b, Φ.ΦB (ΨB b) = b) (h : Φ.W M.ψ = M'.ψ) :
    (Φ.symm W' hW ΨA hA ΨB hB).W M'.ψ = M.ψ :=
  Φ.W.injective (by rw [← h]; exact hW _)

variable (Φ : LocalIsometry M M')

/-- The isometry intertwines a product of the two players' operators with the product of their
images. -/
theorem intertwine (a : 𝒜) (b : ℬ) (v : M.H) :
    M'.π (M'.πA (Φ.ΦA a) * M'.πB (Φ.ΦB b)) (Φ.W v) = Φ.W (M.π (M.πA a * M.πB b) v) := by
  rw [map_mul, map_mul, mul_apply_eq_comp, Φ.intertwineB,
    Φ.intertwineA, mul_apply_eq_comp]

/-- The image of the unit of the first player's algebra fixes the image of the isometry. -/
theorem π_πA_ΦA_one (v : M.H) : M'.π (M'.πA (Φ.ΦA 1)) (Φ.W v) = Φ.W v := by
  rw [Φ.intertwineA, map_one, map_one, one_apply_eq_self]

/-- **Born probabilities are carried over exactly**, on the transported state. -/
theorem bornProb_withState (a : 𝒜) (b : ℬ) :
    (M'.withState (Φ.W M.ψ)).bornProb (Φ.ΦA a) (Φ.ΦB b) = M.bornProb a b := by
  show (⟪Φ.W M.ψ, M'.π (M'.πA (Φ.ΦA a) * M'.πB (Φ.ΦB b)) (Φ.W M.ψ)⟫_ℂ).re =
    (⟪M.ψ, M.π (M.πA a * M.πB b) M.ψ⟫_ℂ).re
  rw [Φ.intertwine, LinearIsometry.inner_map_map]

/-- **The first player's state norms are carried over exactly**, on the transported state. -/
theorem stateNorm_withState (a : 𝒜) :
    (M'.withState (Φ.W M.ψ)).stateNorm (Φ.ΦA a) = M.stateNorm a := by
  show ‖M'.π (M'.πA (Φ.ΦA a)) (Φ.W M.ψ)‖ = ‖M.π (M.πA a) M.ψ‖
  rw [Φ.intertwineA, LinearIsometry.norm_map]

theorem stateSqNorm_withState (a : 𝒜) :
    (M'.withState (Φ.W M.ψ)).stateSqNorm (Φ.ΦA a) = M.stateSqNorm a := by
  rw [stateSqNorm, stateSqNorm, Φ.stateNorm_withState]

/-- The transported state has the norm of the state. -/
theorem norm_W_ψ : ‖Φ.W M.ψ‖ = ‖M.ψ‖ := Φ.W.norm_map _

/-! ### An isometry carrying the state to the state

The local isometries between extensions of one model by registers carry the state exactly, and
then every quantity computed from the state is carried over. -/

section Exact

variable {Φ} (h : Φ.W M.ψ = M'.ψ)
include h

theorem bornProb_of_W_ψ (a : 𝒜) (b : ℬ) : M'.bornProb (Φ.ΦA a) (Φ.ΦB b) = M.bornProb a b := by
  have := Φ.bornProb_withState a b
  rwa [h, withState_self] at this

theorem stateNorm_of_W_ψ (a : 𝒜) : M'.stateNorm (Φ.ΦA a) = M.stateNorm a := by
  have := Φ.stateNorm_withState a
  rwa [h, withState_self] at this

theorem stateSqNorm_of_W_ψ (a : 𝒜) : M'.stateSqNorm (Φ.ΦA a) = M.stateSqNorm a := by
  rw [stateSqNorm, stateSqNorm, stateNorm_of_W_ψ h]

theorem swap_stateSqNorm_of_W_ψ (b : ℬ) :
    M'.swap.stateSqNorm (Φ.ΦB b) = M.swap.stateSqNorm b :=
  stateSqNorm_of_W_ψ (Φ := Φ.swap) h b

/-- The cross norm `‖(πA a - πB b) ψ‖` is carried over. -/
theorem xNorm_of_W_ψ (a : 𝒜) (b : ℬ) : M'.xNorm (Φ.ΦA a) (Φ.ΦB b) = M.xNorm a b := by
  show ‖M'.π (M'.πA (Φ.ΦA a) - M'.πB (Φ.ΦB b)) M'.ψ‖ = ‖M.π (M.πA a - M.πB b) M.ψ‖
  rw [← h, map_sub, map_sub, _root_.sub_apply, _root_.sub_apply, Φ.intertwineA, Φ.intertwineB,
    ← map_sub, LinearIsometry.norm_map]

theorem xSqNorm_of_W_ψ (a : 𝒜) (b : ℬ) : M'.xSqNorm (Φ.ΦA a) (Φ.ΦB b) = M.xSqNorm a b := by
  rw [xSqNorm, xSqNorm, xNorm_of_W_ψ h]

theorem norm_ψ_of_W_ψ : ‖M'.ψ‖ = ‖M.ψ‖ := by rw [← h, LinearIsometry.norm_map]

end Exact

/-! ### The image of the unit -/

theorem ΦA_one_mul_self : Φ.ΦA 1 * Φ.ΦA 1 = Φ.ΦA 1 := by rw [← map_mul, one_mul]

theorem star_ΦA_one : star (Φ.ΦA 1) = Φ.ΦA 1 := by rw [← map_star, star_one]

theorem ΦA_mul_ΦA_one (a : 𝒜) : Φ.ΦA a * Φ.ΦA 1 = Φ.ΦA a := by rw [← map_mul, mul_one]

theorem ΦA_one_mul_ΦA (a : 𝒜) : Φ.ΦA 1 * Φ.ΦA a = Φ.ΦA a := by rw [← map_mul, one_mul]

/-- The complement of the image of the first player's unit. -/
theorem compl_ΦA_one_mul_self : (1 - Φ.ΦA 1) * (1 - Φ.ΦA 1) = 1 - Φ.ΦA 1 := by
  rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, Φ.ΦA_one_mul_self, sub_self,
    sub_zero]

theorem star_compl_ΦA_one : star (1 - Φ.ΦA 1) = 1 - Φ.ΦA 1 := by
  rw [star_sub, star_one, Φ.star_ΦA_one]

theorem ΦA_mul_compl (a : 𝒜) : Φ.ΦA a * (1 - Φ.ΦA 1) = 0 := by
  rw [mul_sub, mul_one, Φ.ΦA_mul_ΦA_one, sub_self]

theorem compl_mul_ΦA (a : 𝒜) : (1 - Φ.ΦA 1) * Φ.ΦA a = 0 := by
  rw [sub_mul, one_mul, Φ.ΦA_one_mul_ΦA, sub_self]

/-- The complement of the image of the unit kills the image of the isometry. -/
theorem π_πA_compl (v : M.H) : M'.π (M'.πA (1 - Φ.ΦA 1)) (Φ.W v) = 0 := by
  rw [map_sub, map_sub, map_one, map_one, _root_.sub_apply,
    one_apply_eq_self, Φ.π_πA_ΦA_one, sub_self]

/-! ### Transporting a projective measurement -/

section Transport

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The transport of a family of the first player's operators**: the image of each, with the
complement of the image of the unit added at the outcome `x₀`. -/
def transportOpA (x₀ : X) (P : X → 𝒜) (x : X) : 𝒜' :=
  Φ.ΦA (P x) + if x = x₀ then 1 - Φ.ΦA 1 else 0

/-- **The transport of a projective measurement is a projective measurement.** -/
theorem isPVMIn_transportOpA (x₀ : X) {P : X → 𝒜} (hP : IsPVMIn P) :
    IsPVMIn (Φ.transportOpA x₀ P) where
  star_eq x := by
    unfold transportOpA
    rw [star_add, ← map_star, hP.star_eq]
    split_ifs
    · rw [Φ.star_compl_ΦA_one]
    · rw [star_zero]
  idem x := by
    unfold transportOpA
    split_ifs
    · rw [add_mul, mul_add, mul_add, ← map_mul, hP.idem, Φ.ΦA_mul_compl, Φ.compl_mul_ΦA,
        Φ.compl_ΦA_one_mul_self, add_zero, zero_add]
    · rw [add_zero, ← map_mul, hP.idem]
  sum_eq_one := by
    simp only [transportOpA, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    rw [← map_sum, hP.sum_eq_one]
    abel
  orthogonal {x y} hxy := by
    unfold transportOpA
    have hPxy : Φ.ΦA (P x) * Φ.ΦA (P y) = 0 := by rw [← map_mul, hP.orthogonal hxy, map_zero]
    by_cases hx : x = x₀
    · have hy : y ≠ x₀ := fun h => hxy (hx.trans h.symm)
      rw [if_pos hx, if_neg hy, add_zero, add_mul, hPxy, Φ.compl_mul_ΦA, add_zero]
    · rw [if_neg hx, add_zero]
      split_ifs
      · rw [mul_add, hPxy, Φ.ΦA_mul_compl, add_zero]
      · rw [add_zero, hPxy]

omit [Fintype X] in
/-- **The transport is intertwined with the original by the isometry.** -/
theorem intertwine_transportOpA (x₀ : X) (P : X → 𝒜) (x : X) (v : M.H) :
    M'.π (M'.πA (Φ.transportOpA x₀ P x)) (Φ.W v) = Φ.W (M.π (M.πA (P x)) v) := by
  unfold transportOpA
  rw [map_add, map_add, _root_.add_apply, Φ.intertwineA]
  split_ifs
  · rw [Φ.π_πA_compl, add_zero]
  · rw [map_zero, map_zero, _root_.zero_apply, add_zero]

variable [PartialOrder 𝒜] [PartialOrder 𝒜'] [StarOrderedRing 𝒜']

/-- **The transport of a projective measurement**, as a POVM of the target's first player. -/
def transportA (x₀ : X) (P : POVMIn X 𝒜) (hP : IsPVMIn P.op) : POVMIn X 𝒜' where
  mats x := ⟨Φ.transportOpA x₀ P.op x, (Φ.isPVMIn_transportOpA x₀ hP).star_eq x⟩
  nonneg x := (Φ.isPVMIn_transportOpA x₀ hP).nonneg x
  normalized := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact (Φ.isPVMIn_transportOpA x₀ hP).sum_eq_one)

@[simp]
theorem transportA_op (x₀ : X) (P : POVMIn X 𝒜) (hP : IsPVMIn P.op) (x : X) :
    (Φ.transportA x₀ P hP).op x = Φ.transportOpA x₀ P.op x := rfl

theorem isPVMIn_transportA (x₀ : X) (P : POVMIn X 𝒜) (hP : IsPVMIn P.op) :
    IsPVMIn (Φ.transportA x₀ P hP).op :=
  Φ.isPVMIn_transportOpA x₀ hP

end Transport

section TransportB

variable {Y : Type*} [Fintype Y] [DecidableEq Y] [PartialOrder ℬ] [PartialOrder ℬ']
  [StarOrderedRing ℬ']

/-- **The transport of a projective measurement of the second player.** -/
def transportB (y₀ : Y) (Q : POVMIn Y ℬ) (hQ : IsPVMIn Q.op) : POVMIn Y ℬ' :=
  Φ.swap.transportA y₀ Q hQ

@[simp]
theorem transportB_op (y₀ : Y) (Q : POVMIn Y ℬ) (hQ : IsPVMIn Q.op) (y : Y) :
    (Φ.transportB y₀ Q hQ).op y = Φ.swap.transportOpA y₀ Q.op y := rfl

theorem isPVMIn_transportB (y₀ : Y) (Q : POVMIn Y ℬ) (hQ : IsPVMIn Q.op) :
    IsPVMIn (Φ.transportB y₀ Q hQ).op :=
  Φ.swap.isPVMIn_transportOpA y₀ hQ

end TransportB

/-! ### The value of a transported strategy -/

section Value

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [DecidableEq A] [Fintype B]
  [DecidableEq B] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ]
  [PartialOrder 𝒜'] [StarOrderedRing 𝒜'] [PartialOrder ℬ'] [StarOrderedRing ℬ']

omit [Fintype A] [Fintype B] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [PartialOrder ℬ]
  [StarOrderedRing ℬ] [PartialOrder 𝒜'] [StarOrderedRing 𝒜'] [PartialOrder ℬ']
  [StarOrderedRing ℬ'] in
/-- The Born probabilities of a transported pair of measurements are the original ones, on the
transported state. -/
theorem bornProb_transport (a₀ : A) (b₀ : B) (P : A → 𝒜) (Q : B → ℬ) (a : A) (b : B) :
    (M'.withState (Φ.W M.ψ)).bornProb (Φ.transportOpA a₀ P a) (Φ.swap.transportOpA b₀ Q b) =
      M.bornProb (P a) (Q b) := by
  show (⟪Φ.W M.ψ, M'.π (M'.πA (Φ.transportOpA a₀ P a) * M'.πB (Φ.swap.transportOpA b₀ Q b))
      (Φ.W M.ψ)⟫_ℂ).re = (⟪M.ψ, M.π (M.πA (P a) * M.πB (Q b)) M.ψ⟫_ℂ).re
  rw [map_mul, mul_apply_eq_comp]
  have hB : M'.π (M'.πB (Φ.swap.transportOpA b₀ Q b)) (Φ.W M.ψ) =
      Φ.W (M.π (M.πB (Q b)) M.ψ) := Φ.swap.intertwine_transportOpA b₀ Q b M.ψ
  rw [hB, Φ.intertwine_transportOpA, LinearIsometry.inner_map_map, map_mul,
    mul_apply_eq_comp]

omit [StarOrderedRing 𝒜] [StarOrderedRing ℬ] in
/-- **A strategy and its transport have the same value**, on the transported state. -/
theorem povmValue_transport (G : Game X Y A B) (a₀ : A) (b₀ : B) (PA : X → POVMIn A 𝒜)
    (PB : Y → POVMIn B ℬ) (hPA : ∀ x, IsPVMIn (PA x).op) (hPB : ∀ y, IsPVMIn (PB y).op) :
    (M'.withState (Φ.W M.ψ)).povmValue G (fun x => Φ.transportA a₀ (PA x) (hPA x))
      (fun y => Φ.transportB b₀ (PB y) (hPB y)) = M.povmValue G PA PB := by
  unfold povmValue condWin
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [transportA_op, transportB_op, Φ.bornProb_transport]

end Value

/-! ### The value of a strategy moved along a unital local isometry -/

section UnitalValue

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [PartialOrder 𝒜] [StarOrderedRing 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ]
  [PartialOrder 𝒜'] [StarOrderedRing 𝒜'] [PartialOrder ℬ'] [StarOrderedRing ℬ']

/-- **A strategy moved along a local isometry preserving the units has its value**, on the
transported state. -/
theorem povmValue_pushforward_withState (hA : Φ.ΦA 1 = 1) (hB : Φ.ΦB 1 = 1) (G : Game X Y A B)
    (PA : X → POVMIn A 𝒜) (PB : Y → POVMIn B ℬ) :
    (M'.withState (Φ.W M.ψ)).povmValue G (fun x => (PA x).pushforward Φ.ΦA hA)
      (fun y => (PB y).pushforward Φ.ΦB hB) = M.povmValue G PA PB := by
  unfold povmValue condWin
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [POVMIn.pushforward_op, POVMIn.pushforward_op, Φ.bornProb_withState]

/-- The same, for a local isometry carrying the state to the state. -/
theorem povmValue_pushforward {Φ : LocalIsometry M M'} (h : Φ.W M.ψ = M'.ψ)
    (hA : Φ.ΦA 1 = 1) (hB : Φ.ΦB 1 = 1) (G : Game X Y A B) (PA : X → POVMIn A 𝒜)
    (PB : Y → POVMIn B ℬ) :
    M'.povmValue G (fun x => (PA x).pushforward Φ.ΦA hA)
      (fun y => (PB y).pushforward Φ.ΦB hB) = M.povmValue G PA PB := by
  have := Φ.povmValue_pushforward_withState hA hB G PA PB
  rwa [h, withState_self] at this

end UnitalValue

end LocalIsometry

end BipartiteModel

end MIPRE

end
end

/- MIPRE.Foundations.AncillaIsometry -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Local isometries between ancilla extensions

The introspection analysis moves a strategy between extensions of one bipartite model by finite
registers (`BipartiteModel.expand`): it splits a register into two, relabels one, adjoins one on
which the strategy does nothing, reads a register on the other player's side, and adjoins the
answer register of a Naimark dilation. In the tensor-product model each of these is a
permutation of computational basis labels of `ℂ^{register} ⊗ ℂ^{d}`
(`MIPRE.Introspection.registerOp`, `registerParty`, `registerExtend`). In a bipartite model each
is a local isometry (`BipartiteModel.LocalIsometry`) carrying the state of one extension exactly
to the state of the other, so that it carries every Born probability and state norm over
(`LocalIsometry.bornProb_of_W_ψ`, `LocalIsometry.stateSqNorm_of_W_ψ`). Four of them generate the
rest:

* **an inert ancilla** (`BipartiteModel.inert`): `M` into `M.expand e` for a unit vector `e`,
  the players' operators acting as `X ⊗ 1`;
* **a relabelling of the registers** (`BipartiteModel.relabel`);
* **associativity** (`BipartiteModel.assoc`): an extension of an extension is an extension by
  the product registers, the players' block matrices of block matrices becoming block matrices
  (`Matrix.comp`);
* **the exchange of the players** (`BipartiteModel.swapExpand`): the extension of the exchanged
  model is the exchanged extension.

The entrywise action of an extension's operators (`expand_π_πA_apply`, `expand_π_πB_apply`) is
what every intertwining identity here reduces to.
-/

noncomputable section

namespace MIPRE

open scoped InnerProductSpace
open Matrix OperatorMatrix

/-! ## Isometries of `ℓ²` sums -/

namespace OperatorMatrix

variable {ι κ H : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The isometry of `ℓ²` sums induced by a bijection of the index sets: `(v ↦ v ∘ e)`. -/
def amplReindex (e : κ ≃ ι) : Ampl ι H →ₗᵢ[ℂ] Ampl κ H :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ H e.symm).toLinearIsometry

@[simp]
theorem amplReindex_apply (e : κ ≃ ι) (v : Ampl ι H) (k : κ) : amplReindex e v k = v (e k) := by
  simp [amplReindex, Equiv.piCongrLeft']

/-- The `ℓ²` sum of `ℓ²` sums, as one `ℓ²` sum over the pairs of indices. -/
def amplUncurry : Ampl ι (Ampl κ H) →ₗᵢ[ℂ] Ampl (ι × κ) H where
  toFun v := WithLp.toLp 2 fun q => v q.1 q.2
  map_add' v w := by
    ext q
    simp only [PiLp.add_apply]
  map_smul' c v := by
    ext q
    simp only [PiLp.smul_apply, RingHom.id_apply]
  norm_map' v := by
    have h : ‖(WithLp.toLp 2 fun q : ι × κ => v q.1 q.2 : Ampl (ι × κ) H)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [PiLp.norm_sq_eq_of_L2]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

@[simp]
theorem amplUncurry_apply (v : Ampl ι (Ampl κ H)) (q : ι × κ) :
    amplUncurry v q = v q.1 q.2 := rfl

/-- One `ℓ²` sum over the pairs of indices, as the `ℓ²` sum of `ℓ²` sums. -/
def amplCurry : Ampl (ι × κ) H →ₗᵢ[ℂ] Ampl ι (Ampl κ H) where
  toFun v := WithLp.toLp 2 fun i => WithLp.toLp 2 fun k => v (i, k)
  map_add' v w := by
    ext i k
    simp only [PiLp.add_apply]
  map_smul' c v := by
    ext i k
    simp only [PiLp.smul_apply, RingHom.id_apply]
  norm_map' v := by
    have h : ‖(WithLp.toLp 2 fun i => WithLp.toLp 2 fun k => v (i, k) :
        Ampl ι (Ampl κ H))‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [PiLp.norm_sq_eq_of_L2]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

@[simp]
theorem amplCurry_apply (v : Ampl (ι × κ) H) (i : ι) (k : κ) : amplCurry v i k = v (i, k) := rfl

end OperatorMatrix

/-! ## Matrices over a star ring as `⋆`-homomorphisms -/

section Hom

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
variable {α α' : Type*} [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α']

/-- The constant diagonal `X ↦ X ⊗ 1`, as a `⋆`-homomorphism. -/
def diagHom : R →⋆ₙₐ[ℂ] Matrix α α R where
  toFun X := diagonal fun _ => X
  map_smul' c X := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [diagonal_apply_eq, MonoidHom.id_apply, Matrix.smul_apply]
    · simp only [diagonal_apply_ne _ h, MonoidHom.id_apply, Matrix.smul_apply, smul_zero]
  map_zero' := diagonal_zero
  map_add' X Y := (diagonal_add _ _).symm
  map_mul' X Y := (diagonal_mul_diagonal _ _).symm
  map_star' X := by
    show diagonal (fun _ => star X) = star (diagonal fun _ => X)
    rw [star_eq_conjTranspose, diagonal_conjTranspose]
    rfl

@[simp]
theorem diagHom_apply (X : R) : diagHom (α := α) X = diagonal fun _ => X := rfl

theorem diagHom_one : diagHom (α := α) (1 : R) = 1 := diagonal_one

/-- Relabelling the rows and columns of a square matrix along a bijection, as a
`⋆`-homomorphism. -/
def submatrixHom (f : α' ≃ α) : Matrix α α R →⋆ₙₐ[ℂ] Matrix α' α' R where
  toFun X := X.submatrix f f
  map_smul' c X := by
    ext i j
    simp only [submatrix_apply, Matrix.smul_apply, MonoidHom.id_apply]
  map_zero' := by
    ext i j
    simp only [submatrix_apply, Matrix.zero_apply]
  map_add' X Y := by
    ext i j
    simp only [submatrix_apply, Matrix.add_apply]
  map_mul' X Y := (submatrix_mul_equiv X Y f f f).symm
  map_star' X := by
    show (star X).submatrix f f = star (X.submatrix f f)
    rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_submatrix]

omit [DecidableEq α] [DecidableEq α'] in
@[simp]
theorem submatrixHom_apply (f : α' ≃ α) (X : Matrix α α R) :
    submatrixHom f X = X.submatrix f f := rfl

theorem submatrixHom_one (f : α' ≃ α) : submatrixHom f (1 : Matrix α α R) = 1 :=
  submatrix_one_equiv f

/-- Block matrices of block matrices as block matrices over the pairs (`Matrix.comp`), as a
`⋆`-homomorphism. -/
def compHom : Matrix α' α' (Matrix α α R) →⋆ₙₐ[ℂ] Matrix (α' × α) (α' × α) R where
  toFun X := comp α' α' α α R X
  map_smul' c X := by
    ext p q
    simp only [comp_apply, Matrix.smul_apply, MonoidHom.id_apply]
  map_zero' := by
    ext p q
    simp only [comp_apply, Matrix.zero_apply]
  map_add' X Y := by
    ext p q
    simp only [comp_apply, Matrix.add_apply]
  map_mul' X Y := (compRingEquiv α' α R).map_mul X Y
  map_star' X := by
    ext p q
    simp only [comp_apply, Matrix.star_apply]

omit [DecidableEq α] [DecidableEq α'] in
@[simp]
theorem compHom_apply (X : Matrix α' α' (Matrix α α R)) (p q : α' × α) :
    compHom X p q = X p.1 q.1 p.2 q.2 := rfl

theorem compHom_one : compHom (1 : Matrix α' α' (Matrix α α R)) = 1 := comp_one

/-- Block matrices over pairs as block matrices of block matrices, the inverse of `compHom`. -/
def uncompHom : Matrix (α' × α) (α' × α) R →⋆ₙₐ[ℂ] Matrix α' α' (Matrix α α R) where
  toFun X := (comp α' α' α α R).symm X
  map_smul' c X := by
    ext i j k l
    simp only [comp_symm_apply, Matrix.smul_apply, MonoidHom.id_apply]
  map_zero' := by
    ext i j k l
    simp only [comp_symm_apply, Matrix.zero_apply]
  map_add' X Y := by
    ext i j k l
    simp only [comp_symm_apply, Matrix.add_apply]
  map_mul' X Y := (compRingEquiv α' α R).symm.map_mul X Y
  map_star' X := by
    ext i j k l
    simp only [comp_symm_apply, Matrix.star_apply]

omit [DecidableEq α] [DecidableEq α'] in
@[simp]
theorem uncompHom_apply (X : Matrix (α' × α) (α' × α) R) (i j : α') (k l : α) :
    uncompHom X i j k l = X (i, k) (j, l) := rfl

omit [DecidableEq α] [DecidableEq α'] in
@[simp]
theorem compHom_uncompHom (X : Matrix (α' × α) (α' × α) R) :
    compHom (uncompHom X) = X := (comp α' α' α α R).apply_symm_apply X

omit [DecidableEq α] [DecidableEq α'] in
@[simp]
theorem uncompHom_compHom (X : Matrix α' α' (Matrix α α R)) :
    uncompHom (compHom X) = X := (comp α' α' α α R).symm_apply_apply X

theorem uncompHom_one : uncompHom (1 : Matrix (α' × α) (α' × α) R) = 1 := by
  rw [← compHom_one, uncompHom_compHom]

end Hom

namespace BipartiteModel

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] (M : BipartiteModel 𝒞 𝒜 ℬ)
variable {α β α' β' α'' β'' : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β'] [Fintype α''] [DecidableEq α'']
  [Fintype β''] [DecidableEq β'']

/-! ## The action of an extension, entry by entry

A vector of an extension is a vector of the `ℓ²` sum `Ampl (α × β) M.H`, definitionally but not
syntactically; `BipartiteModel.ampl` is that identification, as an isometry, so that the
components of a vector of an extension can be read and rewritten. -/

/-- The Hilbert space of an extension is the `ℓ²` sum. -/
def ampl (e : α × β → ℂ) : (M.expand e).H ≃ₗᵢ[ℂ] Ampl (α × β) M.H :=
  LinearIsometryEquiv.refl ℂ (Ampl (α × β) M.H)

/-- Two vectors of an extension are equal if their components are. -/
theorem expand_ext (e : α × β → ℂ) {v w : (M.expand e).H}
    (h : ∀ p, M.ampl e v p = M.ampl e w p) : v = w :=
  (M.ampl e).injective (PiLp.ext h)

/-- The first player's operators of an extension act on the first register. -/
theorem expand_π_πA_apply (e : α × β → ℂ) (X : Matrix α α 𝒜) (v : (M.expand e).H)
    (p : α × β) :
    M.ampl e ((M.expand e).π ((M.expand e).πA X) v) p =
      ∑ a, M.π (M.πA (X p.1 a)) (M.ampl e v (a, p.2)) := by
  show toCLM ((liftLeft (X.map M.πA)).map M.π) (M.ampl e v) p = _
  rw [toCLM_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single p.2]
  · rw [map_apply, liftLeft_apply, if_pos rfl, map_apply]
  · intro b _ hb
    rw [map_apply, liftLeft_apply, if_neg (Ne.symm hb), map_zero, _root_.zero_apply]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The second player's operators of an extension act on the second register. -/
theorem expand_π_πB_apply (e : α × β → ℂ) (Y : Matrix β β ℬ) (v : (M.expand e).H)
    (p : α × β) :
    M.ampl e ((M.expand e).π ((M.expand e).πB Y) v) p =
      ∑ b, M.π (M.πB (Y p.2 b)) (M.ampl e v (p.1, b)) := by
  show toCLM ((liftRight (Y.map M.πB)).map M.π) (M.ampl e v) p = _
  rw [toCLM_apply, Fintype.sum_prod_type, Finset.sum_eq_single p.1]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_apply, liftRight_apply, if_pos rfl, map_apply]
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [map_apply, liftRight_apply, if_neg (Ne.symm ha), map_zero, _root_.zero_apply]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem expand_ψ_apply (e : α × β → ℂ) (p : α × β) :
    M.ampl e (M.expand e).ψ p = e p • M.ψ := rfl

/-! ## An inert ancilla -/

/-- The vector `e ⊗ v` of the `ℓ²` sum. -/
def tensorLeft (e : α × β → ℂ) : M.H →ₗ[ℂ] Ampl (α × β) M.H where
  toFun v := WithLp.toLp 2 fun p => e p • v
  map_add' v w := by
    ext p
    simp only [PiLp.add_apply, smul_add]
  map_smul' c v := by
    ext p
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_comm (e p) c v]

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
@[simp]
theorem tensorLeft_apply (e : α × β → ℂ) (v : M.H) (p : α × β) :
    M.tensorLeft e v p = e p • v := rfl

omit [DecidableEq α] [DecidableEq β] in
theorem norm_tensorLeft (e : α × β → ℂ) (v : M.H) : ‖M.tensorLeft e v‖ = ‖evec e‖ * ‖v‖ := by
  have h : ‖M.tensorLeft e v‖ ^ 2 = (‖evec e‖ * ‖v‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, evec, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [tensorLeft_apply, norm_smul, mul_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 h

/-- `v ↦ e ⊗ v`, an isometry into the extension for a unit vector `e`. -/
def ancillaIsometry (e : α × β → ℂ) (he : ‖evec e‖ = 1) : M.H →ₗᵢ[ℂ] (M.expand e).H :=
  (M.ampl e).symm.toLinearIsometry.comp
    { toLinearMap := M.tensorLeft e
      norm_map' := fun v => by
        show ‖M.tensorLeft e v‖ = ‖v‖
        rw [norm_tensorLeft, he, one_mul] }

@[simp]
theorem ampl_ancillaIsometry (e : α × β → ℂ) (he : ‖evec e‖ = 1) (v : M.H) :
    M.ampl e (M.ancillaIsometry e he v) = M.tensorLeft e v := rfl

/-- **An inert ancilla** in the unit vector `e`: `M` into its extension, the players' operators
acting as `X ⊗ 1`. It carries the state of `M` to the state of the extension. -/
def inert (e : α × β → ℂ) (he : ‖evec e‖ = 1) : LocalIsometry M (M.expand e) where
  W := M.ancillaIsometry e he
  ΦA := diagHom
  ΦB := diagHom
  intertwineA a v := by
    refine M.expand_ext e fun p => ?_
    rw [diagHom_apply, expand_π_πA_apply, ampl_ancillaIsometry, Finset.sum_eq_single p.1]
    · rw [diagonal_apply_eq, tensorLeft_apply, ampl_ancillaIsometry, tensorLeft_apply, map_smul]
    · intro a' _ ha'
      rw [diagonal_apply_ne _ (Ne.symm ha'), map_zero, map_zero, _root_.zero_apply]
    · intro h
      exact absurd (Finset.mem_univ _) h
  intertwineB b v := by
    refine M.expand_ext e fun p => ?_
    rw [diagHom_apply, expand_π_πB_apply, ampl_ancillaIsometry, Finset.sum_eq_single p.2]
    · rw [diagonal_apply_eq, tensorLeft_apply, ampl_ancillaIsometry, tensorLeft_apply, map_smul]
    · intro b' _ hb'
      rw [diagonal_apply_ne _ (Ne.symm hb'), map_zero, map_zero, _root_.zero_apply]
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem inert_W_ψ (e : α × β → ℂ) (he : ‖evec e‖ = 1) :
    (M.inert e he).W M.ψ = (M.expand e).ψ := rfl

@[simp]
theorem inert_ΦA (e : α × β → ℂ) (he : ‖evec e‖ = 1) (a : 𝒜) :
    (M.inert e he).ΦA a = diagonal fun _ => a := rfl

@[simp]
theorem inert_ΦB (e : α × β → ℂ) (he : ‖evec e‖ = 1) (b : ℬ) :
    (M.inert e he).ΦB b = diagonal fun _ => b := rfl

/-! ## Relabelling the registers -/

/-- The isometry of the extensions relabelling the registers along `f` and `g`. -/
def relabelIsometry (e : α × β → ℂ) (e' : α' × β' → ℂ) (f : α' ≃ α) (g : β' ≃ β) :
    (M.expand e).H →ₗᵢ[ℂ] (M.expand e').H :=
  (M.ampl e').symm.toLinearIsometry.comp
    ((amplReindex (H := M.H) (f.prodCongr g)).comp (M.ampl e).toLinearIsometry)

@[simp]
theorem ampl_relabelIsometry (e : α × β → ℂ) (e' : α' × β' → ℂ) (f : α' ≃ α) (g : β' ≃ β)
    (v : (M.expand e).H) (p : α' × β') :
    M.ampl e' (M.relabelIsometry e e' f g v) p = M.ampl e v (f p.1, g p.2) := rfl

/-- **A relabelling of the registers**, along bijections `f` and `g`, from the extension in `e`
to the extension in the relabelled vector `e'`. -/
def relabel (e : α × β → ℂ) (e' : α' × β' → ℂ) (f : α' ≃ α) (g : β' ≃ β) :
    LocalIsometry (M.expand e) (M.expand e') where
  W := M.relabelIsometry e e' f g
  ΦA := submatrixHom f
  ΦB := submatrixHom g
  intertwineA a v := by
    refine M.expand_ext e' fun p => ?_
    rw [submatrixHom_apply, expand_π_πA_apply, ampl_relabelIsometry, expand_π_πA_apply]
    exact Fintype.sum_equiv f _ _ fun a' => by
      rw [submatrix_apply, ampl_relabelIsometry]
  intertwineB b v := by
    refine M.expand_ext e' fun p => ?_
    rw [submatrixHom_apply, expand_π_πB_apply, ampl_relabelIsometry, expand_π_πB_apply]
    exact Fintype.sum_equiv g _ _ fun b' => by
      rw [submatrix_apply, ampl_relabelIsometry]

theorem relabel_W_ψ (e : α × β → ℂ) (e' : α' × β' → ℂ) (f : α' ≃ α) (g : β' ≃ β)
    (he : ∀ p, e' p = e (f p.1, g p.2)) :
    (M.relabel e e' f g).W (M.expand e).ψ = (M.expand e').ψ := by
  refine M.expand_ext e' fun p => ?_
  show M.ampl e' (M.relabelIsometry e e' f g (M.expand e).ψ) p = _
  rw [ampl_relabelIsometry, expand_ψ_apply, expand_ψ_apply, he]

@[simp]
theorem relabel_ΦA (e : α × β → ℂ) (e' : α' × β' → ℂ) (f : α' ≃ α) (g : β' ≃ β)
    (a : Matrix α α 𝒜) : (M.relabel e e' f g).ΦA a = a.submatrix f f := rfl

@[simp]
theorem relabel_ΦB (e : α × β → ℂ) (e' : α' × β' → ℂ) (f : α' ≃ α) (g : β' ≃ β)
    (b : Matrix β β ℬ) : (M.relabel e e' f g).ΦB b = b.submatrix g g := rfl

/-! ## Associativity -/

/-- The isometry of an extension of an extension onto the extension by the product
registers. -/
def assocIsometry (e : α × β → ℂ) (e' : α' × β' → ℂ) (e'' : (α' × α) × (β' × β) → ℂ) :
    ((M.expand e).expand e').H →ₗᵢ[ℂ] (M.expand e'').H :=
  (M.ampl e'').symm.toLinearIsometry.comp
    ((amplReindex (H := M.H) (Equiv.prodProdProdComm α' α β' β)).comp
      ((amplUncurry (ι := α' × β') (κ := α × β) (H := M.H)).comp
        ((LinearIsometryEquiv.piLpCongrRight 2 fun _ : α' × β' => M.ampl e).toLinearIsometry.comp
          ((M.expand e).ampl e').toLinearIsometry)))

@[simp]
theorem ampl_assocIsometry (e : α × β → ℂ) (e' : α' × β' → ℂ) (e'' : (α' × α) × (β' × β) → ℂ)
    (v : ((M.expand e).expand e').H) (q : (α' × α) × (β' × β)) :
    M.ampl e'' (M.assocIsometry e e' e'' v) q =
      M.ampl e ((M.expand e).ampl e' v (q.1.1, q.2.1)) (q.1.2, q.2.2) := rfl

/-- **Associativity**: the extension in `e'` of the extension in `e` into the extension by the
product registers, in any vector `e''` that is the product of the two. -/
def assoc (e : α × β → ℂ) (e' : α' × β' → ℂ) (e'' : (α' × α) × (β' × β) → ℂ) :
    LocalIsometry ((M.expand e).expand e') (M.expand e'') where
  W := M.assocIsometry e e' e''
  ΦA := compHom
  ΦB := compHom
  intertwineA a v := by
    refine M.expand_ext e'' fun q => ?_
    rw [expand_π_πA_apply, ampl_assocIsometry, (M.expand e).expand_π_πA_apply e' a v,
      map_sum, WithLp.ofLp_sum, Finset.sum_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [expand_π_πA_apply]
    rfl
  intertwineB b v := by
    refine M.expand_ext e'' fun q => ?_
    rw [expand_π_πB_apply, ampl_assocIsometry, (M.expand e).expand_π_πB_apply e' b v,
      map_sum, WithLp.ofLp_sum, Finset.sum_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [expand_π_πB_apply]
    rfl

theorem assoc_W_ψ (e : α × β → ℂ) (e' : α' × β' → ℂ) (e'' : (α' × α) × (β' × β) → ℂ)
    (he : ∀ q, e'' q = e' (q.1.1, q.2.1) * e (q.1.2, q.2.2)) :
    (M.assoc e e' e'').W ((M.expand e).expand e').ψ = (M.expand e'').ψ := by
  refine M.expand_ext e'' fun q => ?_
  show M.ampl e'' (M.assocIsometry e e' e'' ((M.expand e).expand e').ψ) q = _
  rw [ampl_assocIsometry, expand_ψ_apply, map_smul, PiLp.smul_apply, expand_ψ_apply,
    expand_ψ_apply, he, mul_smul]

@[simp]
theorem assoc_ΦA (e : α × β → ℂ) (e' : α' × β' → ℂ) (e'' : (α' × α) × (β' × β) → ℂ)
    (a : Matrix α' α' (Matrix α α 𝒜)) : (M.assoc e e' e'').ΦA a = compHom a := rfl

@[simp]
theorem assoc_ΦB (e : α × β → ℂ) (e' : α' × β' → ℂ) (e'' : (α' × α) × (β' × β) → ℂ)
    (b : Matrix β' β' (Matrix β β ℬ)) : (M.assoc e e' e'').ΦB b = compHom b := rfl

/-! ## Exchanging the players -/

/-- The isometry of the exchanged extension onto the extension of the exchanged model. -/
def swapIsometry (e : α × β → ℂ) (e' : β × α → ℂ) :
    (M.expand e).swap.H →ₗᵢ[ℂ] (M.swap.expand e').H :=
  (M.swap.ampl e').symm.toLinearIsometry.comp
    ((amplReindex (H := M.H) (Equiv.prodComm β α)).comp (M.ampl e).toLinearIsometry)

@[simp]
theorem ampl_swapIsometry (e : α × β → ℂ) (e' : β × α → ℂ) (v : (M.expand e).swap.H)
    (p : β × α) : M.swap.ampl e' (M.swapIsometry e e' v) p = M.ampl e v p.swap := rfl

/-- **The exchange of the players**: the exchanged extension into the extension of the exchanged
model, in the exchanged vector. -/
def swapExpand (e : α × β → ℂ) (e' : β × α → ℂ) :
    LocalIsometry (M.expand e).swap (M.swap.expand e') where
  W := M.swapIsometry e e'
  ΦA := NonUnitalStarAlgHom.id ℂ _
  ΦB := NonUnitalStarAlgHom.id ℂ _
  intertwineA b v := by
    refine M.swap.expand_ext e' fun p => ?_
    show M.swap.ampl e' ((M.swap.expand e').π ((M.swap.expand e').πA b)
        (M.swapIsometry e e' v)) p =
      M.swap.ampl e' (M.swapIsometry e e' ((M.expand e).π ((M.expand e).πB b) v)) p
    rw [expand_π_πA_apply]
    exact (M.expand_π_πB_apply e b v p.swap).symm
  intertwineB a v := by
    refine M.swap.expand_ext e' fun p => ?_
    show M.swap.ampl e' ((M.swap.expand e').π ((M.swap.expand e').πB a)
        (M.swapIsometry e e' v)) p =
      M.swap.ampl e' (M.swapIsometry e e' ((M.expand e).π ((M.expand e).πA a) v)) p
    rw [expand_π_πB_apply]
    exact (M.expand_π_πA_apply e a v p.swap).symm

theorem swapExpand_W_ψ (e : α × β → ℂ) (e' : β × α → ℂ) (he : ∀ p, e' p = e p.swap) :
    (M.swapExpand e e').W (M.expand e).swap.ψ = (M.swap.expand e').ψ := by
  refine M.swap.expand_ext e' fun p => ?_
  show M.ampl e (M.expand e).ψ p.swap = M.swap.ampl e' (M.swap.expand e').ψ p
  rw [expand_ψ_apply, expand_ψ_apply, he]
  rfl

end BipartiteModel

end MIPRE

end
end


