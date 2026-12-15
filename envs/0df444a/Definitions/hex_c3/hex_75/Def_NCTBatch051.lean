-- Prove2me | Definitions.hex_c3.hex_75.Def_NCTBatch051
-- name    : NCTBatch051
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:11:35.368379+00:00
-- url     : https://prove2.me/theorems/c375daba-fa20-564c-ba89-d14f603d2855
-- title:
--   Linear measurements and changes of game coordinates
-- statement:
--   Fourier expansion expresses the observables of a linear-map measurement in terms of its outcomes. A change in how players read questions transports a synchronous strategy. The associated commutation relations compare the measurements used on different types of questions.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Introspection/TypeGraph.lean
--   Companion modules in the same revision include MIPRE.Foundations.Introspection.LinearMeasurement, MIPRE.Foundations.SyncPushQ, MIPRE.Foundations.Introspection.Types, MIPRE.Foundations.Introspection.Twirl, MIPRE.Foundations.Introspection.Commutation.

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype
import Definitions.hex_69.hex_6a.Def_NCTBatch034
import Definitions.hex_06.hex_b2.Def_NCTBatch038
import Definitions.hex_f4.hex_19.Def_NCTSof02
import Definitions.hex_13.hex_38.Def_NCTSof03
import Definitions.hex_94.hex_aa.Def_NCTSof01

/- MIPRE.Foundations.Introspection.LinearMeasurement -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-!
# Fourier formulas for a linear-map measurement

The two identities of `lem:pauli-linear-fourier`, in characteristic two. The
formulas hold for either Weyl family, and more generally for any operator family
with its Fourier-defined spectral operators. Orthogonality is the actual dot
product perpendicular subspace, not a canonical direct-sum complement.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Weyl Classical

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {n : ℕ}

local instance : CharP F 2 := charP_of_injective_algebraMap' (ZMod 2) 2

/-- Restrict the trace character to a linear subspace, viewed over the binary field. -/
def subspaceTrace (S : Submodule F (Fin n → F)) (c : Fin n → F) :
    S →ₗ[ZMod 2] ZMod 2 :=
  (trDotL c).comp (S.subtype.restrictScalars (ZMod 2))

@[simp] theorem subspaceTrace_apply (S : Submodule F (Fin n → F)) (c : Fin n → F) (v : S) :
    subspaceTrace S c v = trDot v.1 c := rfl

/-- The trace annihilator of an `F`-subspace is its ordinary dot-product perpendicular. -/
theorem subspaceTrace_eq_zero_iff (S : Submodule F (Fin n → F)) (c : Fin n → F) :
    subspaceTrace S c = 0 ↔ c ∈ CL.perp S := by
  rw [CL.mem_perp]
  constructor
  · intro h y hy
    by_contra hne
    apply trMulL_ne_zero (x := dotF y c) hne
    ext r
    change Algebra.trace (ZMod 2) F (r * dotF y c) = 0
    have he := LinearMap.congr_fun h ⟨r • y, S.smul_mem r hy⟩
    simpa only [subspaceTrace_apply, LinearMap.zero_apply, trDot_smul] using he
  · intro h
    ext v
    change Algebra.trace (ZMod 2) F (∑ i, v.1 i * c i) = 0
    rw [h v.1 v.2, map_zero]

/-- Character cancellation on a subspace. -/
theorem sum_subspace_sign (S : Submodule F (Fin n → F)) (c : Fin n → F) :
    (∑ v : S, sgn (trDot v.1 c)) =
      if c ∈ CL.perp S then (Fintype.card S : ℂ) else 0 := by
  classical
  by_cases hc : c ∈ CL.perp S
  · rw [if_pos hc]
    have hzero := (subspaceTrace_eq_zero_iff S c).mpr hc
    have he (v : S) : trDot v.1 c = 0 := LinearMap.congr_fun hzero v
    simp only [he, sgn_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · rw [if_neg hc]
    exact sum_sgn_linear (subspaceTrace S c) (mt (subspaceTrace_eq_zero_iff S c).mp hc)

/-- On a fiber, every trace character perpendicular to the kernel is constant. -/
theorem trDot_eq_of_same_fiber (L : (Fin n → F) →ₗ[F] (Fin n → F))
    {v x y : Fin n → F} (hv : v ∈ CL.perp L.ker) (hxy : L x = L y) :
    trDot v x = trDot v y := by
  have hk : x - y ∈ L.ker := by simp [LinearMap.mem_ker, map_sub, hxy]
  have hdot := (CL.mem_perp.mp hv) (x - y) hk
  have ht : trDot (x - y) v = 0 := by rw [trDot, hdot, map_zero]
  have hchar : x - y = x + y := by
    ext i
    exact CharTwo.sub_eq_add _ _
  rw [hchar, trDot_add_left] at ht
  rw [trDot_comm v x, trDot_comm v y]
  exact CharTwo.add_eq_zero.mp ht

/-- Pick a preimage only to state the Fourier coefficients; this is not an executable choice. -/
def linearPreimage (L : (Fin n → F) →ₗ[F] (Fin n → F)) (a : Fin n → F) : Fin n → F :=
  if h : ∃ x, L x = a then h.choose else 0

theorem linearPreimage_image (L : (Fin n → F) →ₗ[F] (Fin n → F)) (x : Fin n → F) :
    L (linearPreimage L (L x)) = L x := by
  have hx : ∃ y, L y = L x := ⟨x, rfl⟩
  rw [linearPreimage, dif_pos hx]
  exact hx.choose_spec

/-- Expand an allowed Pauli operator in the projectors of the linear-map measurement. -/
theorem linear_measurement_fourier
    (w : (Fin n → F) → Matrix (Fin n → F) (Fin n → F) ℂ)
    (L : (Fin n → F) →ₗ[F] (Fin n → F)) (v : Fin n → F) (hv : v ∈ CL.perp L.ker) :
    w v = ∑ a : Fin n → F, sgn (trDot v (linearPreimage L a)) • synOf w L a := by
  rw [eq_sum_proj (w := w) v]
  have hc (e : Fin n → F) : trDot v e = trDot v (linearPreimage L (L e)) :=
    trDot_eq_of_same_fiber L hv (linearPreimage_image L e).symm
  simp_rw [synOf, Finset.smul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun e (_ : e ∈ (univ : Finset (Fin n → F))) => mem_univ (L e))
      (fun e => sgn (trDot v e) • proj w e)]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro e he
  rw [hc, (Finset.mem_filter.mp he).2]

/-- Recover the projector on a fiber by averaging only over the kernel's perpendicular. -/
theorem linear_measurement_fourier_inverse
    (w : (Fin n → F) → Matrix (Fin n → F) (Fin n → F) ℂ)
    (L : (Fin n → F) →ₗ[F] (Fin n → F)) (x : Fin n → F) :
    (Fintype.card (CL.perp L.ker) : ℂ)⁻¹ •
      ∑ v : CL.perp L.ker, sgn (trDot v.1 x) • w v.1 = synOf w L (L x) := by
  classical
  have hcard : (Fintype.card (CL.perp L.ker) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := CL.perp L.ker)).ne'
  have he (z : Fin n → F) : x + z ∈ CL.perp (CL.perp L.ker) ↔ L z = L x := by
    rw [CL.perp_perp, LinearMap.mem_ker, map_add]
    exact (Weyl.add_eq_zero_iff_vec _ _).trans eq_comm
  rw [Finset.sum_congr rfl fun v (_ : v ∈ univ) => by
    rw [eq_sum_proj (w := w) v.1, Finset.smul_sum]]
  rw [Finset.sum_comm]
  simp_rw [smul_smul, ← sgn_add, ← trDot_add_right]
  rw [Finset.sum_congr rfl fun z (_ : z ∈ univ) => by
    rw [← Finset.sum_smul, sum_subspace_sign]]
  simp only [he]
  rw [Finset.smul_sum]
  unfold synOf
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : L z = L x
  · rw [if_pos hz, smul_smul, inv_mul_cancel₀ hcard, one_smul, if_pos hz]
  · rw [if_neg hz, zero_smul, smul_zero, if_neg hz]

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.SyncPushQ -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Playing a synchronous strategy through a reading of the questions

The honest strategy of a compiled game often measures an old strategy at a question computed from
the new one, and post-processes the outcome with a map that may depend on the new question. For
answer reduction (AR-4 of `planning/answer-reduction.md`) the old game is the oracularized one:
each player measures at the oracularized question its seed's oracle half determines, and answers
the low-degree encoding of the outcome that its PCP question asks for.

`SyncStrategy.pushQ` is that strategy: at a new question `x'`, the operator for `a'` is the sum
of the old operators at `g x'` over the outcomes `f x'` sends to `a'`. It is projective because
distinct old outcomes are orthogonal.

* `isPCC_pushQ` — it is PCC when the old one is, provided every new pair of positive weight is
  read as an old pair of positive weight.
* `value_pushQ_eq_one` — it has value `1` when the old strategy's operators for a rejected pair
  at a pair of positive weight multiply to zero, and every old pair accepted there (with both
  old answers accepted against themselves wherever that pair is asked) is read as an accepted
  new pair.

This generalizes `SyncStrategy.pushTo` of `MIPRE/Foundations/OracularTyped` (the case of the
identity reading and an answer map independent of the question), but proves value `1` rather
than monotonicity, which is what a question-dependent answer map allows.
-/

namespace MIPRE

open Finset

namespace SyncStrategy

variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A] {G : SynchronousGame X A}

/-- The measurement played at `x'`: the old measurement at `g x'`, its outcomes pushed forward
along `f x'`. -/
noncomputable def pushQMeas (S : SyncStrategy G) {X' A' : Type*} [Fintype A'] [DecidableEq A']
    (g : X' → X) (f : X' → A → A') :
    ProjectiveMeasurement X' A' (Matrix (Fin S.d) (Fin S.d) ℂ) where
  M x' a' := ∑ u ∈ univ.filter fun u => f x' u = a', S.P.M (g x') u
  selfAdjoint x' a' := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun u _ => S.P.selfAdjoint (g x') u
  projective x' a' := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    refine Finset.sum_eq_single_of_mem u hu ?_ |>.trans (S.P.projective (g x') u)
    intro v _ hvu
    exact S.orthogonal (g x') (Ne.symm hvu)
  normalized x' := by
    rw [Finset.sum_fiberwise_of_maps_to (fun u _ => mem_univ (f x' u))]
    exact S.P.normalized (g x')

/-- **The strategy read through `g` and `f`**, on another synchronous game. -/
noncomputable def pushQ (S : SyncStrategy G) {X' A' : Type*} [Fintype X'] [Fintype A']
    [DecidableEq A'] (G' : SynchronousGame X' A') (g : X' → X) (f : X' → A → A') :
    SyncStrategy G' :=
  ⟨S.d, S.d_pos, S.pushQMeas g f⟩

/-- **The read strategy is PCC** when the old one is and pairs of positive weight are read as
pairs of positive weight. -/
theorem isPCC_pushQ {S : SyncStrategy G} (hS : S.IsPCC) {X' A' : Type*} [Fintype X']
    [Fintype A'] [DecidableEq A'] (G' : SynchronousGame X' A') (g : X' → X)
    (f : X' → A → A') (hμ : ∀ x' y', 0 < G'.μ x' y' → 0 < G.μ (g x') (g y')) :
    (S.pushQ G' g f).IsPCC := by
  intro x' y' hxy a' b'
  change (∑ a ∈ univ.filter fun a => f x' a = a', S.P.M (g x') a) *
      (∑ b ∈ univ.filter fun b => f y' b = b', S.P.M (g y') b)
    = (∑ b ∈ univ.filter fun b => f y' b = b', S.P.M (g y') b) *
      (∑ a ∈ univ.filter fun a => f x' a = a', S.P.M (g x') a)
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
    hS (g x') (g y') (hμ x' y' hxy) a b

/-- **The read strategy has value `1`.** The old strategy's operators for a rejected pair at a
pair of positive weight multiply to zero (`hZ`, the strong form of value `1` that a PCC
strategy of value `1` has, e.g. `SeededGame.oracleOp_mul_eq_zero`). Every new pair `(x', y')`
of positive weight is read as an old pair of positive weight, and an old answer pair accepted
there — with each answer also accepted against itself at its own question, when that pair has
positive weight — is read as an accepted new pair. -/
theorem value_pushQ_eq_one (S : SyncStrategy G) {X' A' : Type*} [Fintype X'] [Fintype A']
    [DecidableEq A'] (G' : SynchronousGame X' A') (g : X' → X) (f : X' → A → A')
    (hZ : ∀ x y, 0 < G.μ x y → ∀ a b, G.D x y a b = false → S.P.M x a * S.P.M y b = 0)
    (h : ∀ x' y', 0 < G'.μ x' y' → 0 < G.μ (g x') (g y') ∧ ∀ a b,
      (0 < G.μ (g x') (g x') → G.D (g x') (g x') a a = true) →
      (0 < G.μ (g y') (g y') → G.D (g y') (g y') b b = true) →
      G.D (g x') (g y') a b = true → G'.D x' y' (f x' a) (f y' b) = true) :
    (S.pushQ G' g f).value = 1 := by
  rw [value_eq_tracialValue]
  refine tracialValue_eq_one_of_re_eq_zero G' _ _ ?_
  intro x' y' hxy a' b' hrej
  obtain ⟨hμ, hacc⟩ := h x' y' hxy
  have hprod : (S.pushQ G' g f).P.M x' a' * (S.pushQ G' g f).P.M y' b' = 0 := by
    change (∑ a ∈ univ.filter fun a => f x' a = a', S.P.M (g x') a) *
      (∑ b ∈ univ.filter fun b => f y' b = b', S.P.M (g y') b) = 0
    rw [Finset.sum_mul_sum]
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
    have ha' := (Finset.mem_filter.1 ha).2
    have hb' := (Finset.mem_filter.1 hb).2
    by_cases hA : 0 < G.μ (g x') (g x') ∧ G.D (g x') (g x') a a = false
    · have h0 : S.P.M (g x') a = 0 := by
        rw [← S.P.projective (g x') a]
        exact hZ _ _ hA.1 a a hA.2
      rw [h0, Matrix.zero_mul]
    by_cases hB : 0 < G.μ (g y') (g y') ∧ G.D (g y') (g y') b b = false
    · have h0 : S.P.M (g y') b = 0 := by
        rw [← S.P.projective (g y') b]
        exact hZ _ _ hB.1 b b hB.2
      rw [h0, Matrix.mul_zero]
    by_cases hD : G.D (g x') (g y') a b = true
    · have := hacc a b (fun hp => by simpa [hp] using hA) (fun hp => by simpa [hp] using hB) hD
      rw [ha', hb', hrej] at this
      exact absurd this Bool.false_ne_true
    · exact hZ _ _ hμ a b (by simpa using hD)
  rw [hprod, normalizedTrace_apply, Matrix.trace_zero, mul_zero, Complex.zero_re]

end SyncStrategy

end MIPRE

end

/- MIPRE.Foundations.Introspection.Types -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/







section

/-! # The introspection question types

The source's type set consists of the Pauli types and two copies of
`Introspect`, `Sample`, `Read`, and `Hide₁, ..., Hideℓ`. The Pauli type is a
parameter so the foundational construction can be instantiated with the
concrete Pauli test without importing a Background module.
-/

namespace MIPRE.Introspection

/-- The additional tests, before specifying the original player's role. -/
inductive AuxType (ℓ : ℕ)
  | introspect
  | sample
  | read
  /-- `k : Fin ℓ` represents the paper's hiding level `k + 1`. -/
  | hide (k : Fin ℓ)
  deriving DecidableEq, Fintype

namespace AuxType

/-- Three fixed tests followed by the hiding levels. -/
def equivOption (ℓ : ℕ) : AuxType ℓ ≃ Option (Option (Option (Fin ℓ))) where
  toFun
    | .introspect => none
    | .sample => some none
    | .read => some (some none)
    | .hide k => some (some (some k))
  invFun
    | none => .introspect
    | some none => .sample
    | some (some none) => .read
    | some (some (some k)) => .hide k
  left_inv t := by cases t <;> rfl
  right_inv t := by rcases t with _ | (_ | (_ | k)) <;> rfl

/-- There are exactly `ℓ + 3` auxiliary types for either original player. -/
theorem card (ℓ : ℕ) : Fintype.card (AuxType ℓ) = ℓ + 3 := by
  rw [Fintype.card_congr (equivOption ℓ)]
  simp

/-- The auxiliary type's binary code, with the three fixed tags first. -/
def toNat {ℓ : ℕ} : AuxType ℓ → ℕ
  | .introspect => 0
  | .sample => 1
  | .read => 2
  | .hide k => k.val + 3

/-- Out-of-range hiding labels are rejected by the decoder. -/
def ofNat (ℓ : ℕ) : ℕ → Option (AuxType ℓ)
  | 0 => some .introspect
  | 1 => some .sample
  | 2 => some .read
  | k + 3 => if h : k < ℓ then some (.hide ⟨k, h⟩) else none

@[simp] theorem ofNat_toNat {ℓ : ℕ} (t : AuxType ℓ) : ofNat ℓ t.toNat = some t := by
  cases t with
  | introspect => rfl
  | sample => rfl
  | read => rfl
  | hide k => simp [toNat, ofNat, k.isLt]

instance {ℓ : ℕ} : Cost.SizedEncoding (AuxType ℓ) where
  encode t := Cost.encode t.toNat
  decode d := (Cost.decode d : Option ℕ).bind (ofNat ℓ)
  decode_encode t := by simp [Cost.SizedEncoding.decode_encode]

/-- The tag encoding has logarithmic size in the number of hiding levels. -/
theorem esize_le {ℓ : ℕ} (t : AuxType ℓ) :
    Cost.esize t ≤ 4 * Nat.size (ℓ + 3) + 1 := by
  have ht : t.toNat ≤ ℓ + 3 := by cases t <;> simp only [toNat] <;> omega
  exact (Cost.esize_nat_le t.toNat).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.size_le_size ht)) 1)

end AuxType

/-- Pauli types together with the introspection tests for the two original players. -/
abbrev QuestionType (PauliType : Type*) (ℓ : ℕ) := PauliType ⊕ (AuxType ℓ × Bool)

namespace QuestionType

variable {PauliType : Type*} {ℓ : ℕ}

abbrev pauli (p : PauliType) : QuestionType PauliType ℓ := .inl p
abbrev introspect (w : Bool) : QuestionType PauliType ℓ := .inr (.introspect, w)
abbrev sample (w : Bool) : QuestionType PauliType ℓ := .inr (.sample, w)
abbrev read (w : Bool) : QuestionType PauliType ℓ := .inr (.read, w)
abbrev hide (w : Bool) (k : Fin ℓ) : QuestionType PauliType ℓ := .inr (.hide k, w)

/-- Introspection contributes exactly `2ℓ + 6` vertices. -/
theorem card [Fintype PauliType] (ℓ : ℕ) :
    Fintype.card (QuestionType PauliType ℓ) = Fintype.card PauliType + 2 * ℓ + 6 := by
  simp only [QuestionType, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, AuxType.card]
  omega

/-- The paper's 26 Pauli types give `2ℓ + 32` introspection types. -/
theorem card_of_pauli_card [Fintype PauliType] (h : Fintype.card PauliType = 26) (ℓ : ℕ) :
    Fintype.card (QuestionType PauliType ℓ) = 2 * ℓ + 32 := by
  rw [card, h]
  omega

/-- A type exists independently of the Pauli type set and of the number of hiding levels. -/
instance : Nonempty (QuestionType PauliType ℓ) := ⟨introspect false⟩

section Encoding

open Cost

variable [SizedEncoding PauliType]

/-- A single bit distinguishes Pauli labels from role-tagged auxiliary labels. -/
def toData : QuestionType PauliType ℓ → Data
  | .inl p => .cons (encode false) (encode p)
  | .inr t => .cons (encode true) (encode t)

def ofData : Data → Option (QuestionType PauliType ℓ)
  | .nil => none
  | .cons tag payload => (decode tag : Option Bool).bind fun b =>
      if b then (decode payload : Option (AuxType ℓ × Bool)).map Sum.inr
      else (decode payload : Option PauliType).map Sum.inl

@[simp] theorem ofData_toData (t : QuestionType PauliType ℓ) : ofData (toData t) = some t := by
  cases t <;> simp [toData, ofData, SizedEncoding.decode_encode]

instance : SizedEncoding (QuestionType PauliType ℓ) where
  encode := toData
  decode := ofData
  decode_encode := ofData_toData

/-- The complete encoding of an auxiliary type has logarithmic size in `ℓ`. -/
theorem esize_aux_le (t : AuxType ℓ) (w : Bool) :
    esize (.inr (t, w) : QuestionType PauliType ℓ) ≤ 4 * Nat.size (ℓ + 3) + 9 := by
  have ht := AuxType.esize_le t
  have hw : esize w ≤ 3 := Data.size_ofBool w
  change 3 + (esize t + esize w + 1) + 1 ≤ _
  omega

end Encoding

end QuestionType
end MIPRE.Introspection

end

/- MIPRE.Foundations.Introspection.Twirl -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Exact Pauli twirling on a field-linear subspace -/

noncomputable section

namespace MIPRE.Introspection

open Finset Weyl Classical

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {n : ℕ}

def twirlX (K : Submodule F (Fin n → F)) (M : Matrix (Fin n → F) (Fin n → F) ℂ) :
    Matrix (Fin n → F) (Fin n → F) ℂ :=
  (Fintype.card K : ℂ)⁻¹ • ∑ v : K, wX v.1 * M * wX v.1

def twirlZ (K : Submodule F (Fin n → F)) (M : Matrix (Fin n → F) (Fin n → F) ℂ) :
    Matrix (Fin n → F) (Fin n → F) ℂ :=
  (Fintype.card K : ℂ)⁻¹ • ∑ v : K, wZ v.1 * M * wZ v.1

theorem conjugate_wZ_by_wX (v u : Fin n → F) :
    wX v * wZ u * wX v = sgn (trDot v u) • wZ u := by
  rw [wX_mul_wZ, Matrix.smul_mul, mul_assoc, wX_mul_self, mul_one]

theorem conjugate_wX_by_wZ (v u : Fin n → F) :
    wZ v * wX u * wZ v = sgn (trDot v u) • wX u := by
  rw [mul_assoc, wX_mul_wZ, Matrix.mul_smul, ← mul_assoc, wZ_mul_self, one_mul,
    trDot_comm u v]

/-- The `X(K)` twirl retains exactly those `Z` operators in the dot-product annihilator. -/
theorem twirlX_wZ (K : Submodule F (Fin n → F)) (u : Fin n → F) :
    twirlX K (wZ u) = if u ∈ CL.perp K then wZ u else 0 := by
  have hcard : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := K)).ne'
  unfold twirlX
  simp_rw [conjugate_wZ_by_wX]
  rw [← Finset.sum_smul, sum_subspace_sign]
  by_cases hu : u ∈ CL.perp K
  · rw [if_pos hu, smul_smul, inv_mul_cancel₀ hcard, one_smul, if_pos hu]
  · rw [if_neg hu, zero_smul, smul_zero, if_neg hu]

/-- The dual `Z(K)` twirl has the same annihilator criterion. -/
theorem twirlZ_wX (K : Submodule F (Fin n → F)) (u : Fin n → F) :
    twirlZ K (wX u) = if u ∈ CL.perp K then wX u else 0 := by
  have hcard : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := K)).ne'
  unfold twirlZ
  simp_rw [conjugate_wX_by_wZ]
  rw [← Finset.sum_smul, sum_subspace_sign]
  by_cases hu : u ∈ CL.perp K
  · rw [if_pos hu, smul_smul, inv_mul_cancel₀ hcard, one_smul, if_pos hu]
  · rw [if_neg hu, zero_smul, smul_zero, if_neg hu]

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.Commutation -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Commutation of the sampling and hiding measurements -/

noncomputable section

namespace MIPRE.Introspection

open Finset Weyl Classical

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {n : ℕ}

theorem synOf_eq_zero_of_not_mem_range
    (w : (Fin n → F) → Matrix (Fin n → F) (Fin n → F) ℂ)
    (L : (Fin n → F) →ₗ[F] (Fin n → F)) (a : Fin n → F) (ha : a ∉ L.range) :
    synOf w L a = 0 := by
  apply Finset.sum_eq_zero
  intro e he
  exact (ha ⟨e, (Finset.mem_filter.mp he).2⟩).elim

theorem commute_matrix_smul {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (h : Commute A B) (c d : ℂ) : Commute (c • A) (d • B) := by
  change (c • A) * (d • B) = (d • B) * (c • A)
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [h.eq, mul_comm c d]

/-- The perpendicular-kernel inclusion makes every sampling projector commute with every
hiding projector, including zero projectors at outcomes outside the ranges. -/
theorem linear_measurements_commute
    (L R : (Fin n → F) →ₗ[F] (Fin n → F)) (hLR : CL.perp R.ker ≤ L.ker)
    (a b : Fin n → F) : Commute (synOf wZ L a) (synOf wX R b) := by
  by_cases ha : a ∈ L.range
  swap
  · rw [synOf_eq_zero_of_not_mem_range _ L a ha]
    exact Commute.zero_left _
  by_cases hb : b ∈ R.range
  swap
  · rw [synOf_eq_zero_of_not_mem_range _ R b hb]
    exact Commute.zero_right _
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  rw [← linear_measurement_fourier_inverse wZ L x, ← linear_measurement_fourier_inverse wX R y]
  apply commute_matrix_smul
  apply Commute.sum_left
  intro v _
  apply Commute.sum_right
  intro u _
  apply commute_matrix_smul
  have hp : trDot u.1 v.1 = 0 := by
    rw [trDot, (CL.mem_perp.mp v.2) u.1 (hLR u.2), map_zero]
  exact (wX_mul_wZ_of_eq u.1 v.1 hp).symm

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.TypeGraph -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The introspection type graph

The graph of `introspection.tex`, Figure `fig:type-graph-intro`: the Pauli
subgraph, two chains from Pauli-X through hiding levels to Read, two chains
from Pauli-Z through Sample and Introspect to Read, the cross-introspection
edge, and a loop at every vertex. The construction uses only the Pauli graph
and its two distinguished vertices; no rigidity conclusion is assumed.
-/

namespace MIPRE.Introspection.TypeGraph

open QuestionType Finset

variable {PauliType : Type*} [DecidableEq PauliType] {ℓ : ℕ}

set_option linter.unusedSectionVars false

/-- One orientation of each edge drawn in the source figure. -/
def oriented (E : PauliType → PauliType → Bool) (X Z : PauliType) :
    QuestionType PauliType ℓ → QuestionType PauliType ℓ → Bool
  | .inl p, .inl q => E p q
  | .inl p, .inr (.hide k, _) => decide (p = X ∧ k.val = 0)
  | .inl p, .inr (.sample, _) => decide (p = Z)
  | .inr (.hide k, w), .inr (.hide k', w') => decide (w = w' ∧ k.val + 1 = k'.val)
  | .inr (.hide k, w), .inr (.read, w') => decide (w = w' ∧ k.val + 1 = ℓ)
  | .inr (.sample, w), .inr (.introspect, w') => decide (w = w')
  | .inr (.introspect, w), .inr (.read, w') => decide (w = w')
  | .inr (.introspect, w), .inr (.introspect, w') => decide (w ≠ w')
  | _, _ => false

/-- The graph is undirected and has a self-loop at every type. -/
def adj (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (t u : QuestionType PauliType ℓ) : Bool :=
  decide (t = u) || oriented E X Z t u || oriented E X Z u t

/-- Propositional adjacency, for the graph sampler and finite detyping theorem. -/
abbrev Adj (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (t u : QuestionType PauliType ℓ) : Prop := adj E X Z t u = true

theorem adj_symm (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (t u : QuestionType PauliType ℓ) : adj E X Z t u = adj E X Z u t := by
  simp only [adj, eq_comm]
  ac_rfl

/-- Adjacency has the exact symmetry needed by graph detyping. -/
theorem symmetric (E : PauliType → PauliType → Bool) (X Z : PauliType) :
    ∀ t u : QuestionType PauliType ℓ, Adj E X Z t u → Adj E X Z u t := by
  intro t u h
  change adj E X Z u t = true
  rw [adj_symm]
  exact h

@[simp] theorem adj_self (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (t : QuestionType PauliType ℓ) : adj E X Z t t = true := by simp [adj]

/-- A symmetric reflexive Pauli graph is embedded without adding any Pauli edge. -/
theorem adj_pauli (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (hE : ∀ p q, E p q = E q p) (hloop : ∀ p, E p p = true) (p q : PauliType) :
    adj (ℓ := ℓ) E X Z (pauli p) (pauli q) = E p q := by
  by_cases h : p = q
  · subst q; simp [hloop]
  · simp [adj, oriented, h, ← hE p q]

/-- The Pauli-X vertex starts both hiding chains. -/
theorem adj_pauliX_hide_first (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (hℓ : 0 < ℓ) (w : Bool) : adj E X Z (pauli X) (hide w ⟨0, hℓ⟩) = true := by
  simp [adj, oriented]

/-- Consecutive hiding levels for one original player are connected. -/
theorem adj_hide_next (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (w : Bool) (k k' : Fin ℓ) (h : k.val + 1 = k'.val) :
    adj E X Z (hide w k) (hide w k') = true := by simp [adj, oriented, h]

/-- The last hiding level connects to that player's Read type. -/
theorem adj_hide_read (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (w : Bool) (k : Fin ℓ) (h : k.val + 1 = ℓ) :
    adj E X Z (hide w k) (read w) = true := by simp [adj, oriented, h]

/-- Pauli-Z connects to each Sample type. -/
theorem adj_pauliZ_sample (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (w : Bool) : adj (ℓ := ℓ) E X Z (pauli Z) (sample w) = true := by simp [adj, oriented]

/-- Each Sample type is checked against the corresponding introspection. -/
theorem adj_sample_introspect (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (w : Bool) : adj (ℓ := ℓ) E X Z (sample w) (introspect w) = true := by simp [adj, oriented]

/-- Each Read type is checked against the corresponding introspection. -/
theorem adj_introspect_read (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (w : Bool) : adj (ℓ := ℓ) E X Z (introspect w) (read w) = true := by simp [adj, oriented]

/-- The cross-introspection edge is where the original verifier is tested. -/
theorem adj_cross_introspect (E : PauliType → PauliType → Bool) (X Z : PauliType) :
    adj (ℓ := ℓ) E X Z (introspect false) (introspect true) = true := by simp [adj, oriented]

/-- The only edge between different original-player roles is cross-introspection. -/
theorem adj_different_roles_iff (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (t u : AuxType ℓ) (w w' : Bool) (hw : w ≠ w') :
    adj E X Z (.inr (t, w)) (.inr (u, w')) = true ↔
      t = .introspect ∧ u = .introspect := by
  cases t <;> cases u <;> simp [adj, oriented, hw, Ne.symm hw]

/-- There are exactly two kinds of edges from the Pauli graph into the auxiliary tests. -/
theorem adj_pauli_aux_iff (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (p : PauliType) (t : AuxType ℓ) (w : Bool) :
    adj E X Z (pauli p) (.inr (t, w)) = true ↔
      (p = X ∧ ∃ k : Fin ℓ, t = .hide k ∧ k.val = 0) ∨ (p = Z ∧ t = .sample) := by
  cases t <;> simp [adj, oriented]

/-- Within the hiding tests the graph has precisely same-role consecutive edges and loops. -/
theorem adj_hide_hide_iff (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (w w' : Bool) (k k' : Fin ℓ) :
    adj E X Z (hide w k) (hide w' k') = true ↔
      w = w' ∧ (k = k' ∨ k.val + 1 = k'.val ∨ k'.val + 1 = k.val) := by
  simp only [adj, oriented, Bool.or_eq_true, decide_eq_true_eq, Sum.inr.injEq,
    Prod.mk.injEq, AuxType.hide.injEq]
  have hw : w = w' ↔ w' = w := eq_comm
  tauto

variable [Fintype PauliType]

/-- The actual ordered edge set used by the typed game's distribution. -/
def edges (E : PauliType → PauliType → Bool) (X Z : PauliType) (ℓ : ℕ) :=
  CL.Graph.edges (Adj (ℓ := ℓ) E X Z)

/-- Every introspection graph is nonempty, even with no hiding levels. -/
theorem edges_nonempty (E : PauliType → PauliType → Bool) (X Z : PauliType) (ℓ : ℕ) :
    (edges E X Z ℓ).Nonempty := by
  refine ⟨(introspect false, introspect false), ?_⟩
  simp [edges, CL.Graph.edges, Adj]

/-- In particular, the source's 26-type Pauli test gives the factor `16^(2ℓ + 32)`. -/
theorem detyping_factor_of_pauli_card (h : Fintype.card PauliType = 26) (ℓ : ℕ) :
    (16 : ℝ) ^ Fintype.card (QuestionType PauliType ℓ) = (16 : ℝ) ^ (2 * ℓ + 32) := by
  rw [QuestionType.card_of_pauli_card h]

end MIPRE.Introspection.TypeGraph

end


