-- Prove2me | Definitions.hex_f3.hex_67.Def_NCTBatch239
-- name    : NCTBatch239
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:58:11.404529+00:00
-- url     : https://prove2.me/theorems/f3677261-e853-5baf-bf17-dccbbd50ab5b
-- title:
--   Typed questions and Pauli constraints of the introspection verifier
-- statement:
--   The verifier description assigns types and lengths to the questions of the introspection game. Programs generate the linear constraints that check the corresponding Pauli outcomes.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/Tailored/Intro/LpIntroData.lean
--   Companion modules in the same revision include MIPRE.Background.Tailored.Intro.Typed, MIPRE.Background.Tailored.Intro.PauliConsProg.

import Definitions.hex_46.hex_c5.Def_NCTBatch233
import Definitions.hex_75.hex_5f.Def_NCTBatch235
import Definitions.hex_48.hex_27.Def_NCTBatch212
import Definitions.hex_cf.hex_77.Def_NCTBatch232
import Definitions.hex_82.hex_0a.Def_NCTBatch199
import Definitions.hex_ac.hex_a4.Def_NCTBatch126
import Definitions.hex_55.hex_55.Def_NCTBatch171
import Definitions.hex_1a.hex_89.Def_NCTBatch222

/- MIPRE.Background.Tailored.Intro.Typed -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/







section

/-!
# The typed tailored data of the introspection verifier

The constraints of the tailored presentation of the introspection verifier, label by label
(`consL`), and their reading (`consL_iff`): at an ordered pair of labels, the constraints hold
of two answers of the labels' lengths exactly when the readable conditions hold at both and the
kernel's semantic check (`AuxiliaryQuotient.check`, the hypothesis of `program_complete` and the
conclusion of `program_sound`) accepts the two answers read off the layout (`parsedT`):

* at two Pauli labels, the Pauli basis test (`PauliCons.pauliCons`);
* at two auxiliary labels, `auxPair`, with the input's split and constraints read off the
  input verifier `T` through the normal form verifier `V` it is presented by;
* at a Pauli label and an auxiliary one, in either order, the readable condition of the
  auxiliary answer and the two Pauli clauses: the `Z` answer is the projection of the sampled
  register (readable), and the first hiding level agrees with the `X` answer
  (`PauliHide.pauliHideCons`).
-/

namespace MIPRE.Tailored.Intro.Typed

open Cost CL MIPRE.SAT MIPRE.Introspection MIPRE.QLD MIPRE.Tailored.Intro.PauliCons
open MIPRE.Tailored.Intro.PauliHide Classical

variable (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) (j : ℕ)
  (hm : 2 ^ j ∣ Fintype.card (shoupBinField k hk).carrier) (R : ℕ) {n : ℕ}
  (T : TailoredVerifier 7) (V : Verifier 7) (hs : V.sampler.dim (2 ^ n) ≤ 2 ^ 2 ^ j * k)

/-- The register length. -/
abbrev Q : ℕ := 2 ^ 2 ^ j * k

/-- The CL functions of the auxiliary questions. -/
noncomputable abbrev L : Bool → CL.CLFun 𝔽₂ (Fin (Q k j)) 7 := AuxiliaryDecision.padded V hs

/-- The input's readable split. -/
noncomputable abbrev sR : AuxType 7 × Bool → BitStr → ℕ := srcSplitR T V hs

/-- The input's linear split. -/
noncomputable abbrev sL : AuxType 7 × Bool → BitStr → ℕ := srcSplitL T V hs

/-- The input's constraints at the two Introspect registers. -/
noncomputable def srcCons (ya yb aR bR : BitStr) : List BitStr :=
  T.consOf (2 ^ n) (srcQuestion V hs (.introspect, false) ya)
    (srcQuestion V hs (.introspect, true) yb) aR bR

/-- The prefix condition of the kernel's prefix scan, at the register of a Read or Hide
answer. -/
def prefixOK : AuxType 7 × Bool → BitStr → Prop
  | (.hide i, w), y => ∃ x, ((L k j V hs w).truncate i.val).eval x =
      (L k j V hs w).outputPrefix i.val (ofBits (Q k j) y)
  | (.read, w), y => ∃ x, ((L k j V hs w).truncate (7 - 1)).eval x =
      (L k j V hs w).outputPrefix (7 - 1) (ofBits (Q k j) y)
  | _, _ => True

/-- The readable condition at an auxiliary register: the input's answer fits the cutoff, the
prefix condition, and an Introspect register is a source output. -/
def G (t : AuxType 7 × Bool) (y : BitStr) : Prop :=
  srcFits R (sR k j T V hs) (sL k j T V hs) t y ∧ prefixOK k j V hs t y ∧
    (t.1 = .introspect → SourceCompiler.InSource (V.sampler.dim (2 ^ n)) y)

/-- The Pauli answer read off its bits. -/
noncomputable abbrev pDec (p : Ty) (a : BitStr) : QLD.Answer (shoupBinField k hk).carrier (2 ^ j) 1 :=
  DecisionKernel.Answer.pauliDecode (shoupBinField k hk) (2 ^ j) (.inl p) a

/-- The kernel's projection of a Pauli answer. -/
noncomputable abbrev proj : QLD.Answer (shoupBinField k hk).carrier (2 ^ j) 1 → Fin (Q k j) → 𝔽₂ :=
  DecisionKernel.Answer.pauliProject (shoupSelfDualNormalBasis k hk hodd)

variable (kg : ∀ S : Finset (Fin (Q k j)), CL.RegLinear 𝔽₂ S → List (Fin (Q k j) → 𝔽₂))

/-- The directed clauses from a Pauli label to an auxiliary one: the `Z` answer against a
Sample register, a readable condition, and the `X` answer against the first hiding level. -/
noncomputable def pauliDir (p : Ty) (t : AuxType 7 × Bool) (aR bR : BitStr) : List BitStr :=
  (if p = .pauli .Z ∧ t.1 = .sample then
    guardCons (decide (proj k hk hodd j (pDec k hk j (.pauli .Z) aR) =
      ofBits (Q k j) (win bR 0 (Q k j)))) (pauliLen (2 ^ j) k p + auxLen (Q k j) R t.1)
  else []) ++
  (if p = .pauli .X ∧ t.1 = .hide 0 then pauliHideCons k hk hodd j (L k j V hs t.2)
    (kg _ (CLChecks.stageLinear (L k j V hs t.2) 0 0)) else [])

/-- The constraints from a Pauli label to an auxiliary one. -/
noncomputable def pauliAux (p : Ty) (t : AuxType 7 × Bool) (aR bR : BitStr) : List BitStr :=
  if G k j R T V hs t (win bR 0 (Q k j)) then pauliDir k hk hodd j R V hs kg p t aR bR
  else [rejectConstraint (pauliLen (2 ^ j) k p + auxLen (Q k j) R t.1)]

/-- The constraints at an ordered pair of labels, from the two question payloads `x, y` and the
two readable answers, before the length check. -/
noncomputable def consRaw : DecisionKernel.Label → DecisionKernel.Label → BitStr → BitStr →
    BitStr → BitStr → List BitStr
  | .inl p, .inl q, x, y, aR, bR => pauliCons k hk hodd j hm p q x y aR bR
  | .inr t, .inr u, _, _, aR, bR =>
      auxPair (Q k j) R (sR k j T V hs) (sL k j T V hs) (L k j V hs) (G k j R T V hs) kg
        (srcCons k j T V hs) t u aR bR
  | .inl p, .inr t, _, _, aR, bR => pauliAux k hk hodd j R T V hs kg p t aR bR
  | .inr t, .inl p, _, _, aR, bR =>
      (pauliAux k hk hodd j R T V hs kg p t bR aR).map
        (swapCon (auxLen (Q k j) R t.1) (pauliLen (2 ^ j) k p))

/-- The number of readable bits of a label. -/
def lenR : DecisionKernel.Label → ℕ
  | .inl p => pauliLenR k (2 ^ j) p
  | .inr t => auxLenR (Q k j) R t.1

/-- The number of bits of a label. -/
def len : DecisionKernel.Label → ℕ
  | .inl p => pauliLen (2 ^ j) k p
  | .inr t => auxLen (Q k j) R t.1

/-- **The constraints at an ordered pair of labels**, from the two question payloads `x, y`
and the two readable answers: none unless the readable answers have the labels' readable
lengths (as they always do in the game). -/
noncomputable def consL (u v : DecisionKernel.Label) (x y aR bR : BitStr) : List BitStr :=
  if aR.length = lenR k j R u ∧ bR.length = lenR k j R v then
    consRaw k hk hodd j hm R T V hs kg u v x y aR bR
  else []

theorem lenR_le_len (t : DecisionKernel.Label) : lenR k j R t ≤ len k j R t := by
  rcases t with p | ⟨t, w⟩
  · simp only [lenR, len, PauliCons.pauliLenR]
    split_ifs <;> omega
  · cases t <;> simp [lenR, len, auxLenR, auxLen] <;> omega

/-- The kernel's parsed answer read off the bits at a label. -/
noncomputable def parsedT : (t : DecisionKernel.Label) → BitStr →
    ParsedAnswer (Fin (Q k j) → 𝔽₂) (Verifier.Answers R)
      (QLD.Answer (shoupBinField k hk).carrier (2 ^ j) 1)
  | .inl p, a => .pauli (pDec k hk j p a)
  | .inr t, a => parsed (Q k j) R (sR k j T V hs) (sL k j T V hs) t a

/-- The readable condition at a label. -/
def readOK : DecisionKernel.Label → BitStr → Prop
  | .inl _, _ => True
  | .inr t, a => G k j R T V hs t (win a 0 (Q k j))

/-! ## The Pauli-to-auxiliary constraints -/

theorem eq_win3 {Q : ℕ} {b : BitStr} (h : b.length = 3 * Q) :
    b = win b 0 Q ++ win b Q Q ++ win b (2 * Q) Q := by
  have h3 : win b (2 * Q) Q = (b.drop Q).drop Q := by
    rw [win, List.drop_drop, List.take_of_length_le (by simp; omega)]
    congr 1; omega
  rw [h3, win, win, List.drop_zero, List.append_assoc, List.take_append_drop,
    List.take_append_drop]

variable {k hk hodd j R T V hs kg} in
/-- **The constraints from a Pauli label to an auxiliary one**: the readable condition at the
auxiliary register and the kernel's directed check. -/
theorem pauliAux_iff (hkg : KerGens (Q k j) kg) (D : (Fin (Q k j) → 𝔽₂) →
      (Fin (Q k j) → 𝔽₂) → Verifier.Answers R → Verifier.Answers R → Bool)
    (p : Ty) (t : AuxType 7 × Bool) (a b : BitStr)
    (ha : a.length = pauliLen (2 ^ j) k p) (hb : b.length = auxLen (Q k j) R t.1) :
    (∀ c ∈ pauliAux k hk hodd j R T V hs kg p t (a.take (pauliLenR k (2 ^ j) p))
        (b.take (auxLenR (Q k j) R t.1)), Satisfies c (a ++ b ++ [true])) ↔
      G k j R T V hs t (win b 0 (Q k j)) ∧
        AuxiliaryQuotient.directed (L k j V hs) (.pauli .X) (.pauli .Z) (proj k hk hodd j) D
          (.inl p) (.inr t) (.pauli (pDec k hk j p a))
          (parsed (Q k j) R (sR k j T V hs) (sL k j T V hs) t b) = true := by
  rw [pauliAux, win_take (by have := auxLenR_add_le (Q := Q k j) (R := R) t.1; omega)]
  by_cases hg : G k j R T V hs t (win b 0 (Q k j))
  swap
  · rw [if_neg hg]
    simp only [hg, false_and, iff_false]
    intro h
    exact not_satisfies_rejectConstraint _ _ (h _ (List.mem_singleton_self _))
  rw [if_pos hg]
  simp only [hg, true_and]
  obtain ⟨t, w⟩ := t
  rw [pauliDir, forall_mem_append]
  cases t with
  | sample =>
    by_cases hp : p = .pauli .Z
    · subst hp
      simp only [and_self, ↓reduceIte, reduceCtorEq, and_false, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, and_true, guardCons_iff, decide_eq_true_eq]
      simp only [AuxiliaryQuotient.directed, ↓reduceIte, decide_eq_true_eq, parsed, reg,
        win_take (show 0 + Q k j ≤ auxLenR (Q k j) R .sample by simp [auxLenR])]
      rw [List.take_of_length_le (by simp [pauliLenR, pauliRead, ha])]
    · simp [hp, AuxiliaryQuotient.directed, parsed]
  | hide i =>
    simp only [auxLen] at hb
    by_cases hp : p = .pauli .X ∧ i = 0
    · obtain ⟨rfl, rfl⟩ := hp
      simp only [reduceCtorEq, and_false, ↓reduceIte, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, and_self, true_and]
      simp only [AuxiliaryQuotient.directed, Fin.val_zero, and_self, ↓reduceIte,
        decide_eq_true_eq, parsed, reg]
      conv_lhs => rw [eq_win3 hb]
      exact pauliHideCons_iff k hk hodd j _ _ (hkg _ _).1 (hkg _ _).2 a _ _ _ ha
        (length_win (by omega)) (length_win (by omega)) (length_win (by omega))
    · have hp' : ¬(p = .pauli .X ∧ AuxType.hide i = AuxType.hide (0 : Fin 7)) := by
        simpa using hp
      simp only [hp', ↓reduceIte, reduceCtorEq, and_false, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, and_self, true_iff]
      simp only [AuxiliaryQuotient.directed, parsed]
      split_ifs with h
      · exact absurd ⟨h.1, Fin.ext h.2⟩ hp
      · rfl
  | introspect => simp [AuxiliaryQuotient.directed]
  | read => simp [AuxiliaryQuotient.directed]

/-! ## All the constraints -/

/-- How the normal form verifier `V` accepts at index `2^n`: as the tailored input `T` does,
on questions of the sampler's length (`TailoredVerifier.ofTNFVT_accepts_iff`). -/
def AcceptsAsInput (n : ℕ) : Prop :=
  ∀ xs ys a b : BitStr, xs.length = V.sampler.dim (2 ^ n) → ys.length = V.sampler.dim (2 ^ n) →
    (V.decider.Accepts (2 ^ n) xs ys a b ↔
      a.length = T.lenOf (2 ^ n) xs false + T.lenOf (2 ^ n) xs true ∧
      b.length = T.lenOf (2 ^ n) ys false + T.lenOf (2 ^ n) ys true ∧
      ∀ c ∈ T.consOf (2 ^ n) xs ys (a.take (T.lenOf (2 ^ n) xs false))
        (b.take (T.lenOf (2 ^ n) ys false)), Satisfies c (a ++ b ++ [true]))

omit [NeZero k] in
variable {k j R T V hs} in
theorem hD_of_acceptsAsInput (h : AcceptsAsInput T V n) (ya yb : BitStr) (_ : ya.length = Q k j)
    (_ : yb.length = Q k j) (α β : Verifier.Answers R) :
    DecisionKernel.finiteSourcePredicate V hs (ofBits (Q k j) ya) (ofBits (Q k j) yb) α β = true ↔
      α.1.length = sR k j T V hs (.introspect, false) ya + sL k j T V hs (.introspect, false) ya ∧
      β.1.length = sR k j T V hs (.introspect, true) yb + sL k j T V hs (.introspect, true) yb ∧
      ∀ c ∈ srcCons k j T V hs ya yb (α.1.take (sR k j T V hs (.introspect, false) ya))
        (β.1.take (sR k j T V hs (.introspect, true) yb)), Satisfies c (α.1 ++ β.1 ++ [true]) := by
  simp only [DecisionKernel.finiteSourcePredicate, AuxiliaryDecision.sourcePredicate,
    decide_eq_true_eq]
  exact h _ _ _ _ (length_toBits _) (length_toBits _)

omit [NeZero k] in
variable {k j T V hs} in
theorem hS_split (w : Bool) (y z : BitStr)
    (h : ofBits (Q k j) y = (L k j V hs w).eval (ofBits (Q k j) z)) :
    sR k j T V hs (.introspect, w) y = sR k j T V hs (.sample, w) z ∧
      sL k j T V hs (.introspect, w) y = sL k j T V hs (.sample, w) z := by
  simp [sR, sL, srcSplitR, srcSplitL, srcQuestion, h]

theorem fits_parsed {PA : Type*} {Q' R' : ℕ} {sR' sL' : AuxType 7 × Bool → BitStr → ℕ}
    (t : AuxType 7 × Bool) (a : BitStr) :
    TypedPredicate.fits (PauliType := Ty) (.inr t)
      (parsed Q' R' sR' sL' t a : ParsedAnswer _ _ PA) = true := by
  obtain ⟨t, w⟩ := t
  cases t <;> rfl

@[simp] theorem fits_pauli {F ι PA A : Type*} [Field F] [Fintype ι] [DecidableEq ι] {ℓ : ℕ}
    (p : Ty) (a : PA) :
    TypedPredicate.fits (ℓ := ℓ) (.inl p) (.pauli a : ParsedAnswer (ι → F) A PA) = true := rfl

theorem directed_inr_inl {PA A : Type*} {Q' : ℕ} (L' : Bool → CL.CLFun 𝔽₂ (Fin Q') 7)
    (X Z : Ty) (pr : PA → Fin Q' → 𝔽₂)
    (D : (Fin Q' → 𝔽₂) → (Fin Q' → 𝔽₂) → A → A → Bool) (t : AuxType 7 × Bool) (p : Ty)
    (a b : ParsedAnswer (Fin Q' → 𝔽₂) A PA) :
    AuxiliaryQuotient.directed L' X Z pr D (.inr t) (.inl p) a b = true := by
  obtain ⟨t, w⟩ := t
  cases t <;> cases a <;> cases b <;> rfl

variable {k hk hodd j hm R T V hs kg} in
/-- **The constraints at an ordered pair of labels**, read: for answers of the labels' lengths,
they hold exactly when the readable conditions hold at both answers and the kernel's semantic
check accepts the two answers read off the layout. -/
theorem consL_iff (hkg : KerGens (Q k j) kg) (hacc : AcceptsAsInput T V n)
    (u v : DecisionKernel.Label) (x y a b : BitStr) (ha : a.length = len k j R u)
    (hb : b.length = len k j R v) :
    (∀ c ∈ consL k hk hodd j hm R T V hs kg u v x y (a.take (lenR k j R u))
        (b.take (lenR k j R v)), Satisfies c (a ++ b ++ [true])) ↔
      readOK k j R T V hs u a ∧ readOK k j R T V hs v b ∧
        AuxiliaryQuotient.check (L k j V hs) (.pauli .X) (.pauli .Z) (proj k hk hodd j)
          (DecisionKernel.finiteSourcePredicate (R := R) V hs)
          (DecisionKernel.finitePauliCheck k hk hodd j hm x y) u v
          (parsedT k hk j R T V hs u a) (parsedT k hk j R T V hs v b) = true := by
  have hla : (a.take (lenR k j R u)).length = lenR k j R u := by
    rw [List.length_take, ha]; exact min_eq_left (lenR_le_len k j R u)
  have hlb : (b.take (lenR k j R v)).length = lenR k j R v := by
    rw [List.length_take, hb]; exact min_eq_left (lenR_le_len k j R v)
  rw [consL, if_pos ⟨hla, hlb⟩]
  simp only [AuxiliaryQuotient.check, Bool.and_eq_true]
  rcases u with p | t <;> rcases v with q | u <;> simp only [lenR, len] at ha hb ⊢
  · -- two Pauli labels
    rw [consRaw, pauliCons_iff k hk hodd j hm p q x y a b ha hb]
    simp only [readOK, parsedT, TypedPredicate.fits, Sum.inl.injEq, true_and, and_true,
      AuxiliaryQuotient.directed, DecisionKernel.finitePauliCheck]
    constructor
    · intro h
      refine ⟨?_, h⟩
      split_ifs with hpq
      · subst hpq
        simp only [QLD.accepts, QLD.subtests, Bool.and_eq_true, questionOfBits_ty,
          ↓reduceIte, decide_eq_true_eq] at h
        simp only [ParsedAnswer.pauli.injEq, decide_eq_true_eq]
        exact h.2
      · rfl
    · exact fun h => h.2
  · -- a Pauli label, then an auxiliary one
    rw [consRaw, pauliAux_iff hkg (DecisionKernel.finiteSourcePredicate (R := R) V hs) p u a b ha hb]
    simp only [readOK, parsedT, fits_parsed, fits_pauli, reduceCtorEq, ↓reduceIte,
      true_and, directed_inr_inl, and_true]
  · -- an auxiliary label, then a Pauli one
    rw [consRaw, forall_swapCon_iff ha hb,
      pauliAux_iff hkg (DecisionKernel.finiteSourcePredicate (R := R) V hs) q t b a hb ha]
    simp only [readOK, parsedT, fits_parsed, fits_pauli, reduceCtorEq, ↓reduceIte,
      true_and, directed_inr_inl]
  · -- two auxiliary labels
    rw [consRaw, auxPair_iff (Ty.pauli .X) (Ty.pauli .Z) (proj k hk hodd j) (fun _ _ h => h.1) hkg
      (hD_of_acceptsAsInput (hs := hs) hacc) (hS_split (T := T)) (fun _ _ => ⟨rfl, rfl⟩) ha hb]
    have ea : parsedT k hk j R T V hs (.inr t) a =
        parsed (Q k j) R (sR k j T V hs) (sL k j T V hs) t a := rfl
    have eb : parsedT k hk j R T V hs (.inr u) b =
        parsed (Q k j) R (sR k j T V hs) (sL k j T V hs) u b := rfl
    rw [ea, eb]
    simp only [readOK, fits_parsed, Sum.inr.injEq, true_and, and_true]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, ⟨?_, h4⟩, h5⟩
      split_ifs with htu
      · simp only [decide_eq_true_eq]
        exact h3 htu
      · rfl
    · rintro ⟨h1, h2, ⟨h3, h4⟩, h5⟩
      refine ⟨h1, h2, fun htu => ?_, h4, h5⟩
      simpa [htu] using h3

end MIPRE.Tailored.Intro.Typed

end

/- MIPRE.Background.Tailored.Intro.PauliConsProg -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Programs for the Pauli clauses of the tailored introspection verifier

The `Z`-basis guard of `Typed.pauliDir` compares the kernel's projection of the readable `Z`
answer with a register of the Sample answer. `zGuardProg` decides it in polynomial time from
the kernel's parameter triple, the readable answer and the register: it runs the kernel's full
answer program (`QLD.PauliBinaryProgram.fullAnswer`), whose second output is the projection's
bits, and compares them with the register cut or padded to the same length.
`zGuardProg_eq` is its correctness at answers of the label's length.

`pauliConsProg` computes the Pauli basis test's constraints `PauliCons.pauliCons` from the
parameter triple, `Q = 2^(2^j) k` in unary (the constraints have up to `2Q + 1` bits, more than
a polynomial in the questions alone), and the two labelled question payloads. It follows the
kernel's own route (`PauliBranchProgram.route`): equal labels give the bitwise comparison
(`sameP`, `same_eq`), and rule `r` of `pairTest` gives `r1`, …, `r7`. Every check of
`pairChecks` is affine in the answer bits, so its constraint vector is its value at the unit
vectors (`PauliConsUnit`): the program runs over the unit vectors of the answer bits, decodes
each into the two answers with the kernel's parser, and evaluates the rule's expression with the
kernel's field programs (the line parameter and Horner evaluation, the low-degree table, the
trace probe, bit reads); a field equation contributes the `k` coordinates of its values
(`fieldCons`, by transposition), a bit equation its values (`boolCon`). The question-only
conditions (the point on the line, `γ(ω)`, the Magic Square incidences) are the kernel's own
programs (`memberProg`, `gammaProg`, `magicInfo`, `probeEligible`).

* `rule1`, …, `rule7`: each rule program against its `pairChecks` branch, for either orientation;
* `pauliConsProg_eq`: **the program computes `pauliCons`**, for `j ≤ k` and payloads of length
  `(3·2^j + 3) k` (the kernel's question parser is characterized there).
-/

noncomputable section

namespace MIPRE.Tailored.Intro.PauliConsProg

open Cost Cost.PolyTimeFun MIPRE.SAT MIPRE.Introspection MIPRE.QLD

/-- A bit string cut or padded with zeros to the length of a reference string. -/
def fitTo : PolyTimeFun (BitStr × BitStr) BitStr :=
  Cost.PolyTimeFun.take.comp ((append.comp (snd.pair (replicate.comp
    ((length.comp fst).pair (const false))))).pair (length.comp fst))

theorem fitTo_apply (r z : BitStr) :
    fitTo (r, z) = (z ++ List.replicate r.length false).take r.length := by
  simp [fitTo]

theorem toBits_ofBits_eq_fit (s : ℕ) (z : BitStr) :
    CL.toBits (CL.ofBits s z) = (z ++ List.replicate s false).take s := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [CL.toBits, CL.ofBits, List.getElem_ofFn, List.getElem_take,
    List.getD_eq_getElem?_getD]
  by_cases hi : i < z.length
  · simp only [List.getElem?_eq_getElem hi, List.getElem_append_left hi, Option.getD_some]
    cases z[i] <;> decide
  · simp [List.getElem?_eq_none (show z.length ≤ i by omega),
      List.getElem_append_right (show z.length ≤ i by omega)]

/-- **The `Z`-basis guard**: the projection of the readable `Z` answer is the register. -/
def zGuardProg : PolyTimeFun (PauliSamplerParameters.Parameters × BitStr × BitStr) Bool :=
  ap₂ ArrayProg.eqBits (snd.comp (PauliBinaryProgram.fullAnswer.comp (fst.pair (fst.comp snd))))
    (fitTo.comp ((snd.comp (PauliBinaryProgram.fullAnswer.comp (fst.pair (fst.comp snd)))).pair
      (snd.comp snd)))

/-- **The `Z`-basis guard is decided by `zGuardProg`**, at readable answers of the label's
length. -/
theorem zGuardProg_eq (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) (j : ℕ) (aR z : BitStr)
    (ha : aR.length = pauliLen (2 ^ j) k (.pauli .Z)) :
    zGuardProg ((unary k, unary j, unary (2 ^ j)), aR, z) =
      decide (Typed.proj k hk hodd j (Typed.pDec k hk j (.pauli .Z) aR) =
        CL.ofBits (Typed.Q k j) z) := by
  have hv := (PauliCons.parser_iff_length k hk (.pauli .Z) (2 ^ j) aR).2 ha
  have hraw := DecisionKernel.Answer.rawProject_pauliDecode k hk hodd j (2 ^ j) .Z aR hv
  have hfa := PauliBinaryProgram.fullAnswer_apply (unary k) (unary j) (unary (2 ^ j)) aR
  rw [PauliFullAnswerProgram.program_raw k hk hodd (2 ^ j) .Z aR hv] at hfa
  rw [DecisionKernel.Answer.rawProject, hfa, CL.ofBits_toBits] at hraw
  simp only [zGuardProg, ap₂_apply, comp_apply, pair_apply, fst_apply, snd_apply, hfa,
    fitTo_apply, ArrayProg.eqBits_apply, CL.length_toBits]
  rw [← toBits_ofBits_eq_fit, Typed.proj, Typed.pDec, ← hraw]
  apply decide_eq_decide.2
  constructor
  · intro h
    have := congrArg (CL.ofBits (2 ^ 2 ^ j * k)) h
    simpa only [CL.ofBits_toBits] using this
  · intro h
    rw [h]

/-! ## The Pauli basis test's constraints: the programs -/

section Programs

open PauliStageProgram PauliBooleanProgram PauliBranchProgram FieldQuestionProgram
  FieldLineCheck FieldTableProgram FieldGammaProgram FieldPolynomialProgram MIPRE.LowDegree

/-- The input: parameters, `Q` in unary, and the two labelled question payloads. -/
abbrev PIn : Type := PauliSamplerParameters.Parameters × Unary × (Ty × BitStr) × (Ty × BitStr)

/-- An input and a unit vector of the answer bits. -/
abbrev PPos : Type := PIn × BitStr

def pP : PolyTimeFun PIn PauliSamplerParameters.Parameters := fst
def uK : PolyTimeFun PIn Unary := fst.comp pP
def uM : PolyTimeFun PIn Unary := snd.comp (snd.comp pP)
def uQ : PolyTimeFun PIn Unary := fst.comp snd
def tA : PolyTimeFun PIn Ty := fst.comp (fst.comp (snd.comp snd))
def xA : PolyTimeFun PIn BitStr := snd.comp (fst.comp (snd.comp snd))
def tB : PolyTimeFun PIn Ty := fst.comp (snd.comp (snd.comp snd))
def xB : PolyTimeFun PIn BitStr := snd.comp (snd.comp (snd.comp snd))

/-- The answer length of a label, `pauliLen m k T`, in unary, from `k`, `m` and `2^m k`. -/
def lenBranch : Ty → PolyTimeFun (Unary × Unary × Unary × Ty) Unary
  | .point _ => fst
  | .aline _ => append.comp (fst.pair fst)
  | .dline _ => append.comp ((PauliAnswerProgram.productUnary.comp
      ((fst.comp snd).pair fst)).pair fst)
  | .pauli _ => fst.comp (snd.comp snd)
  | .pairB _ => const (unary 1)
  | .var _ => const (unary 1)
  | .pair => const (unary 2)
  | .con _ => const (unary 3)

def lenProg : PolyTimeFun (Unary × Unary × Unary × Ty) Unary :=
  choose (snd.comp (snd.comp snd)) lenBranch (const [])

def lenA : PolyTimeFun PIn Unary := lenProg.comp (uK.pair (uM.pair (uQ.pair tA)))
def lenB : PolyTimeFun PIn Unary := lenProg.comp (uK.pair (uM.pair (uQ.pair tB)))
def lenN : PolyTimeFun PIn Unary := append.comp (lenA.pair lenB)

def fA : PolyTimeFun PIn Fields := PauliBinaryProgram.fieldsProg.comp (pP.pair xA)
def fB : PolyTimeFun PIn Fields := PauliBinaryProgram.fieldsProg.comp (pP.pair xB)
def rt : PolyTimeFun PIn Route := routeProg.comp (tA.pair tB)
def sw : PolyTimeFun PIn Bool := fst.comp (snd.comp rt)
def bas : PolyTimeFun PIn ℕ := fst.comp (snd.comp (snd.comp rt))
def lF : PolyTimeFun PIn Fields := fst.comp (orientProg.comp (sw.pair (fA.pair fB)))
def rF : PolyTimeFun PIn Fields := snd.comp (orientProg.comp (sw.pair (fA.pair fB)))
def lT : PolyTimeFun PIn Ty := fst.comp (orientProg.comp (sw.pair (tA.pair tB)))
def rT : PolyTimeFun PIn Ty := snd.comp (orientProg.comp (sw.pair (tA.pair tB)))

def ptL : PolyTimeFun PIn (List BitStr) := selectedPoint.comp (bas.pair lF)
def ptR : PolyTimeFun PIn (List BitStr) := selectedPoint.comp (bas.pair rF)
def axisR : PolyTimeFun PIn (List BitStr) := axisDirectionProg.comp (pP.pair (seed.comp rF))
def dirR : PolyTimeFun PIn (List BitStr) := direction.comp rF
def tauA : PolyTimeFun PIn BitStr := parameterProg.comp (uK.pair (ptR.pair (axisR.pair ptL)))
def tauD : PolyTimeFun PIn BitStr := parameterProg.comp (uK.pair (ptR.pair (dirR.pair ptL)))
def memA : PolyTimeFun PIn Bool := memberProg.comp (uK.pair (ptR.pair (axisR.pair ptL)))
def memD : PolyTimeFun PIn Bool := memberProg.comp (uK.pair (ptR.pair (dirR.pair ptL)))
def gamR : PolyTimeFun PIn Bool :=
  gammaProg.comp (uK.pair ((zip.comp ((pointX.comp rF).pair (pointZ.comp rF))).pair
    ((scalarX.comp rF).pair (scalarZ.comp rF))))
def scR : PolyTimeFun PIn BitStr := selectedScalar.comp (bas.pair rF)
def magic : PolyTimeFun PIn (Bool × Bool × ℕ) := (finiteFunction magicInfo).comp (lT.pair rT)
def elig : PolyTimeFun PIn Bool := (finiteFunction probeEligible).comp (lT.pair rT)

/-! ### Reading the unit vector -/

def rowsA : PolyTimeFun PPos (List BitStr) :=
  snd.comp (PauliAnswerProgram.parser.comp ((tA.comp fst).pair ((uM.comp fst).pair
    ((uK.comp fst).pair ((const (unary 1)).pair (take.comp (snd.pair (lenA.comp fst))))))))
def rowsB : PolyTimeFun PPos (List BitStr) :=
  snd.comp (PauliAnswerProgram.parser.comp ((tB.comp fst).pair ((uM.comp fst).pair
    ((uK.comp fst).pair ((const (unary 1)).pair (drop.comp (snd.pair (lenA.comp fst))))))))
def lR : PolyTimeFun PPos (List BitStr) :=
  fst.comp (orientProg.comp ((sw.comp fst).pair (rowsA.pair rowsB)))
def rR : PolyTimeFun PPos (List BitStr) :=
  snd.comp (orientProg.comp ((sw.comp fst).pair (rowsA.pair rowsB)))
def lV : PolyTimeFun PPos BitStr := (nthD [] 0).comp lR

def boolXor : PolyTimeFun (Bool × Bool) Bool := finiteFunction (fun p => xor p.1 p.2)
def bitOf (i : ℕ) (rows : PolyTimeFun PPos (List BitStr)) : PolyTimeFun PPos Bool :=
  PauliBooleanProgram.bitAt.comp ((const i).pair rows)

/-! ### The values at a unit vector -/

def v1 : PolyTimeFun PPos BitStr :=
  BinaryPolynomial.xorBitsProg.comp ((shoupHornerProg.comp ((uK.comp fst).pair
    ((tauA.comp fst).pair rR))).pair lV)
def v2 : PolyTimeFun PPos BitStr :=
  BinaryPolynomial.xorBitsProg.comp ((shoupHornerProg.comp ((uK.comp fst).pair
    ((tauD.comp fst).pair rR))).pair lV)
def v3 : PolyTimeFun PPos BitStr :=
  BinaryPolynomial.xorBitsProg.comp ((tableProg.comp ((uK.comp fst).pair
    ((ptL.comp fst).pair rR))).pair lV)
def v4 : PolyTimeFun PPos Bool :=
  boolXor.comp ((bitOf 0 lR).pair (PauliBooleanProgram.bitAt.comp ((bas.comp fst).pair rR)))
def v5 : PolyTimeFun PPos Bool :=
  boolXor.comp ((probeProg.comp ((uK.comp fst).pair (lV.pair (scR.comp fst)))).pair
    (bitOf 0 rR))
def v6a : PolyTimeFun PPos Bool :=
  parityProg.comp ((bitOf 0 lR).pair ((bitOf 1 lR).pair (bitOf 2 lR)))
def v6b : PolyTimeFun PPos Bool :=
  boolXor.comp ((PauliBooleanProgram.bitAt.comp
    ((snd.comp (snd.comp (magic.comp fst))).pair lR)).pair (bitOf 0 rR))

/-! ### Constraint vectors -/

def units : PolyTimeFun PIn (List BitStr) := BinaryLinear.identityBitsProg.comp lenN

/-- The `k` constraints of a field equation, from its values at the unit vectors. -/
def fieldCons (val : PolyTimeFun PPos BitStr) : PolyTimeFun PIn (List BitStr) :=
  (map (append.comp ((PolyTimeFun.id _).pair (const [false])))).comp
    (BinaryLinear.transposeBitsProg.comp (uK.pair
      ((mapWith (val.comp (snd.pair fst))).comp (units.pair (PolyTimeFun.id _)))))

/-- The constraint of a bit equation, from its values at the unit vectors and its target. -/
def boolCon (val : PolyTimeFun PPos Bool) (target : PolyTimeFun PIn Bool) :
    PolyTimeFun PIn BitStr :=
  append.comp (((mapWith (val.comp (snd.pair fst))).comp (units.pair (PolyTimeFun.id _))).pair
    (cons target (const [])))

def rejectP : PolyTimeFun PIn (List BitStr) :=
  cons (append.comp ((replicate.comp (lenN.pair (const false))).pair (const [true])))
    (const [])

def r1 : PolyTimeFun PIn (List BitStr) := ite memA (fieldCons v1) rejectP
def r2 : PolyTimeFun PIn (List BitStr) := ite memD (fieldCons v2) rejectP
def r3 : PolyTimeFun PIn (List BitStr) := fieldCons v3
def r4 : PolyTimeFun PIn (List BitStr) :=
  ite gamR (const []) (cons (boolCon v4 (const false)) (const []))
def r5 : PolyTimeFun PIn (List BitStr) :=
  ite gamR (const []) (cons (boolCon v5 (const false)) (const []))
def r6 : PolyTimeFun PIn (List BitStr) :=
  ite gamR (ite (fst.comp magic) (cons (boolCon v6a (fst.comp (snd.comp magic)))
    (cons (boolCon v6b (const false)) (const []))) rejectP) (const [])
def r7 : PolyTimeFun PIn (List BitStr) :=
  ite gamR (ite elig (cons (boolCon v5 (const false)) (const [])) rejectP) (const [])

def isRule (r : ℕ) : PolyTimeFun PIn Bool := ap₂ ArrayProg.eqNat (fst.comp rt) (const r)

def sameP : PolyTimeFun PIn (List BitStr) :=
  (mapWith (append.comp ((append.comp (fst.pair fst)).pair (const [false])))).comp
    ((BinaryLinear.identityBitsProg.comp lenA).pair (PolyTimeFun.id _))

/-- **The Pauli basis test's constraints, as a program.** -/
def pauliConsProg : PolyTimeFun PIn (List BitStr) :=
  ite ((finiteFunction fun p : Ty × Ty => decide (p.1 = p.2)).comp (tA.pair tB)) sameP
    (ite (isRule 1) r1 (ite (isRule 2) r2 (ite (isRule 3) r3 (ite (isRule 4) r4
      (ite (isRule 5) r5 (ite (isRule 6) r6 (ite (isRule 7) r7 (const []))))))))

end Programs

/-! ## The Pauli basis test's constraints: correctness -/

section Correct

open PauliStageProgram PauliBooleanProgram PauliBranchProgram FieldQuestionProgram
  FieldLineCheck FieldTableProgram FieldGammaProgram FieldPolynomialProgram MIPRE.LowDegree
  PauliConsUnit PauliCons PauliAnswerProgram
open PauliHideProg (unitV)

theorem range_map_eq_ofFn {α : Type*} (n : ℕ) (g : ℕ → α) :
    (List.range n).map g = List.ofFn fun p : Fin n => g p := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

variable {k : ℕ} {hk : 1 ≤ k}

/-- The unit vectors of the answer bits. -/
theorem units_eq {inp : PIn} {N : ℕ} (hN : lenN inp = unary N) :
    units inp = List.ofFn fun p : Fin N => BinaryLinear.unitBits N p := by
  simp only [units, comp_apply, hN, BinaryLinear.identityBitsProg, congr_apply, length_unary,
    BinaryLinear.identityBits, range_map_eq_ofFn]
  rfl

/-- **Field constraints from unit values.** -/
theorem fieldCons_eq {inp : PIn} {N : ℕ} (hK : uK inp = unary k) (hN : lenN inp = unary N)
    (val : PolyTimeFun PPos BitStr)
    (E : (Fin N → ZMod 2) →ₗ[ZMod 2] (shoupBinField k hk).carrier)
    (hval : ∀ p : Fin N, val (inp, BinaryLinear.unitBits N p) =
      (shoupBinField k hk).toBits (E (unitV p))) :
    fieldCons val inp = (fieldChecks k hk E 0).map LinCheck.toCon := by
  rw [fieldChecks_toCon, toBits_zero]
  simp only [fieldCons, comp_apply, pair_apply, id_apply, mapWith_apply, units_eq hN, hK,
    BinaryLinear.transposeBitsProg_apply, length_unary, BinaryLinear.transposeBits, map_apply,
    List.map_ofFn, Function.comp_def, snd_apply, fst_apply, hval, append_apply, const_apply,
    range_map_eq_ofFn]
  apply congrArg List.ofFn
  funext s
  simp

/-- **A bit constraint from unit values.** -/
theorem boolCon_eq {inp : PIn} {N : ℕ} (hN : lenN inp = unary N) (val : PolyTimeFun PPos Bool)
    (target : PolyTimeFun PIn Bool) (χ : LinCheck N)
    (hval : ∀ p : Fin N, val (inp, BinaryLinear.unitBits N p) =
      BinaryLinear.bit (χ.φ (unitV p)))
    (ht : target inp = BinaryLinear.bit χ.c) :
    boolCon val target inp = χ.toCon := by
  simp only [boolCon, comp_apply, pair_apply, id_apply, mapWith_apply, units_eq hN,
    List.map_ofFn, Function.comp_def, snd_apply, fst_apply, hval, append_apply, cons_apply,
    const_apply, ht]
  rfl

theorem rejectP_eq {inp : PIn} {N : ℕ} (hN : lenN inp = unary N) :
    rejectP inp = [(LinCheck.reject N).toCon] := by
  rw [LinCheck.toCon_reject]
  simp [rejectP, hN, Tailored.rejectConstraint]

/-! ### Reading the unit vectors -/

variable {M : ℕ}

theorem parser_snd_eq (T : Ty) (a : BitStr) (ha : a.length = pauliLen M k T) :
    (parser (T, unary M, unary k, unary 1, a)).2 =
      answerRows (shoupBinField k hk) (decodeBits (shoupBinField k hk) M 1 T a) := by
  obtain ⟨hn, hw, -⟩ := parser_rows_spec T M k 1 a ((parser_iff_length k hk T M a).2 ha)
  rw [decodeBits, answerRows_decodeRows (shoupBinField k hk) (shoupBinField_toBits_ofBits k hk)
    T _ hn hw]

/-- The decoded answers at a unit vector, and what the programs and the checks read of them. -/
theorem pos_facts {inp : PIn} {TA TB : Ty} {LA LB : ℕ} (hK : uK inp = unary k)
    (hM : uM inp = unary M) (hA : tA inp = TA) (hB : tB inp = TB) (hLA : lenA inp = unary LA)
    (hA' : LA = pauliLen M k TA) (hB' : LB = pauliLen M k TB) (p : Fin (LA + LB)) :
    Reads (unitV p) 0 (answerBits (shoupBinField k hk)
        (decodeBits (shoupBinField k hk) M 1 TA ((BinaryLinear.unitBits (LA + LB) p).take LA))) ∧
      Reads (unitV p) LA (answerBits (shoupBinField k hk)
        (decodeBits (shoupBinField k hk) M 1 TB ((BinaryLinear.unitBits (LA + LB) p).drop LA))) ∧
      rowsA (inp, BinaryLinear.unitBits (LA + LB) p) = answerRows (shoupBinField k hk)
        (decodeBits (shoupBinField k hk) M 1 TA ((BinaryLinear.unitBits (LA + LB) p).take LA)) ∧
      rowsB (inp, BinaryLinear.unitBits (LA + LB) p) = answerRows (shoupBinField k hk)
        (decodeBits (shoupBinField k hk) M 1 TB ((BinaryLinear.unitBits (LA + LB) p).drop LA)) := by
  set u := BinaryLinear.unitBits (LA + LB) p
  have hu : u.length = LA + LB := by simp [u, BinaryLinear.unitBits]
  have ht : (u.take LA).length = pauliLen M k TA := by simp [hu]; omega
  have hd : (u.drop LA).length = pauliLen M k TB := by simp [hu]; omega
  have hv : unitV p = bitVec (LA + LB) (u.take LA ++ u.drop LA) := by
    rw [List.take_append_drop, bitVec_unitBits]
  have hN : (u.take LA ++ u.drop LA).length ≤ LA + LB := by simp [hu]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [PauliHide.answerBits_decodeBits_of_length k hk M TA _ ht, hv]
    exact reads_left _ _ hN
  · rw [PauliHide.answerBits_decodeBits_of_length k hk M TB _ hd, hv]
    have := reads_right (u.take LA) (u.drop LA) hN
    rwa [List.length_take, Nat.min_eq_left (by omega)] at this
  · simp only [rowsA, comp_apply, pair_apply, fst_apply, snd_apply, const_apply, take_apply,
      hK, hM, hA, hLA, length_unary]
    exact parser_snd_eq TA _ ht
  · simp only [rowsB, comp_apply, pair_apply, fst_apply, snd_apply, const_apply, drop_apply,
      hK, hM, hB, hLA, length_unary]
    exact parser_snd_eq TB _ hd

/-- The left and right decoded answers at a unit vector (after the route's orientation). -/
abbrev dL (TA TB : Ty) (LA N : ℕ) (s : Bool) (p : Fin N) :
    QLD.Answer (shoupBinField k hk).carrier M 1 :=
  decodeBits (shoupBinField k hk) M 1 (if s then TB else TA)
    (if s then (BinaryLinear.unitBits N p).drop LA else (BinaryLinear.unitBits N p).take LA)

abbrev dR (TA TB : Ty) (LA N : ℕ) (s : Bool) (p : Fin N) :
    QLD.Answer (shoupBinField k hk).carrier M 1 :=
  decodeBits (shoupBinField k hk) M 1 (if s then TA else TB)
    (if s then (BinaryLinear.unitBits N p).take LA else (BinaryLinear.unitBits N p).drop LA)

theorem lr_facts {inp : PIn} {TA TB : Ty} {LA LB : ℕ} {s : Bool} (hK : uK inp = unary k)
    (hM : uM inp = unary M) (hA : tA inp = TA) (hB : tB inp = TB) (hLA : lenA inp = unary LA)
    (hA' : LA = pauliLen M k TA) (hB' : LB = pauliLen M k TB) (hs : sw inp = s)
    (p : Fin (LA + LB)) :
    Reads (unitV p) (if s then LA else 0) (answerBits (shoupBinField k hk)
        (dL (hk := hk) (M := M) TA TB LA _ s p)) ∧
      Reads (unitV p) (if s then 0 else LA) (answerBits (shoupBinField k hk)
        (dR (hk := hk) (M := M) TA TB LA _ s p)) ∧
      lR (inp, BinaryLinear.unitBits (LA + LB) p) =
        answerRows (shoupBinField k hk) (dL (hk := hk) (M := M) TA TB LA _ s p) ∧
      rR (inp, BinaryLinear.unitBits (LA + LB) p) =
        answerRows (shoupBinField k hk) (dR (hk := hk) (M := M) TA TB LA _ s p) := by
  obtain ⟨h1, h2, h3, h4⟩ := pos_facts (hk := hk) hK hM hA hB hLA hA' hB' p
  simp only [lR, rR, comp_apply, pair_apply, fst_apply, snd_apply, orientProg_apply, hs, dL, dR]
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨h1, h2, h3, h4⟩
  · simp only [↓reduceIte]
    exact ⟨h2, h1, h4, h3⟩

/-- The facts of `lr_facts`, with the labels of the two sides named. -/
theorem lr_facts₂ {inp : PIn} {TA TB TL TR : Ty} {LA LB : ℕ} {s : Bool} (hK : uK inp = unary k)
    (hM : uM inp = unary M) (hA : tA inp = TA) (hB : tB inp = TB) (hLA : lenA inp = unary LA)
    (hA' : LA = pauliLen M k TA) (hB' : LB = pauliLen M k TB) (hs : sw inp = s)
    (hTL : (if s then TB else TA) = TL) (hTR : (if s then TA else TB) = TR) (p : Fin (LA + LB)) :
    Reads (unitV p) (if s then LA else 0) (answerBits (shoupBinField k hk)
        (decodeBits (shoupBinField k hk) M 1 TL (if s then
          (BinaryLinear.unitBits (LA + LB) p).drop LA else
            (BinaryLinear.unitBits (LA + LB) p).take LA))) ∧
      Reads (unitV p) (if s then 0 else LA) (answerBits (shoupBinField k hk)
        (decodeBits (shoupBinField k hk) M 1 TR (if s then
          (BinaryLinear.unitBits (LA + LB) p).take LA else
            (BinaryLinear.unitBits (LA + LB) p).drop LA))) ∧
      lR (inp, BinaryLinear.unitBits (LA + LB) p) = answerRows (shoupBinField k hk)
        (decodeBits (shoupBinField k hk) M 1 TL (if s then
          (BinaryLinear.unitBits (LA + LB) p).drop LA else
            (BinaryLinear.unitBits (LA + LB) p).take LA)) ∧
      rR (inp, BinaryLinear.unitBits (LA + LB) p) = answerRows (shoupBinField k hk)
        (decodeBits (shoupBinField k hk) M 1 TR (if s then
          (BinaryLinear.unitBits (LA + LB) p).take LA else
            (BinaryLinear.unitBits (LA + LB) p).drop LA)) := by
  have h := lr_facts (hk := hk) hK hM hA hB hLA hA' hB' hs p
  simp only [dL, dR, hTL, hTR] at h
  exact h

section Shapes

variable (W : Bas) (a : BitStr)

theorem dec_point : ∃ x, decodeBits (shoupBinField k hk) M 1 (.point W) a = .val x :=
  eq_val_of_fmtOk (decodeBits_format (shoupBinField k hk) (Question.point W 0) a)
theorem dec_aline : ∃ f, decodeBits (shoupBinField k hk) M 1 (.aline W) a = .apoly f :=
  eq_apoly_of_fmtOk (decodeBits_format (shoupBinField k hk) (Question.aline W 0 0) a)
theorem dec_dline : ∃ f, decodeBits (shoupBinField k hk) M 1 (.dline W) a = .dpoly f :=
  eq_dpoly_of_fmtOk (decodeBits_format (shoupBinField k hk) (Question.dline W 0 0 0) a)
theorem dec_pauli : ∃ h, decodeBits (shoupBinField k hk) M 1 (.pauli W) a = .pauliAns h :=
  eq_pauliAns_of_fmtOk (decodeBits_format (shoupBinField k hk)
    (Question.pauli W : Question (shoupBinField k hk).carrier M) a)
theorem dec_pairB : ∃ b, decodeBits (shoupBinField k hk) M 1 (.pairB W) a = .bit b :=
  eq_bit_of_fmtOk_pairB (decodeBits_format (shoupBinField k hk) (Question.pairB W ⟨0, 0, 0, 0⟩) a)
theorem dec_pair : ∃ β, decodeBits (shoupBinField k hk) M 1 .pair a = .bitPair β :=
  eq_bitPair_of_fmtOk (decodeBits_format (shoupBinField k hk) (Question.pair ⟨0, 0, 0, 0⟩) a)
theorem dec_con (i : Fin LCS.MagicSquare.layout.r) :
    ∃ α, decodeBits (shoupBinField k hk) M 1 (.con i) a = .bitTriple α :=
  eq_bitTriple_of_fmtOk (decodeBits_format (shoupBinField k hk) (Question.con i ⟨0, 0, 0, 0⟩) a)
theorem dec_var (j : Fin LCS.MagicSquare.layout.s) :
    ∃ b, decodeBits (shoupBinField k hk) M 1 (.var j) a = .bit b :=
  eq_bit_of_fmtOk_var (decodeBits_format (shoupBinField k hk) (Question.var j ⟨0, 0, 0, 0⟩) a)

end Shapes

theorem bit_add (x y : ZMod 2) :
    BinaryLinear.bit (x + y) = xor (BinaryLinear.bit x) (BinaryLinear.bit y) := by
  revert x y; decide

theorem bit_ne (x : ZMod 2) : BinaryLinear.bit x = true ↔ x ≠ 0 := by
  revert x; decide

theorem bitAt_apply (i : ℕ) (rows : List BitStr) :
    PauliBooleanProgram.bitAt (i, rows) = (rows.getD i []).getD 0 false := by
  simp [PauliBooleanProgram.bitAt]

/-! ### Rules 1 and 2: a line against a point -/

theorem xorBits_toBits (a b : (shoupBinField k hk).carrier) :
    BinaryPolynomial.xorBits ((shoupBinField k hk).toBits a) ((shoupBinField k hk).toBits b) =
      (shoupBinField k hk).toBits (a + b) := shoupXorBits_correct k hk a b

/-- The line values at the unit vectors are the line equation's. -/
theorem line_core {inp : PIn} {N n oL oR : ℕ} (hK : uK inp = unary k) (hN : lenN inp = unary N)
    (τ : (shoupBinField k hk).carrier) (val : PolyTimeFun PPos BitStr)
    (hv : ∀ u, val (inp, u) = BinaryPolynomial.xorBits
      (shoupHornerProg (unary k, (shoupBinField k hk).toBits τ, rR (inp, u))) (lV (inp, u)))
    (hp : ∀ p : Fin N, ∃ (f : Fin (n + 1) → (shoupBinField k hk).carrier)
      (a : (shoupBinField k hk).carrier),
      rR (inp, BinaryLinear.unitBits N p) = (shoupBinField k hk).vecBits f ∧
      lR (inp, BinaryLinear.unitBits N p) = [(shoupBinField k hk).toBits a] ∧
      fldAt k hk N oL (unitV p) = a ∧
        ∀ i : Fin (n + 1), fldAt k hk N (oR + i * k) (unitV p) = f i) :
    fieldCons val inp = (fieldChecks k hk ((∑ i : Fin (n + 1), LinearMap.mulRight (ZMod 2)
      (τ ^ (i : ℕ)) ∘ₗ fldAt k hk N (oR + i * k)) - fldAt k hk N oL) 0).map LinCheck.toCon := by
  refine fieldCons_eq hK hN val _ fun p => ?_
  obtain ⟨f, a, hr, hl, ha, hf⟩ := hp p
  rw [hv, hr, lV, comp_apply, hl, nthD_apply, List.getD_cons_zero, shoupHornerProg_ofFn,
    xorBits_toBits, line_value _ τ ha hf]

section Rules

variable {inp : PIn} {TA TB : Ty} {LA LB : ℕ} {s : Bool} (hK : uK inp = unary k)
  (hM : uM inp = unary M) (hA : tA inp = TA) (hB : tB inp = TB) (hLA : lenA inp = unary LA)
  (hN : lenN inp = unary (LA + LB))
  (hA' : LA = pauliLen M k TA) (hB' : LB = pauliLen M k TB) (hs : sw inp = s)
include hK hM hA hB hLA hN hA' hB' hs

/-- **Rule 1**, the axis-parallel line against a point. -/
theorem rule1 {W : Bas}
    (hTL : (if s then TB else TA) = .point W) (hTR : (if s then TA else TB) = .aline W)
    (u₀ w y : Fin M → (shoupBinField k hk).carrier)
    (htau : tauA inp = (shoupBinField k hk).toBits (LIDT.CL.lineParam u₀ w y))
    (hmem : memA inp = decide (∃ t : (shoupBinField k hk).carrier, y = u₀ + t • w)) :
    r1 inp = (lineChecks k hk (LA + LB) 1 (if s then LA else 0) (if s then 0 else LA)
      u₀ w y).map LinCheck.toCon := by
  unfold r1 lineChecks
  rw [PolyTimeFun.ite_apply, hmem]
  by_cases hl : ∃ t : (shoupBinField k hk).carrier, y = u₀ + t • w
  · rw [if_pos (by simpa using hl), if_pos hl]
    refine line_core hK hN _ v1 (fun u => ?_) fun p => ?_
    · simp only [v1, comp_apply, pair_apply, fst_apply, hK, htau,
        BinaryPolynomial.xorBitsProg_apply]
    · obtain ⟨h1, h2, h3, h4⟩ := lr_facts₂ (hk := hk) hK hM hA hB hLA hA' hB' hs hTL hTR p
      obtain ⟨a, ha⟩ := dec_point (hk := hk) (M := M) W _
      obtain ⟨f, hf⟩ := dec_aline (hk := hk) (M := M) W _
      rw [ha] at h1 h3
      rw [hf] at h2 h4
      exact ⟨f, a, h4, h3, read_val h1, read_apoly h2⟩
  · rw [if_neg (by simpa using hl), if_neg hl, rejectP_eq hN]
    simp [LinCheck.toCon_reject]

/-- **Rule 2**, the diagonal line against a point. -/
theorem rule2 {W : Bas}
    (hTL : (if s then TB else TA) = .point W) (hTR : (if s then TA else TB) = .dline W)
    (u₀ w y : Fin M → (shoupBinField k hk).carrier)
    (htau : tauD inp = (shoupBinField k hk).toBits (LIDT.CL.lineParam u₀ w y))
    (hmem : memD inp = decide (∃ t : (shoupBinField k hk).carrier, y = u₀ + t • w)) :
    r2 inp = (lineChecks k hk (LA + LB) (M * 1) (if s then LA else 0) (if s then 0 else LA)
      u₀ w y).map LinCheck.toCon := by
  unfold r2 lineChecks
  rw [PolyTimeFun.ite_apply, hmem]
  by_cases hl : ∃ t : (shoupBinField k hk).carrier, y = u₀ + t • w
  · rw [if_pos (by simpa using hl), if_pos hl]
    refine line_core hK hN _ v2 (fun u => ?_) fun p => ?_
    · simp only [v2, comp_apply, pair_apply, fst_apply, hK, htau,
        BinaryPolynomial.xorBitsProg_apply]
    · obtain ⟨h1, h2, h3, h4⟩ := lr_facts₂ (hk := hk) hK hM hA hB hLA hA' hB' hs hTL hTR p
      obtain ⟨a, ha⟩ := dec_point (hk := hk) (M := M) W _
      obtain ⟨f, hf⟩ := dec_dline (hk := hk) (M := M) W _
      rw [ha] at h1 h3
      rw [hf] at h2 h4
      exact ⟨f, a, h4, h3, read_val h1, read_dpoly h2⟩
  · rw [if_neg (by simpa using hl), if_neg hl, rejectP_eq hN]
    simp [LinCheck.toCon_reject]

/-- **Rule 3**, the point probe against the full Pauli outcome. -/
theorem rule3 {W : Bas}
    (hTL : (if s then TB else TA) = .point W) (hTR : (if s then TA else TB) = .pauli W)
    (y : Fin M → (shoupBinField k hk).carrier) (hpt : ptL inp = (shoupBinField k hk).vecBits y) :
    r3 inp = (pauliChecks k hk (LA + LB) (if s then LA else 0) (if s then 0 else LA)
      y).map LinCheck.toCon := by
  refine fieldCons_eq hK hN v3 _ fun p => ?_
  obtain ⟨h1, h2, h3, h4⟩ := lr_facts₂ (hk := hk) hK hM hA hB hLA hA' hB' hs hTL hTR p
  obtain ⟨a, ha⟩ := dec_point (hk := hk) (M := M) W _
  obtain ⟨h, hh⟩ := dec_pauli (hk := hk) (M := M) W _
  rw [ha] at h1 h3
  rw [hh] at h2 h4
  rw [pauli_value _ y (read_val h1) (read_pauliAns h2)]
  simp only [v3, comp_apply, pair_apply, fst_apply, hK, hpt, h4, lV, h3,
    BinaryPolynomial.xorBitsProg_apply, nthD_apply, answerRows, List.getD_cons_zero]
  rw [← xorBits_toBits, ← tableProg_correct k hk y h]
  simp only [BinField.vecBits, List.map_ofFn]
  rfl

/-- **Rule 4**, the commutation check. -/
theorem rule4 {W : Bas}
    (hTL : (if s then TB else TA) = .pairB W) (hTR : (if s then TA else TB) = .pair)
    (ω : Omega (shoupBinField k hk).carrier M) (hgam : gamR inp = BinaryLinear.bit (gam ω))
    (hbas : bas inp = basIdx W) :
    r4 inp = (if gam ω ≠ 0 then [] else [bitEq (LA + LB) (if s then LA else 0)
      ((if s then 0 else LA) + basIdx W)]).map LinCheck.toCon := by
  unfold r4
  rw [PolyTimeFun.ite_apply, hgam]
  by_cases hg : gam ω ≠ 0
  · rw [if_pos ((bit_ne _).2 hg), if_pos hg]
    rfl
  · rw [if_neg (by rwa [bit_ne]), if_neg hg]
    simp only [cons_apply, const_apply, List.map_cons, List.map_nil]
    congr 1
    refine boolCon_eq hN v4 _ _ (fun p => ?_) rfl
    obtain ⟨h1, h2, h3, h4⟩ := lr_facts₂ (hk := hk) hK hM hA hB hLA hA' hB' hs hTL hTR p
    obtain ⟨b, hb⟩ := dec_pairB (hk := hk) (M := M) W _
    obtain ⟨β, hβ⟩ := dec_pair (hk := hk) (M := M) _
    rw [hb] at h1 h3
    rw [hβ] at h2 h4
    rw [PauliConsUnit.bitEq_value _ (read_bit h1) (read_bitPair h2 W), bit_add]
    simp only [v4, bitOf, comp_apply, pair_apply, fst_apply, const_apply, h3, h4,
      hbas, boolXor, finiteFunction_apply, bitAt_apply, answerRows]
    cases W <;> simp [basIdx]

/-- The probe values at the unit vectors. -/
theorem prb_core {TL TR : Ty}
    (hTL : (if s then TB else TA) = TL) (hTR : (if s then TA else TB) = TR)
    (hTL' : ∀ a, ∃ x, decodeBits (shoupBinField k hk) M 1 TL a = .val x)
    (hTR' : ∀ a, ∃ b, decodeBits (shoupBinField k hk) M 1 TR a = .bit b)
    (r : (shoupBinField k hk).carrier) (hsc : scR inp = (shoupBinField k hk).toBits r) :
    boolCon v5 (const false) inp =
      (prbCheck k hk (LA + LB) r (if s then LA else 0) (if s then 0 else LA)).toCon := by
  refine boolCon_eq hN v5 _ _ (fun p => ?_) rfl
  obtain ⟨h1, h2, h3, h4⟩ := lr_facts₂ (hk := hk) hK hM hA hB hLA hA' hB' hs hTL hTR p
  obtain ⟨a, ha⟩ := hTL' (if s then
    (BinaryLinear.unitBits (LA + LB) p).drop LA else (BinaryLinear.unitBits (LA + LB) p).take LA)
  obtain ⟨b, hb⟩ := hTR' (if s then
    (BinaryLinear.unitBits (LA + LB) p).take LA else (BinaryLinear.unitBits (LA + LB) p).drop LA)
  rw [ha] at h1 h3
  rw [hb] at h2 h4
  rw [PauliConsUnit.prb_value _ r (read_val h1) (read_bit h2), bit_add]
  simp only [v5, bitOf, comp_apply, pair_apply, fst_apply, const_apply, h3, h4,
    hK, hsc, lV, boolXor, finiteFunction_apply, bitAt_apply, answerRows, nthD_apply,
    List.getD_cons_zero, PauliArithmeticProgram.probeProg_eq_prb k hk]

/-- **Rule 5**, the commutation consistency check. -/
theorem rule5 {W : Bas}
    (hTL : (if s then TB else TA) = .point W) (hTR : (if s then TA else TB) = .pairB W)
    (ω : Omega (shoupBinField k hk).carrier M) (hgam : gamR inp = BinaryLinear.bit (gam ω))
    (hsc : scR inp = (shoupBinField k hk).toBits (ω.r W)) :
    r5 inp = (if gam ω ≠ 0 then [] else [prbCheck k hk (LA + LB) (ω.r W) (if s then LA else 0)
      (if s then 0 else LA)]).map LinCheck.toCon := by
  unfold r5
  rw [PolyTimeFun.ite_apply, hgam]
  by_cases hg : gam ω ≠ 0
  · rw [if_pos ((bit_ne _).2 hg), if_pos hg]
    rfl
  · rw [if_neg (by rwa [bit_ne]), if_neg hg]
    simp only [cons_apply, const_apply, List.map_cons, List.map_nil]
    rw [prb_core hK hM hA hB hLA hN hA' hB' hs hTL hTR (dec_point W) (dec_pairB W) _ hsc]

/-- **Rule 6**, the Magic Square check. -/
theorem rule6 {i : Fin LCS.MagicSquare.layout.r} {j' : Fin LCS.MagicSquare.layout.s}
    (hTL : (if s then TB else TA) = .con i) (hTR : (if s then TA else TB) = .var j')
    (ω : Omega (shoupBinField k hk).carrier M) (hgam : gamR inp = BinaryLinear.bit (gam ω))
    (hmagic : magic inp = magicInfo (.con i, .var j')) :
    r6 inp = (conVarChecks k hk (LA + LB) i j' ω (if s then LA else 0)
      (if s then 0 else LA)).map LinCheck.toCon := by
  unfold r6 conVarChecks
  rw [PolyTimeFun.ite_apply, hgam]
  by_cases hg : gam ω = 0
  · rw [if_neg (by rw [bit_ne]; simpa using hg), if_pos hg]
    rfl
  · rw [if_pos ((bit_ne _).2 hg), if_neg hg, PolyTimeFun.ite_apply]
    simp only [comp_apply, fst_apply, hmagic, magicInfo]
    by_cases hj : j' ∈ LCS.MagicSquare.layout.V i
    · rw [if_pos (by simpa using hj), if_pos hj]
      simp only [cons_apply, const_apply, List.map_cons, List.map_nil]
      congr 1
      · refine boolCon_eq hN v6a _ _ (fun p => ?_) (by
          simp only [comp_apply, fst_apply, snd_apply, hmagic, magicInfo])
        obtain ⟨h1, h2, h3, h4⟩ := lr_facts₂ (hk := hk) hK hM hA hB hLA hA' hB' hs hTL hTR p
        obtain ⟨α, hα⟩ := dec_con (hk := hk) (M := M) _ i
        rw [hα] at h1 h3
        have e0 := read_bitTriple h1 0
        have e1 := read_bitTriple h1 1
        have e2 := read_bitTriple h1 2
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero] at e0 e1 e2
        simp only [LinearMap.add_apply, e0, e1, e2]
        simp only [v6a, bitOf, comp_apply, pair_apply, const_apply, h3, parityProg,
          finiteFunction_apply, bitAt_apply, answerRows]
        simp [List.ofFn_succ, BinaryLinear.ofBool_bit]
      · congr 1
        refine boolCon_eq hN v6b _ _ (fun p => ?_) rfl
        obtain ⟨h1, h2, h3, h4⟩ := lr_facts₂ (hk := hk) hK hM hA hB hLA hA' hB' hs hTL hTR p
        obtain ⟨α, hα⟩ := dec_con (hk := hk) (M := M) _ i
        obtain ⟨b, hb⟩ := dec_var (hk := hk) (M := M) _ j'
        rw [hα] at h1 h3
        rw [hb] at h2 h4
        rw [PauliConsUnit.bitEq_value _ (read_bitTriple h1 _) (read_bit h2), bit_add]
        simp only [v6b, bitOf, comp_apply, pair_apply, fst_apply, snd_apply, const_apply, h3,
          h4, hmagic, magicInfo, boolXor, finiteFunction_apply, bitAt_apply, answerRows]
        simp only [List.getD_eq_getElem?_getD, List.ofFn_succ, List.ofFn_zero]
        generalize LCS.MagicSquare.cellIdx i j' = c
        fin_cases c <;> rfl
    · rw [if_neg (by simpa using hj), if_neg hj, rejectP_eq hN]
      simp [LinCheck.toCon_reject]

/-- **Rule 7**, the Magic Square consistency check. -/
theorem rule7 {W : Bas} {j' : Fin LCS.MagicSquare.layout.s}
    (hTL : (if s then TB else TA) = .point W) (hTR : (if s then TA else TB) = .var j')
    (ω : Omega (shoupBinField k hk).carrier M) (hgam : gamR inp = BinaryLinear.bit (gam ω))
    (hsc : scR inp = (shoupBinField k hk).toBits (ω.r W))
    (helig : elig inp = probeEligible (.point W, .var j')) :
    r7 inp = (pointVarChecks k hk (LA + LB) W j' ω (if s then LA else 0)
      (if s then 0 else LA)).map LinCheck.toCon := by
  unfold r7 pointVarChecks
  rw [PolyTimeFun.ite_apply, hgam]
  by_cases hg : gam ω = 0
  · rw [if_neg (by rw [bit_ne]; simpa using hg), if_pos hg]
    rfl
  · rw [if_pos ((bit_ne _).2 hg), if_neg hg, PolyTimeFun.ite_apply, helig]
    have hcore := prb_core hK hM hA hB hLA hN hA' hB' hs hTL hTR (dec_point W)
      (fun a => dec_var a j') _ hsc
    cases W
    · by_cases hj : j' = LCS.MagicSquare.v 0
      · simp only [probeEligible, hj, decide_true, ↓reduceIte, true_and, cons_apply,
          const_apply, List.map_cons, List.map_nil]
        rw [hcore]
        rfl
      · simp only [probeEligible, hj, decide_false, Bool.false_eq_true, ↓reduceIte, and_false,
          reduceCtorEq, false_and, rejectP_eq hN, List.map_cons, List.map_nil,
          LinCheck.toCon_reject]
    · by_cases hj : j' = LCS.MagicSquare.v 4
      · simp only [probeEligible, hj, decide_true, ↓reduceIte, true_and, cons_apply,
          const_apply, List.map_cons, List.map_nil, reduceCtorEq, false_and]
        rw [hcore]
        rfl
      · simp only [probeEligible, hj, decide_false, Bool.false_eq_true, ↓reduceIte, and_false,
          reduceCtorEq, false_and, rejectP_eq hN, List.map_cons, List.map_nil,
          LinCheck.toCon_reject]

end Rules

/-! ### Lengths and equal labels -/

theorem lenProg_apply (k m : ℕ) (T : Ty) :
    lenProg (unary k, unary m, unary (2 ^ m * k), T) = unary (pauliLen m k T) := by
  rw [← unary_length (lenProg _)]
  congr 1
  simp only [lenProg, choose_apply, comp_apply, snd_apply]
  cases T <;> simp [lenBranch, pauliLen, PauliAnswerProgram.count, PauliAnswerProgram.width,
    PauliAnswerProgram.productUnary_length] <;> ring

theorem same_eq (L : ℕ) :
    (List.ofFn fun l : Fin L =>
      BinaryLinear.unitBits L l ++ BinaryLinear.unitBits L l ++ [false]) =
      (sameChecks (L + L) L).map LinCheck.toCon := by
  simp only [sameChecks, List.map_ofFn]
  apply congrArg List.ofFn
  funext l
  simp only [Function.comp_apply, PauliConsUnit.toCon_eq_ofFn, LinearMap.add_apply,
    PauliHideProg.getv_unitV]
  congr 1
  apply List.ext_getElem (by simp [BinaryLinear.unitBits])
  intro q h1 h2
  simp only [List.getElem_ofFn, BinaryLinear.unitBits]
  have hq : q < L + L := by simpa [BinaryLinear.unitBits] using h1
  by_cases hqL : q < L
  · rw [List.getElem_append_left (by simpa using hqL)]
    simp only [List.getElem_map, List.getElem_range]
    by_cases hl : q = l
    · have hL0 : L ≠ 0 := by omega
      simp [hl, hL0, BinaryLinear.bit]
    · have : ¬ (L + l : ℕ) = q := by omega
      simp [hl, this, BinaryLinear.bit, Ne.symm hl]
  · rw [List.getElem_append_right (by simpa using hqL)]
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    have : ¬ (l : ℕ) = q := by omega
    by_cases hl : q - L = l
    · have : (L + l : ℕ) = q := by omega
      simp [BinaryLinear.bit, *]
    · have : ¬ (L + l : ℕ) = q := by omega
      simp [BinaryLinear.bit, *]

/-! ### The concrete input -/

section Main

variable (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) (j : ℕ)

/-- The program's input at labels `t, u` and question payloads `x, y`. -/
def inputOf (t u : Ty) (x y : BitStr) : PIn :=
  ((unary k, unary j, unary (2 ^ j)), unary (2 ^ 2 ^ j * k), (t, x), (u, y))

/-- The question vector a payload decodes to. -/
abbrev qv (x : BitStr) : PauliCL.Coord (2 ^ j) → (shoupBinField k hk).carrier :=
  (PauliCL.binaryVectorEquiv (shoupSelfDualNormalBasis k hk hodd)).symm
    (CL.ofBits ((3 * 2 ^ j + 3) * k) x)

theorem dispatch (inp : PIn) (h : tA inp ≠ tB inp) :
    pauliConsProg inp = if (rt inp).1 = 1 then r1 inp else if (rt inp).1 = 2 then r2 inp
      else if (rt inp).1 = 3 then r3 inp else if (rt inp).1 = 4 then r4 inp
      else if (rt inp).1 = 5 then r5 inp else if (rt inp).1 = 6 then r6 inp
      else if (rt inp).1 = 7 then r7 inp else [] := by
  simp only [pauliConsProg, PolyTimeFun.ite_apply, comp_apply, pair_apply, finiteFunction_apply,
    h, decide_false, Bool.false_eq_true, ↓reduceIte, isRule, ap₂_apply, ArrayProg.eqNat_apply,
    decide_eq_true_eq, const_apply, fst_apply]

omit [NeZero k] in
theorem pt_content (π : (shoupBinField k hk).carrier ≃ (shoupBinField k hk).carrier)
    (X : PauliCL.Coord (2 ^ j) → (shoupBinField k hk).carrier) (W : Bas) :
    (PauliCL.ExplicitSeed.contentPermutation π (PauliCL.vectorContent X)).pt W =
      fun i => X (.point W i) := by
  cases W <;> rfl

omit [NeZero k] in
theorem omega_content (π : (shoupBinField k hk).carrier ≃ (shoupBinField k hk).carrier)
    (X : PauliCL.Coord (2 ^ j) → (shoupBinField k hk).carrier) :
    (PauliCL.ExplicitSeed.contentPermutation π (PauliCL.vectorContent X)).omega =
      (PauliCL.vectorContent X).omega := rfl

omit [NeZero k] in
theorem r_omega (X : PauliCL.Coord (2 ^ j) → (shoupBinField k hk).carrier) (W : Bas) :
    (PauliCL.vectorContent X).omega.r W = X (.scalar W) := by
  cases W <;> rfl

variable {k hk hodd j}

theorem basisIndex_eq (W : Bas) : PauliBranchProgram.basisIndex W = basIdx W := by
  cases W <;> rfl

omit [NeZero k] in
theorem memberProg_eq {m : ℕ} (o d p : Fin m → (shoupBinField k hk).carrier) :
    memberProg (unary k, (shoupBinField k hk).vecBits o, (shoupBinField k hk).vecBits d,
      (shoupBinField k hk).vecBits p) = decide (∃ t : (shoupBinField k hk).carrier,
        p = o + t • d) := by
  apply Bool.eq_iff_iff.mpr
  rw [memberProg_correct, decide_eq_true_iff]

set_option linter.unusedSimpArgs false in
set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
/-- **The program computes the Pauli basis test's constraints**, exactly, at question payloads of
the right length. -/
theorem pauliConsProg_eq (hj : j ≤ k) (hm : 2 ^ j ∣ Fintype.card (shoupBinField k hk).carrier)
    (t u : Ty) (x y aR bR : BitStr) (hx : x.length = (3 * 2 ^ j + 3) * k)
    (hy : y.length = (3 * 2 ^ j + 3) * k) :
    pauliConsProg (inputOf k j t u x y) = pauliCons k hk hodd j hm t u x y aR bR := by
  have hK : uK (inputOf k j t u x y) = unary k := rfl
  have hM : uM (inputOf k j t u x y) = unary (2 ^ j) := rfl
  have hA : tA (inputOf k j t u x y) = t := rfl
  have hB : tB (inputOf k j t u x y) = u := rfl
  have hLA : lenA (inputOf k j t u x y) = unary (pauliLen (2 ^ j) k t) := lenProg_apply _ _ _
  have hLB : lenB (inputOf k j t u x y) = unary (pauliLen (2 ^ j) k u) := lenProg_apply _ _ _
  have hN : lenN (inputOf k j t u x y) =
      unary (pauliLen (2 ^ j) k t + pauliLen (2 ^ j) k u) := by
    simp only [lenN, comp_apply, pair_apply, append_apply, hLA, hLB, unary, List.replicate_add]
  have hfA : fA (inputOf k j t u x y) =
      PauliCL.fieldEncoding (shoupBinField k hk) (qv k hk hodd j x) :=
    PauliBinaryProgram.fieldsProg_ofBits k hk hodd j (2 ^ j) x hx
  have hfB : fB (inputOf k j t u x y) =
      PauliCL.fieldEncoding (shoupBinField k hk) (qv k hk hodd j y) :=
    PauliBinaryProgram.fieldsProg_ofBits k hk hodd j (2 ^ j) y hy
  have hrt : rt (inputOf k j t u x y) = route t u := rfl
  have hP : pP (inputOf k j t u x y) = (unary k, unary j, unary (2 ^ j)) := rfl
  unfold pauliCons
  by_cases htu : t = u
  · subst htu
    rw [if_pos rfl, ← same_eq]
    simp only [pauliConsProg, PolyTimeFun.ite_apply, comp_apply, pair_apply,
      finiteFunction_apply, hA, hB, decide_true, ↓reduceIte, sameP, mapWith_apply,
      BinaryLinear.identityBitsProg, congr_apply, hLA, length_unary, BinaryLinear.identityBits,
      range_map_eq_ofFn, List.map_ofFn]
    rfl
  · rw [if_neg htu, dispatch _ (by rwa [hA, hB]), hrt]
    cases t <;> cases u
    case point.aline Wa Wb =>
      by_cases hW : Wa = Wb
      · subst hW
        (simp only [PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, ↓reduceIte, PauliBinaryProgram.questionOfBits, PauliCL.ExplicitSeed.decode, pairChecks, pt_content])
        refine rule1 (s := false) hK hM hA hB hLA hN rfl rfl ?_ rfl rfl _ _ _ ?_ ?_
        all_goals ((simp only [tauA, tauD, memA, memD, gamR, scR, ptL, ptR, axisR, dirR, lF, rF, lT, rT, sw, bas, magic, elig, comp_apply, pair_apply, fst_apply, snd_apply, hK, hP, hfA, hfB, hrt, PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, ↓reduceIte, PauliBranchProgram.orientProg_apply, Bool.false_eq_true, PauliQuestionProgram.selectedPoint_fieldEncoding, PauliQuestionProgram.selectedScalar_fieldEncoding, PauliBooleanProgram.seed_fieldEncoding, PauliBooleanProgram.direction_fieldEncoding, PauliQuestionProgram.axisDirectionProg_legacy k hk j hj hm, parameterProg_correct, PauliArithmeticProgram.parameter_eq_lineParam, memberProg_eq, PauliQuestionProgram.gammaProg_fieldEncoding k hk, finiteFunction_apply, r_omega, omega_content, PolyTimeFun.zip_apply] <;> first | rfl | exact basisIndex_eq _))
      · have hW' := Ne.symm hW
        (simp [PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, pairChecks, PauliBinaryProgram.questionOfBits, PauliCL.ExplicitSeed.decode, *])
    case aline.point Wa Wb =>
      by_cases hW : Wa = Wb
      · subst hW
        (simp only [PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, ↓reduceIte, PauliBinaryProgram.questionOfBits, PauliCL.ExplicitSeed.decode, pairChecks, pt_content])
        refine rule1 (s := true) hK hM hA hB hLA hN rfl rfl ?_ rfl rfl _ _ _ ?_ ?_
        all_goals ((simp only [tauA, tauD, memA, memD, gamR, scR, ptL, ptR, axisR, dirR, lF, rF, lT, rT, sw, bas, magic, elig, comp_apply, pair_apply, fst_apply, snd_apply, hK, hP, hfA, hfB, hrt, PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, ↓reduceIte, PauliBranchProgram.orientProg_apply, Bool.false_eq_true, PauliQuestionProgram.selectedPoint_fieldEncoding, PauliQuestionProgram.selectedScalar_fieldEncoding, PauliBooleanProgram.seed_fieldEncoding, PauliBooleanProgram.direction_fieldEncoding, PauliQuestionProgram.axisDirectionProg_legacy k hk j hj hm, parameterProg_correct, PauliArithmeticProgram.parameter_eq_lineParam, memberProg_eq, PauliQuestionProgram.gammaProg_fieldEncoding k hk, finiteFunction_apply, r_omega, omega_content, PolyTimeFun.zip_apply] <;> first | rfl | exact basisIndex_eq _))
      · have hW' := Ne.symm hW
        (simp [PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, pairChecks, PauliBinaryProgram.questionOfBits, PauliCL.ExplicitSeed.decode, *])
    case point.dline Wa Wb =>
      by_cases hW : Wa = Wb
      · subst hW
        (simp only [PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, ↓reduceIte, PauliBinaryProgram.questionOfBits, PauliCL.ExplicitSeed.decode, pairChecks, pt_content])
        refine rule2 (s := false) hK hM hA hB hLA hN rfl rfl ?_ rfl rfl _ _ _ ?_ ?_
        all_goals ((simp only [tauA, tauD, memA, memD, gamR, scR, ptL, ptR, axisR, dirR, lF, rF, lT, rT, sw, bas, magic, elig, comp_apply, pair_apply, fst_apply, snd_apply, hK, hP, hfA, hfB, hrt, PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, ↓reduceIte, PauliBranchProgram.orientProg_apply, Bool.false_eq_true, PauliQuestionProgram.selectedPoint_fieldEncoding, PauliQuestionProgram.selectedScalar_fieldEncoding, PauliBooleanProgram.seed_fieldEncoding, PauliBooleanProgram.direction_fieldEncoding, PauliQuestionProgram.axisDirectionProg_legacy k hk j hj hm, parameterProg_correct, PauliArithmeticProgram.parameter_eq_lineParam, memberProg_eq, PauliQuestionProgram.gammaProg_fieldEncoding k hk, finiteFunction_apply, r_omega, omega_content, PolyTimeFun.zip_apply] <;> first | rfl | exact basisIndex_eq _))
      · have hW' := Ne.symm hW
        (simp [PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, pairChecks, PauliBinaryProgram.questionOfBits, PauliCL.ExplicitSeed.decode, *])
    case dline.point Wa Wb =>
      by_cases hW : Wa = Wb
      · subst hW
        (simp only [PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, ↓reduceIte, PauliBinaryProgram.questionOfBits, PauliCL.ExplicitSeed.decode, pairChecks, pt_content])
        refine rule2 (s := true) hK hM hA hB hLA hN rfl rfl ?_ rfl rfl _ _ _ ?_ ?_
        all_goals ((simp only [tauA, tauD, memA, memD, gamR, scR, ptL, ptR, axisR, dirR, lF, rF, lT, rT, sw, bas, magic, elig, comp_apply, pair_apply, fst_apply, snd_apply, hK, hP, hfA, hfB, hrt, PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, ↓reduceIte, PauliBranchProgram.orientProg_apply, Bool.false_eq_true, PauliQuestionProgram.selectedPoint_fieldEncoding, PauliQuestionProgram.selectedScalar_fieldEncoding, PauliBooleanProgram.seed_fieldEncoding, PauliBooleanProgram.direction_fieldEncoding, PauliQuestionProgram.axisDirectionProg_legacy k hk j hj hm, parameterProg_correct, PauliArithmeticProgram.parameter_eq_lineParam, memberProg_eq, PauliQuestionProgram.gammaProg_fieldEncoding k hk, finiteFunction_apply, r_omega, omega_content, PolyTimeFun.zip_apply] <;> first | rfl | exact basisIndex_eq _))
      · have hW' := Ne.symm hW
        (simp [PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, pairChecks, PauliBinaryProgram.questionOfBits, PauliCL.ExplicitSeed.decode, *])
    case point.pauli Wa Wb =>
      by_cases hW : Wa = Wb
      · subst hW
        (simp only [PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, ↓reduceIte, PauliBinaryProgram.questionOfBits, PauliCL.ExplicitSeed.decode, pairChecks, pt_content])
        refine rule3 (s := false) hK hM hA hB hLA hN rfl rfl ?_ rfl rfl _ ?_
        all_goals ((simp only [tauA, tauD, memA, memD, gamR, scR, ptL, ptR, axisR, dirR, lF, rF, lT, rT, sw, bas, magic, elig, comp_apply, pair_apply, fst_apply, snd_apply, hK, hP, hfA, hfB, hrt, PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, ↓reduceIte, PauliBranchProgram.orientProg_apply, Bool.false_eq_true, PauliQuestionProgram.selectedPoint_fieldEncoding, PauliQuestionProgram.selectedScalar_fieldEncoding, PauliBooleanProgram.seed_fieldEncoding, PauliBooleanProgram.direction_fieldEncoding, PauliQuestionProgram.axisDirectionProg_legacy k hk j hj hm, parameterProg_correct, PauliArithmeticProgram.parameter_eq_lineParam, memberProg_eq, PauliQuestionProgram.gammaProg_fieldEncoding k hk, finiteFunction_apply, r_omega, omega_content, PolyTimeFun.zip_apply] <;> first | rfl | exact basisIndex_eq _))
      · have hW' := Ne.symm hW
        (simp [PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, pairChecks, PauliBinaryProgram.questionOfBits, PauliCL.ExplicitSeed.decode, *])
    case pauli.point Wa Wb =>
      by_cases hW : Wa = Wb
      · subst hW
        (simp only [PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, ↓reduceIte, PauliBinaryProgram.questionOfBits, PauliCL.ExplicitSeed.decode, pairChecks, pt_content])
        refine rule3 (s := true) hK hM hA hB hLA hN rfl rfl ?_ rfl rfl _ ?_
        all_goals ((simp only [tauA, tauD, memA, memD, gamR, scR, ptL, ptR, axisR, dirR, lF, rF, lT, rT, sw, bas, magic, elig, comp_apply, pair_apply, fst_apply, snd_apply, hK, hP, hfA, hfB, hrt, PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, ↓reduceIte, PauliBranchProgram.orientProg_apply, Bool.false_eq_true, PauliQuestionProgram.selectedPoint_fieldEncoding, PauliQuestionProgram.selectedScalar_fieldEncoding, PauliBooleanProgram.seed_fieldEncoding, PauliBooleanProgram.direction_fieldEncoding, PauliQuestionProgram.axisDirectionProg_legacy k hk j hj hm, parameterProg_correct, PauliArithmeticProgram.parameter_eq_lineParam, memberProg_eq, PauliQuestionProgram.gammaProg_fieldEncoding k hk, finiteFunction_apply, r_omega, omega_content, PolyTimeFun.zip_apply] <;> first | rfl | exact basisIndex_eq _))
      · have hW' := Ne.symm hW
        (simp [PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, pairChecks, PauliBinaryProgram.questionOfBits, PauliCL.ExplicitSeed.decode, *])
    case pairB.pair Wa =>
      (simp only [PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, ↓reduceIte, PauliBinaryProgram.questionOfBits, PauliCL.ExplicitSeed.decode, pairChecks, pt_content])
      refine rule4 (s := false) hK hM hA hB hLA hN rfl rfl ?_ rfl rfl _ ?_ ?_
      all_goals ((simp only [tauA, tauD, memA, memD, gamR, scR, ptL, ptR, axisR, dirR, lF, rF, lT, rT, sw, bas, magic, elig, comp_apply, pair_apply, fst_apply, snd_apply, hK, hP, hfA, hfB, hrt, PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, ↓reduceIte, PauliBranchProgram.orientProg_apply, Bool.false_eq_true, PauliQuestionProgram.selectedPoint_fieldEncoding, PauliQuestionProgram.selectedScalar_fieldEncoding, PauliBooleanProgram.seed_fieldEncoding, PauliBooleanProgram.direction_fieldEncoding, PauliQuestionProgram.axisDirectionProg_legacy k hk j hj hm, parameterProg_correct, PauliArithmeticProgram.parameter_eq_lineParam, memberProg_eq, PauliQuestionProgram.gammaProg_fieldEncoding k hk, finiteFunction_apply, r_omega, omega_content, PolyTimeFun.zip_apply] <;> first | rfl | exact basisIndex_eq _))
    case pair.pairB Wb =>
      (simp only [PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, ↓reduceIte, PauliBinaryProgram.questionOfBits, PauliCL.ExplicitSeed.decode, pairChecks, pt_content])
      refine rule4 (s := true) hK hM hA hB hLA hN rfl rfl ?_ rfl rfl _ ?_ ?_
      all_goals ((simp only [tauA, tauD, memA, memD, gamR, scR, ptL, ptR, axisR, dirR, lF, rF, lT, rT, sw, bas, magic, elig, comp_apply, pair_apply, fst_apply, snd_apply, hK, hP, hfA, hfB, hrt, PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, ↓reduceIte, PauliBranchProgram.orientProg_apply, Bool.false_eq_true, PauliQuestionProgram.selectedPoint_fieldEncoding, PauliQuestionProgram.selectedScalar_fieldEncoding, PauliBooleanProgram.seed_fieldEncoding, PauliBooleanProgram.direction_fieldEncoding, PauliQuestionProgram.axisDirectionProg_legacy k hk j hj hm, parameterProg_correct, PauliArithmeticProgram.parameter_eq_lineParam, memberProg_eq, PauliQuestionProgram.gammaProg_fieldEncoding k hk, finiteFunction_apply, r_omega, omega_content, PolyTimeFun.zip_apply] <;> first | rfl | exact basisIndex_eq _))
    case point.pairB Wa Wb =>
      by_cases hW : Wa = Wb
      · subst hW
        (simp only [PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, ↓reduceIte, PauliBinaryProgram.questionOfBits, PauliCL.ExplicitSeed.decode, pairChecks, pt_content])
        refine rule5 (s := false) hK hM hA hB hLA hN rfl rfl ?_ rfl rfl _ ?_ ?_
        all_goals ((simp only [tauA, tauD, memA, memD, gamR, scR, ptL, ptR, axisR, dirR, lF, rF, lT, rT, sw, bas, magic, elig, comp_apply, pair_apply, fst_apply, snd_apply, hK, hP, hfA, hfB, hrt, PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, ↓reduceIte, PauliBranchProgram.orientProg_apply, Bool.false_eq_true, PauliQuestionProgram.selectedPoint_fieldEncoding, PauliQuestionProgram.selectedScalar_fieldEncoding, PauliBooleanProgram.seed_fieldEncoding, PauliBooleanProgram.direction_fieldEncoding, PauliQuestionProgram.axisDirectionProg_legacy k hk j hj hm, parameterProg_correct, PauliArithmeticProgram.parameter_eq_lineParam, memberProg_eq, PauliQuestionProgram.gammaProg_fieldEncoding k hk, finiteFunction_apply, r_omega, omega_content, PolyTimeFun.zip_apply] <;> first | rfl | exact basisIndex_eq _))
      · have hW' := Ne.symm hW
        (simp [PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, pairChecks, PauliBinaryProgram.questionOfBits, PauliCL.ExplicitSeed.decode, *])
    case pairB.point Wa Wb =>
      by_cases hW : Wa = Wb
      · subst hW
        (simp only [PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, ↓reduceIte, PauliBinaryProgram.questionOfBits, PauliCL.ExplicitSeed.decode, pairChecks, pt_content])
        refine rule5 (s := true) hK hM hA hB hLA hN rfl rfl ?_ rfl rfl _ ?_ ?_
        all_goals ((simp only [tauA, tauD, memA, memD, gamR, scR, ptL, ptR, axisR, dirR, lF, rF, lT, rT, sw, bas, magic, elig, comp_apply, pair_apply, fst_apply, snd_apply, hK, hP, hfA, hfB, hrt, PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, ↓reduceIte, PauliBranchProgram.orientProg_apply, Bool.false_eq_true, PauliQuestionProgram.selectedPoint_fieldEncoding, PauliQuestionProgram.selectedScalar_fieldEncoding, PauliBooleanProgram.seed_fieldEncoding, PauliBooleanProgram.direction_fieldEncoding, PauliQuestionProgram.axisDirectionProg_legacy k hk j hj hm, parameterProg_correct, PauliArithmeticProgram.parameter_eq_lineParam, memberProg_eq, PauliQuestionProgram.gammaProg_fieldEncoding k hk, finiteFunction_apply, r_omega, omega_content, PolyTimeFun.zip_apply] <;> first | rfl | exact basisIndex_eq _))
      · have hW' := Ne.symm hW
        (simp [PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, pairChecks, PauliBinaryProgram.questionOfBits, PauliCL.ExplicitSeed.decode, *])
    case con.var ia jb =>
      (simp only [PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, ↓reduceIte, PauliBinaryProgram.questionOfBits, PauliCL.ExplicitSeed.decode, pairChecks, pt_content])
      refine rule6 (s := false) hK hM hA hB hLA hN rfl rfl ?_ rfl rfl _ ?_ ?_
      all_goals ((simp only [tauA, tauD, memA, memD, gamR, scR, ptL, ptR, axisR, dirR, lF, rF, lT, rT, sw, bas, magic, elig, comp_apply, pair_apply, fst_apply, snd_apply, hK, hP, hfA, hfB, hrt, PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, ↓reduceIte, PauliBranchProgram.orientProg_apply, Bool.false_eq_true, PauliQuestionProgram.selectedPoint_fieldEncoding, PauliQuestionProgram.selectedScalar_fieldEncoding, PauliBooleanProgram.seed_fieldEncoding, PauliBooleanProgram.direction_fieldEncoding, PauliQuestionProgram.axisDirectionProg_legacy k hk j hj hm, parameterProg_correct, PauliArithmeticProgram.parameter_eq_lineParam, memberProg_eq, PauliQuestionProgram.gammaProg_fieldEncoding k hk, finiteFunction_apply, r_omega, omega_content, PolyTimeFun.zip_apply] <;> first | rfl | exact basisIndex_eq _))
    case var.con ja ib =>
      (simp only [PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, ↓reduceIte, PauliBinaryProgram.questionOfBits, PauliCL.ExplicitSeed.decode, pairChecks, pt_content])
      refine rule6 (s := true) hK hM hA hB hLA hN rfl rfl ?_ rfl rfl _ ?_ ?_
      all_goals ((simp only [tauA, tauD, memA, memD, gamR, scR, ptL, ptR, axisR, dirR, lF, rF, lT, rT, sw, bas, magic, elig, comp_apply, pair_apply, fst_apply, snd_apply, hK, hP, hfA, hfB, hrt, PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, ↓reduceIte, PauliBranchProgram.orientProg_apply, Bool.false_eq_true, PauliQuestionProgram.selectedPoint_fieldEncoding, PauliQuestionProgram.selectedScalar_fieldEncoding, PauliBooleanProgram.seed_fieldEncoding, PauliBooleanProgram.direction_fieldEncoding, PauliQuestionProgram.axisDirectionProg_legacy k hk j hj hm, parameterProg_correct, PauliArithmeticProgram.parameter_eq_lineParam, memberProg_eq, PauliQuestionProgram.gammaProg_fieldEncoding k hk, finiteFunction_apply, r_omega, omega_content, PolyTimeFun.zip_apply] <;> first | rfl | exact basisIndex_eq _))
    case point.var Wa jb =>
      (simp only [PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, ↓reduceIte, PauliBinaryProgram.questionOfBits, PauliCL.ExplicitSeed.decode, pairChecks, pt_content])
      refine rule7 (s := false) hK hM hA hB hLA hN rfl rfl ?_ rfl rfl _ ?_ ?_ ?_
      all_goals ((simp only [tauA, tauD, memA, memD, gamR, scR, ptL, ptR, axisR, dirR, lF, rF, lT, rT, sw, bas, magic, elig, comp_apply, pair_apply, fst_apply, snd_apply, hK, hP, hfA, hfB, hrt, PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, ↓reduceIte, PauliBranchProgram.orientProg_apply, Bool.false_eq_true, PauliQuestionProgram.selectedPoint_fieldEncoding, PauliQuestionProgram.selectedScalar_fieldEncoding, PauliBooleanProgram.seed_fieldEncoding, PauliBooleanProgram.direction_fieldEncoding, PauliQuestionProgram.axisDirectionProg_legacy k hk j hj hm, parameterProg_correct, PauliArithmeticProgram.parameter_eq_lineParam, memberProg_eq, PauliQuestionProgram.gammaProg_fieldEncoding k hk, finiteFunction_apply, r_omega, omega_content, PolyTimeFun.zip_apply] <;> first | rfl | exact basisIndex_eq _))
    case var.point ja Wb =>
      (simp only [PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, ↓reduceIte, PauliBinaryProgram.questionOfBits, PauliCL.ExplicitSeed.decode, pairChecks, pt_content])
      refine rule7 (s := true) hK hM hA hB hLA hN rfl rfl ?_ rfl rfl _ ?_ ?_ ?_
      all_goals ((simp only [tauA, tauD, memA, memD, gamR, scR, ptL, ptR, axisR, dirR, lF, rF, lT, rT, sw, bas, magic, elig, comp_apply, pair_apply, fst_apply, snd_apply, hK, hP, hfA, hfB, hrt, PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, ↓reduceIte, PauliBranchProgram.orientProg_apply, Bool.false_eq_true, PauliQuestionProgram.selectedPoint_fieldEncoding, PauliQuestionProgram.selectedScalar_fieldEncoding, PauliBooleanProgram.seed_fieldEncoding, PauliBooleanProgram.direction_fieldEncoding, PauliQuestionProgram.axisDirectionProg_legacy k hk j hj hm, parameterProg_correct, PauliArithmeticProgram.parameter_eq_lineParam, memberProg_eq, PauliQuestionProgram.gammaProg_fieldEncoding k hk, finiteFunction_apply, r_omega, omega_content, PolyTimeFun.zip_apply] <;> first | rfl | exact basisIndex_eq _))
    all_goals (simp [PauliBranchProgram.route, PauliBranchProgram.pairRoute, htu, pairChecks, PauliBinaryProgram.questionOfBits, PauliCL.ExplicitSeed.decode, *])

end Main

end Correct

end MIPRE.Tailored.Intro.PauliConsProg
end
end

/- MIPRE.Background.Tailored.Intro.LpIntroData -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/






section

/-!
# The register data of the introspection processor

Issue #281 (Phase 3 of `planning/aldous-lyons-track.md`). The linear-constraints processor of
the tailored introspection verifier (`LpIntro.lean`) works on an environment `Env` prepared once
per input: the clock `2^{(λn + 1)^5}` in unary, the clamped description of the input `M`, the
index `2^n`, the Pauli parameters `(k, j, 2^j)` in unary and the register width `Q` and the
cutoff `R` in unary (`envOf`). This file computes from it, at an auxiliary label `t` and a
register `y` of `Q` bits, the data the readable condition `Typed.G` reads:

* `ctxP w`: the kernel's context (`CLData.context`) of role `w`;
* `srcQP t`: the input question `srcQuestion t y`;
* `splitU κ t`: the input's split `srcSplitR`/`srcSplitL` at the register, in unary, by a clocked
  run of the input's answer-length calculator (`InputRuns`);
* `GP t`: the readable condition `Typed.G` itself, as a Boolean.

Each has its correctness theorem at `envOf c λ n (clamp (T.progs, λ))`, for a `λ`-bounded
tailored
input `T`, a `λ`-bounded normal form verifier `V` with `T`'s sampler program, and `1 ≤ n`.
-/

noncomputable section

namespace MIPRE.Tailored.Intro.LpIntro

open Cost Cost.Data Cost.PolyTimeFun CL MIPRE.Introspection CL.Detyping.Program InputRuns
open MIPRE.Introspection.SourcePadding.Program

/-! ## The environment -/

/-- The field width `k` and the selector width `j` at `(c, λ, n)`. -/
abbrev kk (c lam n : ℕ) : ℕ := SourceCompiler.fieldBits c lam n
abbrev jj (c lam n : ℕ) : ℕ := PauliSamplerParameters.selectorBits c lam n

/-- The register width `Q = 2^{2^j} k` (`SourceCompiler.registerBits`), in the form of
`Typed.Q`. -/
abbrev QQ (c lam n : ℕ) : ℕ := 2 ^ 2 ^ jj c lam n * kk c lam n

theorem QQ_eq (c lam n : ℕ) : QQ c lam n = SourceCompiler.registerBits c lam n := rfl

/-- The environment: the clock, the clamped description, the index `2^n`, the Pauli parameters,
`Q` and `R` in unary. -/
abbrev Env := Unary × Metadata × ℕ × PauliSamplerParameters.Parameters × Unary × Unary

/-- The environment at `(c, λ, n)` and the description `M`. -/
def envOf (c lam n : ℕ) (M : Metadata) : Env :=
  (unary (ansBound 5 lam n), M, 2 ^ n, PauliSamplerParameters.parameters c lam n,
    unary (SourceCompiler.registerBits c lam n), unary (SourceCompiler.originalBound lam n))

def eClock : PolyTimeFun Env Unary := fst
def eM : PolyTimeFun Env Metadata := fst.comp snd
def eIdx : PolyTimeFun Env ℕ := fst.comp (snd.comp snd)
def ePar : PolyTimeFun Env PauliSamplerParameters.Parameters := fst.comp (snd.comp (snd.comp snd))
def eQ : PolyTimeFun Env Unary := fst.comp (snd.comp (snd.comp (snd.comp snd)))
def eR : PolyTimeFun Env Unary := snd.comp (snd.comp (snd.comp (snd.comp snd)))

@[simp] theorem eClock_apply (e : Env) : eClock e = e.1 := rfl
@[simp] theorem eM_apply (e : Env) : eM e = e.2.1 := rfl
@[simp] theorem eIdx_apply (e : Env) : eIdx e = e.2.2.1 := rfl
@[simp] theorem ePar_apply (e : Env) : ePar e = e.2.2.2.1 := rfl
@[simp] theorem eQ_apply (e : Env) : eQ e = e.2.2.2.2.1 := rfl
@[simp] theorem eR_apply (e : Env) : eR e = e.2.2.2.2.2 := rfl

/-- The kernel's context of role `w`, from the environment. -/
def ctxP (w : Bool) : PolyTimeFun Env AuxiliarySource.Context :=
  eClock.pair ((fst.comp (fst.comp eM)).pair (eIdx.pair ((const w).pair ((const 1).pair
    (zerosOf eQ)))))

theorem toBits_zero (Q : ℕ) : CL.toBits (0 : Fin Q → 𝔽₂) = List.replicate Q false := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [CL.toBits]

theorem ctxP_envOf (c lam n : ℕ) (M : Metadata) (V : Verifier 7) (hM : M.1.1 = V.sampler.prog)
    (w : Bool) :
    ctxP w (envOf c lam n M) = CLData.context V lam n (SourceCompiler.registerBits c lam n) w := by
  simp only [ctxP, pair_apply, comp_apply, eClock_apply, eM_apply, eIdx_apply, eQ_apply,
    fst_apply, const_apply, zerosOf_apply, envOf, CLData.context, queryContext, hM,
    toBits_zero, length_unary]

/-! ## The register level -/

/-- A register with the environment. -/
abbrev RIn := Env × BitStr

/-- The kernel's input of role `w`: its context and the register. -/
def cIn (w : Bool) : PolyTimeFun RIn CLData.Input := ((ctxP w).comp fst).pair snd

variable (U : ClockedUniversalMachine)

/-- The input question at an auxiliary label: `L_w` of the register at Sample, the register's
first `dim` bits otherwise. -/
def srcQP (t : AuxType 7 × Bool) : PolyTimeFun RIn BitStr :=
  if t.1 = .sample then (CLData.sourceEval U).comp (cIn t.2)
  else take.comp (snd.pair (sourceWidth.comp ((CLData.widths U).comp (cIn t.2))))

/-- A clocked result read as a length, in unary. -/
def lenReadU : PolyTimeFun Data Unary :=
  length.comp ((ofEncodeEq rawList encode_rawList).comp treeTail)

theorem length_lenReadU (d : Data) : (lenReadU d).length = lenRead d := by
  simp [lenReadU, lenRead]

theorem isEmpty_drop (u v : Unary) :
    (u.drop v.length).isEmpty = decide (u.length ≤ v.length) := by
  rw [Bool.eq_iff_iff, List.isEmpty_iff, List.drop_eq_nil_iff, decide_eq_true_iff]

/-- The input's split at an auxiliary label, in unary: readable (`κ = false`) or linear. -/
def splitU (κ : Bool) (t : AuxType 7 × Bool) : PolyTimeFun RIn Unary :=
  lenReadU.comp ((runOn U).comp ((eClock.comp fst).pair ((lenProgOf.comp (eM.comp fst)).pair
    ((eIdx.comp fst).pair ((srcQP U t).pair (const κ))))))

/-- Whether the input's answer fits the cutoff, off Hide (`srcFits`). -/
def fitsCore (t : AuxType 7 × Bool) : PolyTimeFun RIn Bool :=
  isNilOf (subOf (catF (splitU U false t) (splitU U true t)) (eR.comp fst))

/-- Whether the input's answer fits the cutoff (`srcFits`). -/
def fitsP (t : AuxType 7 × Bool) : PolyTimeFun RIn Bool :=
  if isHideT t.1 then const true else fitsCore U t

/-- The level of the prefix guard of a label: `i` at Hide `i`, `6` at Read. -/
def prefLevel : AuxType 7 → Option ℕ
  | .hide i => some i.val
  | .read => some 6
  | _ => none

/-- The prefix condition (`Typed.prefixOK`). -/
def prefP (t : AuxType 7 × Bool) : PolyTimeFun RIn Bool :=
  match prefLevel t.1 with
  | some k => (CLData.guard U k).comp (cIn t.2)
  | none => const true

/-- Source membership at an Introspect register. -/
def srcP (t : AuxType 7 × Bool) : PolyTimeFun RIn Bool :=
  if t.1 = .introspect then (CLData.inSource U).comp (cIn t.2) else const true

/-- **The readable condition** `Typed.G`, as a Boolean. -/
def GP (t : AuxType 7 × Bool) : PolyTimeFun RIn Bool :=
  andOf (fitsP U t) (andOf (prefP U t) (srcP U t))

/-! ## Correctness -/

section Correct

variable {c lam n : ℕ} (T : TailoredVerifier 7) (V : Verifier 7) (hT : T.IsBounded lam)
  (hV : V.IsBounded lam) (hn : 1 ≤ n) (hsamp : V.sampler.prog = T.sampler.prog)
  (hs : V.sampler.dim (2 ^ n) ≤ QQ c lam n)

/-- The environment of the input `T` at `(c, λ, n)`. -/
abbrev envT (c lam n : ℕ) (T : TailoredVerifier 7) : Env := envOf c lam n (clamp (T.progs, lam))

include hT hsamp in
theorem ctxP_envT (w : Bool) :
    ctxP w (envT c lam n T) = CLData.context V lam n (QQ c lam n) w := by
  apply ctxP_envOf
  rw [clamp_bounded T hT, hsamp]
  rfl

include hT hsamp in
theorem cIn_envT (w : Bool) (y : BitStr) :
    cIn w (envT c lam n T, y) = (CLData.context V lam n (QQ c lam n) w, y) := by
  simp only [cIn, pair_apply, comp_apply, fst_apply, snd_apply, ctxP_envT T V hT hsamp]

include hT hV hn hsamp in
/-- **The input question at a register.** -/
theorem srcQP_envT (t : AuxType 7 × Bool) (y : BitStr)
    (hy : y.length = QQ c lam n) :
    srcQP U t (envT c lam n T, y) = srcQuestion V hs t y := by
  have ey : CL.toBits (CL.ofBits (QQ c lam n) y) = y := toBits_ofBits hy
  obtain ⟨t, w⟩ := t
  cases t with
  | sample =>
    simp only [srcQP, ↓reduceIte, comp_apply, cIn_envT T V hT hsamp, srcQuestion]
    conv_lhs => rw [← ey]
    exact CLData.sourceEval_correct U V hV hn hs w _
  | _ =>
    simp only [srcQP, reduceCtorEq, ↓reduceIte, comp_apply, pair_apply, snd_apply,
      cIn_envT T V hT hsamp,
      CLData.widths_context U V hV hn hs w y, sourceWidth, fst_apply, take_apply, length_unary,
      srcQuestion]
    rw [← AuxiliaryProgram.ofBits_take_first hs, ey,
      toBits_ofBits (by simp only [List.length_take, hy]; omega)]

include hV hn in
/-- The input question has at most `(2^n)^λ` bits. -/
theorem length_srcQuestion_le (t : AuxType 7 × Bool) (y : BitStr) :
    (srcQuestion V hs t y).length ≤ (2 ^ n) ^ lam := by
  have h := (hV.1 (2 ^ n) ((two_le_exp_index_iff n).mpr hn)).1
  obtain ⟨t, w⟩ := t
  cases t <;> simpa [srcQuestion] using h

include hT hV hn hsamp in
/-- **The input's split at a register**, in unary. -/
theorem length_splitU (κ : Bool) (t : AuxType 7 × Bool) (y : BitStr)
    (hy : y.length = QQ c lam n) :
    (splitU U κ t (envT c lam n T, y)).length = T.lenOf (2 ^ n) (srcQuestion V hs t y) κ := by
  simp only [splitU, comp_apply, pair_apply, fst_apply, const_apply, eClock_apply,
    eM_apply, eIdx_apply, length_lenReadU, srcQP_envT U T V hT hV hn hsamp hs t y hy]
  rw [← lenRun_seven U T hT hn (srcQuestion V hs t y) κ
    (length_srcQuestion_le V hV hn hs t y) (c := unary (ansBound 5 lam n))
    (by simp)]
  rfl

include hT hV hn hsamp in
theorem splitU_envT (κ : Bool) (t : AuxType 7 × Bool) (y : BitStr)
    (hy : y.length = QQ c lam n) :
    splitU U κ t (envT c lam n T, y) = unary (T.lenOf (2 ^ n) (srcQuestion V hs t y) κ) := by
  rw [← length_splitU U T V hT hV hn hsamp hs κ t y hy, unary_length]

include hT hV hn hsamp in
theorem fitsP_envT (t : AuxType 7 × Bool) (y : BitStr)
    (hy : y.length = QQ c lam n) :
    fitsP U t (envT c lam n T, y) = true ↔
      srcFits ((2 ^ n) ^ lam) (srcSplitR T V hs) (srcSplitL T V hs) t y := by
  have key : fitsCore U t (envT c lam n T, y) = true ↔
      srcSplitR T V hs t y + srcSplitL T V hs t y ≤ (2 ^ n) ^ lam := by
    rw [fitsCore, isNilOf_apply, subOf_apply, catF_apply, comp_apply, fst_apply, eR_apply,
      isEmpty_drop, List.length_append, length_splitU U T V hT hV hn hsamp hs _ t y hy,
      length_splitU U T V hT hV hn hsamp hs _ t y hy, decide_eq_true_iff]
    simp only [envT, envOf, length_unary, SourceCompiler.originalBound_eq, srcSplitR, srcSplitL]
  obtain ⟨t, w⟩ := t
  cases t <;> simp only [fitsP, isHideT, srcFits, ↓reduceIte, key, Bool.false_eq_true,
    const_apply]

include hT hV hn hsamp in
theorem prefP_envT (t : AuxType 7 × Bool) (y : BitStr)
    (hy : y.length = QQ c lam n) :
    prefP U t (envT c lam n T, y) = true ↔ Typed.prefixOK (kk c lam n) (jj c lam n) V hs t y := by
  have ey : CL.toBits (CL.ofBits (QQ c lam n) y) = y := toBits_ofBits hy
  obtain ⟨t, w⟩ := t
  cases t with
  | hide i =>
    simp only [prefP, prefLevel, comp_apply, cIn_envT T V hT hsamp, Typed.prefixOK]
    conv_lhs => rw [← ey]
    exact CLData.guard_iff U V hV hn hs w (by omega) _
  | read =>
    simp only [prefP, prefLevel, comp_apply, cIn_envT T V hT hsamp, Typed.prefixOK]
    conv_lhs => rw [← ey]
    exact CLData.guard_iff U V hV hn hs w (by omega) _
  | introspect => simp [prefP, prefLevel, Typed.prefixOK]
  | sample => simp [prefP, prefLevel, Typed.prefixOK]

include hT hV hn hsamp in
theorem srcP_envT (t : AuxType 7 × Bool) (y : BitStr) :
    srcP U t (envT c lam n T, y) = true ↔
      (t.1 = .introspect → SourceCompiler.InSource (V.sampler.dim (2 ^ n)) y) := by
  obtain ⟨t, w⟩ := t
  by_cases ht : t = .introspect
  · subst ht
    simp only [srcP, ↓reduceIte, comp_apply, cIn_envT T V hT hsamp,
      CLData.inSource_correct U V hV hn, decide_eq_true_iff, forall_const]
  · simp [srcP, ht]

include hT hV hn hsamp in
/-- **The readable condition** `Typed.G` at a register of `Q` bits. -/
theorem GP_envT (t : AuxType 7 × Bool) (y : BitStr)
    (hy : y.length = QQ c lam n) :
    GP U t (envT c lam n T, y) = true ↔
      Typed.G (kk c lam n) (jj c lam n) ((2 ^ n) ^ lam) T V hs t y := by
  rw [GP, andOf_apply, andOf_apply, Bool.and_eq_true, Bool.and_eq_true,
    fitsP_envT U T V hT hV hn hsamp hs t y hy, prefP_envT U T V hT hV hn hsamp hs t y hy,
    srcP_envT U T V hT hV hn hsamp t y]
  rfl

end Correct

end MIPRE.Tailored.Intro.LpIntro

end
end


