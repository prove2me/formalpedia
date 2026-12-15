-- Prove2me | Definitions.hex_48.hex_27.Def_NCTBatch212
-- name    : NCTBatch212
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:50:07.483806+00:00
-- url     : https://prove2.me/theorems/48277459-63fe-534d-851e-9a0687959d7f
-- title:
--   Pauli labels and auxiliary answer positions
-- statement:
--   A Pauli label specifies the basis and register of a tailored question. The position maps read the corresponding auxiliary answers from the padded layout.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Tailored/Intro/FormProg.lean
--   Companion modules in the same revision include MIPRE.Background.Tailored.Intro.Pauli, MIPRE.Tailored.Intro.AuxCons, MIPRE.Background.Tailored.Intro.HonestPauli.

import Definitions.hex_d5.hex_0a.Def_NCTBatch205
import Definitions.hex_55.hex_55.Def_NCTBatch171
import Definitions.hex_a1.hex_e4.Def_NCTBatch052
import Definitions.hex_ef.hex_f1.Def_NCTBatch209
import Definitions.hex_58.hex_85.Def_NCTBatch202
import Definitions.hex_cf.hex_8d.Def_NCTBatch146
import Definitions.hex_02.hex_4b.Def_NCTBatch182
import Definitions.hex_af.hex_2b.Def_NCTBatch158
import Definitions.hex_0a.hex_d6.Def_NCTBatch136
import Definitions.hex_81.hex_69.Def_NCTBatch092

/- MIPRE.Background.Tailored.Intro.Pauli -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The Pauli labels of the tailored question reduction

The Pauli basis test's answers keep their byte encodings in the tailored layout
(`MIPRE.Tailored.Intro.enc`): a label `T` has `count T m 1` blocks of `width T k` bits
(`QLD.PauliAnswerProgram`), all readable at the `Z`-basis Pauli label and all linear otherwise.
-/

namespace MIPRE.Tailored.Intro

open MIPRE.QLD

/-- The number of answer bits of a Pauli label, for registers of `2^m` field elements of `k`
bits, at degree `1`. -/
def pauliLen (m k : ℕ) (T : Ty) : ℕ := PauliAnswerProgram.count T m 1 * PauliAnswerProgram.width T k

/-- The readable Pauli label: the `Z`-basis Pauli answer. -/
def pauliRead : Ty → Bool
  | .pauli .Z => true
  | _ => false

theorem pauliLen_pauli (m k : ℕ) (W : Bas) : pauliLen m k (.pauli W) = 2 ^ m * k := rfl

end MIPRE.Tailored.Intro

end

/- MIPRE.Tailored.Intro.AuxCons -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# The auxiliary answers, read off the padded layout

In the padded layout of the tailored introspection verifier (`MIPRE.Tailored.Intro.enc`) an
auxiliary answer is a list of windows: the register `y` at `0`; at Introspect and Sample the
input's readable answer bits at `Q` and its linear ones at `Q + R`; at Read the same readable
bits at `Q`, the dual `y'` at `Q + R` and the linear bits at `2Q + R`; at Hide the dual `y'` at
`Q` and the tail `x` at `2Q`. This file reads the parsed answer of the introspection verifier's
kernel off those windows (`parsed`), and writes the comparisons of its auxiliary checks between
two such answers as linear constraints:

* `srcEqCons`, `srcEqCons_iff`: two input answers are equal: their splits and readable bits
  agree (a readable condition) and their linear bits agree (bit by bit);
* `regEqCons_iff`: two registers in windows are equal;
* `sampleCons`, `readCons`, `hideReadCons`, `hideNextCons`, `sourceCons`: the clauses of the
  directed checks (`AuxiliaryQuotient.directed`), each with its `_iff`;
* `sameCons`: consistency of two answers at one label;
* `swapCon`: a constraint on `(b, a)` as one on `(a, b)`, for the other orientation;
* `auxPair`, `auxPair_iff`: all of it at an ordered pair of auxiliary labels, with a readable
  condition `G` on each register: the constraints hold exactly when `G` holds at both registers,
  the parsed answers agree when the labels do, and the directed checks accept both ways.

The input's split of its answer at a register, `sR` and `sL`, and the source game's constraints
are parameters, as are lists of generators of the kernels of the hiding stages' linear maps
(`KerGens`); the instance supplies them.
-/

namespace MIPRE.Tailored.Intro

open Cost CL MIPRE.Introspection

/-! ## Windows -/

/-- The window of length `m` at offset `o`. -/
def win (a : BitStr) (o m : ℕ) : BitStr := (a.drop o).take m

theorem length_win {a : BitStr} {o m : ℕ} (h : o + m ≤ a.length) : (win a o m).length = m := by
  simp [win]; omega

/-- A window inside a prefix is the window of the whole. -/
theorem win_take {a : BitStr} {o m n : ℕ} (h : o + m ≤ n) : win (a.take n) o m = win a o m := by
  simp only [win, List.drop_take, List.take_take]
  congr 1; omega

variable (Q : ℕ)

/-- The register in the window of length `Q` at offset `o`. -/
def reg (a : BitStr) (o : ℕ) : Fin Q → 𝔽₂ := ofBits Q (win a o Q)

variable {Q}

theorem toBits_reg {a : BitStr} {o : ℕ} (h : o + Q ≤ a.length) : toBits (reg Q a o) = win a o Q :=
  toBits_ofBits (length_win h)

theorem reg_eq_iff {a b : BitStr} {oa ob : ℕ} (ha : oa + Q ≤ a.length) (hb : ob + Q ≤ b.length) :
    reg Q a oa = reg Q b ob ↔ win a oa Q = win b ob Q := by
  constructor
  · intro h
    rw [← toBits_reg ha, ← toBits_reg hb, h]
  · intro h
    simp only [reg, h]

/-! ## Equality of two windows of the two answers -/

/-- **Two registers in windows are equal exactly when the window constraints hold.** -/
theorem regEqCons_iff {la lb oa ob : ℕ} {a b : BitStr} (ha : a.length = la) (hb : b.length = lb)
    (hoa : oa + Q ≤ la) (hob : ob + Q ≤ lb) :
    (∀ c ∈ eqCons la lb oa ob Q, Satisfies c (a ++ b ++ [true])) ↔ reg Q a oa = reg Q b ob := by
  rw [eqCons_iff ha hb hoa hob, reg_eq_iff (by omega) (by omega)]
  rfl

/-- The constraints that two input answers are equal: the splits and the readable bits agree,
a readable condition, and the linear bits agree bit by bit. The readable bits are windows of the
readable parts `aR`, `bR`; the linear bits windows of the answers. -/
def srcEqCons (la lb oRa oLa oRb oLb sRa sLa sRb sLb : ℕ) (aR bR : BitStr) : List BitStr :=
  guardCons (decide (sRa = sRb ∧ sLa = sLb ∧ win aR oRa sRa = win bR oRb sRb)) (la + lb) ++
    eqCons la lb oLa oLb sLa

theorem forall_mem_append {l₁ l₂ : List BitStr} {p : BitStr → Prop} :
    (∀ c ∈ l₁ ++ l₂, p c) ↔ (∀ c ∈ l₁, p c) ∧ ∀ c ∈ l₂, p c := by
  simp only [List.mem_append]
  exact ⟨fun h => ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩,
    fun h c hc => hc.elim (h.1 c) (h.2 c)⟩

/-- **The input-answer equality constraints**, read: with the readable windows inside the
readable parts, they hold exactly when the splits agree and the two input answers, the readable
window followed by the linear window, are equal. -/
theorem srcEqCons_iff {la lb lRa lRb oRa oLa oRb oLb sRa sLa sRb sLb : ℕ} {a b : BitStr}
    (ha : a.length = la) (hb : b.length = lb) (hRa : oRa + sRa ≤ lRa) (hRb : oRb + sRb ≤ lRb)
    (hla : lRa ≤ la) (hlb : lRb ≤ lb) (hLa : oLa + sLa ≤ la) (hLb : oLb + sLa ≤ lb) :
    (∀ c ∈ srcEqCons la lb oRa oLa oRb oLb sRa sLa sRb sLb (a.take lRa) (b.take lRb),
        Satisfies c (a ++ b ++ [true])) ↔
      sRa = sRb ∧ sLa = sLb ∧
        win a oRa sRa ++ win a oLa sLa = win b oRb sRb ++ win b oLb sLb := by
  rw [srcEqCons, forall_mem_append, guardCons_iff, eqCons_iff ha hb hLa hLb, decide_eq_true_iff,
    win_take hRa, win_take hRb]
  constructor
  · rintro ⟨⟨rfl, rfl, h1⟩, h2⟩
    exact ⟨rfl, rfl, by rw [h1]; exact congrArg _ h2⟩
  · rintro ⟨rfl, rfl, h⟩
    have hl : (win a oRa sRa).length = (win b oRb sRa).length := by
      rw [length_win (by omega), length_win (by omega)]
    obtain ⟨h1, h2⟩ := List.append_inj h hl
    exact ⟨⟨rfl, rfl, h1⟩, h2⟩

/-! ## The parsed auxiliary answer -/

variable (Q R : ℕ) (sR sL : AuxType 7 × Bool → BitStr → ℕ)

/-- The number of readable bits of an auxiliary label. -/
def auxLenR : AuxType 7 → ℕ
  | .hide _ => Q
  | _ => Q + R

/-- The number of bits of an auxiliary label. -/
def auxLen : AuxType 7 → ℕ
  | .introspect => Q + 2 * R
  | .sample => Q + 2 * R
  | .read => 2 * Q + 2 * R
  | .hide _ => 3 * Q

/-- The offset of the input's linear answer bits. -/
def srcOffL : AuxType 7 → ℕ
  | .read => 2 * Q + R
  | _ => Q + R

/-- The input's answer carried by an auxiliary answer: the readable window at `Q` and the linear
window at `srcOffL`, of the lengths the input gives at the register `y`. -/
def srcAns (t : AuxType 7 × Bool) (a : BitStr) : BitStr :=
  win a Q (sR t (win a 0 Q)) ++ win a (srcOffL Q R t.1) (sL t (win a 0 Q))

/-- The kernel's parsed answer read off the windows of an auxiliary answer. -/
def parsed {PA : Type*} : AuxType 7 × Bool → BitStr →
    ParsedAnswer (Fin Q → 𝔽₂) (Verifier.Answers R) PA
  | (.introspect, w), a =>
      .pair (reg Q a 0) (AuxiliaryAnswer.bounded R (srcAns Q R sR sL (.introspect, w) a))
  | (.sample, w), a =>
      .pair (reg Q a 0) (AuxiliaryAnswer.bounded R (srcAns Q R sR sL (.sample, w) a))
  | (.read, w), a => .read (reg Q a 0) (reg Q a (Q + R))
      (AuxiliaryAnswer.bounded R (srcAns Q R sR sL (.read, w) a))
  | (.hide _, _), a => .hide (reg Q a 0) (reg Q a Q) (reg Q a (2 * Q))

/-- The readable condition on one auxiliary answer: the input's answer fits the original
cutoff. -/
def srcFits (t : AuxType 7 × Bool) (y : BitStr) : Prop :=
  match t.1 with
  | .hide _ => True
  | _ => sR t y + sL t y ≤ R

variable {Q R sR sL}

theorem length_srcAns {t : AuxType 7 × Bool} {a : BitStr} (ha : a.length = auxLen Q R t.1)
    (hf : srcFits R sR sL t (win a 0 Q)) (ht : ∀ k, t.1 ≠ .hide k) :
    (srcAns Q R sR sL t a).length = sR t (win a 0 Q) + sL t (win a 0 Q) := by
  obtain ⟨t, w⟩ := t
  cases t with
  | hide k => exact absurd rfl (ht k)
  | introspect | sample | read =>
    simp only [srcFits] at hf
    simp only [auxLen] at ha
    simp only [srcAns, srcOffL, List.length_append]
    rw [length_win (by omega), length_win (by omega)]

theorem bounded_srcAns_val {t : AuxType 7 × Bool} {a : BitStr} (ha : a.length = auxLen Q R t.1)
    (hf : srcFits R sR sL t (win a 0 Q)) (ht : ∀ k, t.1 ≠ .hide k) :
    (AuxiliaryAnswer.bounded R (srcAns Q R sR sL t a)).val = srcAns Q R sR sL t a := by
  apply AuxiliaryAnswer.bounded_val
  rw [length_srcAns ha hf ht]
  obtain ⟨t, w⟩ := t
  cases t with
  | hide k => exact absurd rfl (ht k)
  | introspect | sample | read => exact hf

/-! ## The comparisons of the auxiliary checks -/

variable (Q R sR sL) (L : Bool → CL.CLFun 𝔽₂ (Fin Q) 7)

/-- The sampling comparison between Introspect `w` (`a`) and Sample `w` (`b`): `y = L_w(z)`, a
readable condition, and equal input answers. -/
noncomputable def sampleCons (w : Bool) (aR bR : BitStr) : List BitStr :=
  guardCons (decide (ofBits Q (win aR 0 Q) = (L w).eval (ofBits Q (win bR 0 Q))))
      (auxLen Q R .introspect + auxLen Q R .sample) ++
    srcEqCons (auxLen Q R .introspect) (auxLen Q R .sample) Q (Q + R) Q (Q + R)
      (sR (.introspect, w) (win aR 0 Q)) (sL (.introspect, w) (win aR 0 Q))
      (sR (.sample, w) (win bR 0 Q)) (sL (.sample, w) (win bR 0 Q)) aR bR

/-- The reading comparison between Introspect `w` (`a`) and Read `w` (`b`): equal registers, a
readable condition, and equal input answers. -/
def readCons (w : Bool) (aR bR : BitStr) : List BitStr :=
  guardCons (decide (win aR 0 Q = win bR 0 Q)) (auxLen Q R .introspect + auxLen Q R .read) ++
    srcEqCons (auxLen Q R .introspect) (auxLen Q R .read) Q (Q + R) Q (2 * Q + R)
      (sR (.introspect, w) (win aR 0 Q)) (sL (.introspect, w) (win aR 0 Q))
      (sR (.read, w) (win bR 0 Q)) (sL (.read, w) (win bR 0 Q)) aR bR

/-- The comparison between the last Hide `w` (`a`) and Read `w` (`b`): equal prefixes of the
registers, a readable condition, and equal duals. -/
noncomputable def hideReadCons (w : Bool) (aR bR : BitStr) : List BitStr :=
  guardCons (decide ((L w).outputPrefix 6 (ofBits Q (win aR 0 Q)) =
      (L w).outputPrefix 6 (ofBits Q (win bR 0 Q))))
      (auxLen Q R (.hide 0) + auxLen Q R .read) ++
    eqCons (auxLen Q R (.hide 0)) (auxLen Q R .read) Q (Q + R) Q

/-- Lists of vectors spanning the kernel of every register-local linear map. -/
def KerGens (kg : ∀ S : Finset (Fin Q), CL.RegLinear 𝔽₂ S → List (Fin Q → 𝔽₂)) : Prop :=
  ∀ S (M : CL.RegLinear 𝔽₂ S), (∀ g ∈ kg S M, M g = 0) ∧
    ∀ z, M z = 0 → z ∈ Submodule.span 𝔽₂ {g | g ∈ kg S M}

/-- The comparison between Hide level `k + 1` (`a`) and the next level (`b`), both `w`: equal
prefixes, a readable condition; the duals equal on the prefix register of `b`, the tails equal
off the next one; and the dual readout of `b` at its stage equal at `b`'s dual and `a`'s tail. -/
noncomputable def hideNextCons (kg : ∀ S : Finset (Fin Q), CL.RegLinear 𝔽₂ S → List (Fin Q → 𝔽₂))
    (w : Bool) (k : ℕ) (aR bR : BitStr) : List BitStr :=
  guardCons (decide ((L w).outputPrefix k (ofBits Q (win aR 0 Q)) =
      (L w).outputPrefix k (ofBits Q (win bR 0 Q)))) (3 * Q + 3 * Q) ++
    projEqCons (3 * Q) (3 * Q) Q Q
      (CLChecks.prefixRegister (L w) (k + 1) (ofBits Q (win bR 0 Q))) ++
    projEqCons (3 * Q) (3 * Q) (2 * Q) (2 * Q)
      (CLChecks.prefixRegister (L w) (k + 2) (ofBits Q (win bR 0 Q)))ᶜ ++
    dualCons (3 * Q) (3 * Q) (2 * Q) Q ((L w).factorOfPrefix (k + 1) (ofBits Q (win bR 0 Q)))
      (kg _ (CLChecks.stageLinear (L w) (k + 1) (ofBits Q (win bR 0 Q))))

variable {Q R sR sL L}

theorem bounded_srcAns_eq_iff {t u : AuxType 7 × Bool} {a b : BitStr}
    (ha : a.length = auxLen Q R t.1) (hb : b.length = auxLen Q R u.1)
    (hfa : srcFits R sR sL t (win a 0 Q)) (hfb : srcFits R sR sL u (win b 0 Q))
    (hta : ∀ k, t.1 ≠ .hide k) (htb : ∀ k, u.1 ≠ .hide k) :
    AuxiliaryAnswer.bounded R (srcAns Q R sR sL t a) =
        AuxiliaryAnswer.bounded R (srcAns Q R sR sL u b) ↔
      srcAns Q R sR sL t a = srcAns Q R sR sL u b := by
  constructor
  · intro h
    have := congrArg Subtype.val h
    rwa [bounded_srcAns_val ha hfa hta, bounded_srcAns_val hb hfb htb] at this
  · intro h
    exact Subtype.ext (by rw [bounded_srcAns_val ha hfa hta, bounded_srcAns_val hb hfb htb, h])

/-- **The sampling comparison as constraints.** The input's split at a Sample answer is that
at the Introspect answer of the register it samples (`hsplit`). -/
theorem sampleCons_iff {w : Bool} {a b : BitStr} (ha : a.length = auxLen Q R .introspect)
    (hb : b.length = auxLen Q R .sample)
    (hfa : srcFits R sR sL (.introspect, w) (win a 0 Q))
    (hfb : srcFits R sR sL (.sample, w) (win b 0 Q))
    (hsplit : ∀ y z : BitStr, ofBits Q y = (L w).eval (ofBits Q z) →
      sR (.introspect, w) y = sR (.sample, w) z ∧ sL (.introspect, w) y = sL (.sample, w) z) :
    (∀ c ∈ sampleCons Q R sR sL L w (a.take (Q + R)) (b.take (Q + R)),
        Satisfies c (a ++ b ++ [true])) ↔
      CLChecks.sampling (L w)
        (reg Q a 0, AuxiliaryAnswer.bounded R (srcAns Q R sR sL (.introspect, w) a))
        (reg Q b 0, AuxiliaryAnswer.bounded R (srcAns Q R sR sL (.sample, w) b)) := by
  simp only [srcFits] at hfa hfb
  simp only [auxLen] at ha hb
  rw [CLChecks.sampling, bounded_srcAns_eq_iff (by simpa [auxLen] using ha)
    (by simpa [auxLen] using hb) (by simpa [srcFits] using hfa) (by simpa [srcFits] using hfb)
    (by simp) (by simp)]
  rw [sampleCons, forall_mem_append, guardCons_iff, decide_eq_true_iff,
    srcEqCons_iff (by simpa [auxLen] using ha) (by simpa [auxLen] using hb)
      (by rw [win_take (by omega)]; omega) (by rw [win_take (by omega)]; omega)
      (by simp [auxLen]; omega) (by simp [auxLen]; omega)
      (by rw [win_take (by omega)]; simp [auxLen]; omega)
      (by rw [win_take (by omega)]; simp [auxLen]; omega)]
  simp only [win_take (show 0 + Q ≤ Q + R by omega), srcAns, srcOffL, reg]
  constructor
  · rintro ⟨h1, -, -, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨e1, e2⟩ := hsplit _ _ h1
    exact ⟨h1, e1, e2, h2⟩

/-- **The reading comparison as constraints.** The input's split at a Read answer is that at
an Introspect answer of the same register (`hsplit`). -/
theorem readCons_iff {w : Bool} {a b : BitStr} (ha : a.length = auxLen Q R .introspect)
    (hb : b.length = auxLen Q R .read)
    (hfa : srcFits R sR sL (.introspect, w) (win a 0 Q))
    (hfb : srcFits R sR sL (.read, w) (win b 0 Q))
    (hsplit : ∀ y : BitStr, sR (.introspect, w) y = sR (.read, w) y ∧
      sL (.introspect, w) y = sL (.read, w) y) :
    (∀ c ∈ readCons Q R sR sL w (a.take (Q + R)) (b.take (Q + R)),
        Satisfies c (a ++ b ++ [true])) ↔
      CLChecks.reading
        (reg Q a 0, AuxiliaryAnswer.bounded R (srcAns Q R sR sL (.introspect, w) a))
        (reg Q b 0, reg Q b (Q + R),
          AuxiliaryAnswer.bounded R (srcAns Q R sR sL (.read, w) b)) := by
  simp only [srcFits] at hfa hfb
  simp only [auxLen] at ha hb
  rw [CLChecks.reading, bounded_srcAns_eq_iff (by simpa [auxLen] using ha)
    (by simpa [auxLen] using hb) (by simpa [srcFits] using hfa) (by simpa [srcFits] using hfb)
    (by simp) (by simp), reg_eq_iff (by omega) (by omega)]
  rw [readCons, forall_mem_append, guardCons_iff, decide_eq_true_iff,
    srcEqCons_iff (by simpa [auxLen] using ha) (by simpa [auxLen] using hb)
      (by rw [win_take (by omega)]; omega) (by rw [win_take (by omega)]; omega)
      (by simp [auxLen]; omega) (by simp [auxLen]; omega)
      (by rw [win_take (by omega)]; simp [auxLen]; omega)
      (by rw [win_take (by omega)]; simp [auxLen]; omega)]
  simp only [win_take (show 0 + Q ≤ Q + R by omega), srcAns, srcOffL]
  constructor
  · rintro ⟨h1, -, -, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨e1, e2⟩ := hsplit (win a 0 Q)
    rw [← h1]
    rw [← h1] at h2
    exact ⟨rfl, e1, e2, h2⟩

/-- **The comparison of the last Hide with Read as constraints.** -/
theorem hideReadCons_iff {w : Bool} {k : Fin 7} {a b : BitStr}
    (ha : a.length = auxLen Q R (.hide k)) (hb : b.length = auxLen Q R .read)
    (α : Verifier.Answers R) :
    (∀ c ∈ hideReadCons Q R L w (a.take Q) (b.take (Q + R)),
        Satisfies c (a ++ b ++ [true])) ↔
      CLChecks.hidingRead (L w) (reg Q a 0, reg Q a Q, reg Q a (2 * Q))
        (reg Q b 0, reg Q b (Q + R), α) := by
  simp only [auxLen] at ha hb
  rw [hideReadCons, forall_mem_append, guardCons_iff, decide_eq_true_iff,
    regEqCons_iff (by simpa [auxLen] using ha) (by simpa [auxLen] using hb)
      (by simp [auxLen]; omega) (by simp [auxLen]; omega)]
  simp only [win_take (show 0 + Q ≤ Q by omega), win_take (show 0 + Q ≤ Q + R by omega),
    CLChecks.hidingRead, reg]

/-- **The comparison of consecutive Hide levels as constraints.** -/
theorem hideNextCons_iff {kg : ∀ S : Finset (Fin Q), CL.RegLinear 𝔽₂ S → List (Fin Q → 𝔽₂)}
    (hkg : KerGens Q kg) {w : Bool} {k : ℕ} {a b : BitStr} (ha : a.length = 3 * Q)
    (hb : b.length = 3 * Q) :
    (∀ c ∈ hideNextCons Q L kg w k (a.take Q) (b.take Q), Satisfies c (a ++ b ++ [true])) ↔
      AuxiliaryQuotient.hidingNext (L w) k (reg Q a 0, reg Q a Q, reg Q a (2 * Q))
        (reg Q b 0, reg Q b Q, reg Q b (2 * Q)) := by
  have ta : ∀ o, o + Q ≤ 3 * Q → (a.drop o).take Q = toBits (reg Q a o) :=
    fun o h => (toBits_reg (by omega)).symm
  have tb : ∀ o, o + Q ≤ 3 * Q → (b.drop o).take Q = toBits (reg Q b o) :=
    fun o h => (toBits_reg (by omega)).symm
  rw [hideNextCons, show win (b.take Q) 0 Q = win b 0 Q from win_take (by omega),
    show win (a.take Q) 0 Q = win a 0 Q from win_take (by omega),
    forall_mem_append, forall_mem_append, forall_mem_append, guardCons_iff,
    decide_eq_true_iff,
    projEqCons_iff ha hb (by omega) (by omega) (ta Q (by omega)) (tb Q (by omega)),
    projEqCons_iff ha hb (by omega) (by omega) (ta (2 * Q) (by omega)) (tb (2 * Q) (by omega)),
    dualCons_iff ha hb (by omega) (by omega) (ta (2 * Q) (by omega)) (tb Q (by omega))
    _ _ (hkg _ _).1 (hkg _ _).2]
  simp only [AuxiliaryQuotient.hidingNext, AuxiliaryDual.stageDual, reg]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4.symm⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4.symm⟩

/-! ## Consistency at one label -/

variable (Q R sR sL) in
/-- The comparison of two answers at the same auxiliary label: equal registers, a readable
condition, and equal duals, tails and input answers. -/
def sameCons (t : AuxType 7 × Bool) (aR bR : BitStr) : List BitStr :=
  guardCons (decide (win aR 0 Q = win bR 0 Q)) (auxLen Q R t.1 + auxLen Q R t.1) ++
  match t.1 with
  | .hide _ => eqCons (3 * Q) (3 * Q) Q Q Q ++ eqCons (3 * Q) (3 * Q) (2 * Q) (2 * Q) Q
  | .read => eqCons (2 * Q + 2 * R) (2 * Q + 2 * R) (Q + R) (Q + R) Q ++
      srcEqCons (2 * Q + 2 * R) (2 * Q + 2 * R) Q (2 * Q + R) Q (2 * Q + R)
        (sR t (win aR 0 Q)) (sL t (win aR 0 Q)) (sR t (win bR 0 Q)) (sL t (win bR 0 Q)) aR bR
  | _ => srcEqCons (Q + 2 * R) (Q + 2 * R) Q (Q + R) Q (Q + R)
        (sR t (win aR 0 Q)) (sL t (win aR 0 Q)) (sR t (win bR 0 Q)) (sL t (win bR 0 Q)) aR bR

/-- **Consistency at one label as constraints**: they hold exactly when the parsed answers are
equal. -/
theorem sameCons_iff {PA : Type*} {t : AuxType 7 × Bool} {a b : BitStr}
    (ha : a.length = auxLen Q R t.1) (hb : b.length = auxLen Q R t.1)
    (hfa : srcFits R sR sL t (win a 0 Q)) (hfb : srcFits R sR sL t (win b 0 Q)) :
    (∀ c ∈ sameCons Q R sR sL t (a.take (auxLenR Q R t.1)) (b.take (auxLenR Q R t.1)),
        Satisfies c (a ++ b ++ [true])) ↔
      (parsed Q R sR sL t a : ParsedAnswer _ _ PA) = parsed Q R sR sL t b := by
  obtain ⟨t, w⟩ := t
  cases t with
  | hide k =>
    simp only [auxLen, auxLenR] at ha hb ⊢
    rw [sameCons, forall_mem_append, guardCons_iff, decide_eq_true_iff]
    simp only [forall_mem_append]
    rw [eqCons_iff ha hb (by omega) (by omega), eqCons_iff ha hb (by omega) (by omega),
      win_take (by omega), win_take (by omega)]
    simp only [parsed, ParsedAnswer.hide.injEq, reg_eq_iff (by omega : 0 + Q ≤ a.length)
      (by omega : 0 + Q ≤ b.length), reg_eq_iff (by omega : Q + Q ≤ a.length)
      (by omega : Q + Q ≤ b.length), reg_eq_iff (by omega : 2 * Q + Q ≤ a.length)
      (by omega : 2 * Q + Q ≤ b.length)]
    rfl
  | read =>
    simp only [srcFits] at hfa hfb
    simp only [auxLen, auxLenR] at ha hb ⊢
    rw [sameCons, forall_mem_append, guardCons_iff, decide_eq_true_iff]
    simp only [forall_mem_append]
    rw [eqCons_iff ha hb (by omega) (by omega),
      srcEqCons_iff ha hb (by rw [win_take (by omega)]; omega) (by rw [win_take (by omega)]; omega)
        (by omega) (by omega) (by rw [win_take (by omega)]; omega)
        (by rw [win_take (by omega)]; omega)]
    simp only [win_take (show 0 + Q ≤ Q + R by omega)]
    simp only [parsed, ParsedAnswer.read.injEq, reg_eq_iff (by omega : 0 + Q ≤ a.length)
      (by omega : 0 + Q ≤ b.length), reg_eq_iff (by omega : Q + R + Q ≤ a.length)
      (by omega : Q + R + Q ≤ b.length)]
    rw [bounded_srcAns_eq_iff (t := (.read, w)) (u := (.read, w)) (by simpa [auxLen] using ha)
        (by simpa [auxLen] using hb) (by simpa [srcFits] using hfa)
        (by simpa [srcFits] using hfb) (by simp) (by simp)]
    simp only [srcAns, srcOffL]
    constructor
    · rintro ⟨h0, h1, -, -, h2⟩
      exact ⟨h0, h1, h2⟩
    · rintro ⟨h0, h1, h2⟩
      exact ⟨h0, h1, by rw [h0], by rw [h0], h2⟩
  | introspect | sample =>
    simp only [srcFits] at hfa hfb
    simp only [auxLen, auxLenR] at ha hb ⊢
    rw [sameCons, forall_mem_append, guardCons_iff, decide_eq_true_iff]
    rw [srcEqCons_iff ha hb (by rw [win_take (by omega)]; omega)
        (by rw [win_take (by omega)]; omega) (by omega) (by omega)
        (by rw [win_take (by omega)]; omega) (by rw [win_take (by omega)]; omega)]
    simp only [win_take (show 0 + Q ≤ Q + R by omega)]
    simp only [parsed, ParsedAnswer.pair.injEq, reg_eq_iff (by omega : 0 + Q ≤ a.length)
      (by omega : 0 + Q ≤ b.length)]
    rw [bounded_srcAns_eq_iff (t := (_, w)) (u := (_, w)) (by simpa [auxLen] using ha)
        (by simpa [auxLen] using hb) (by simpa [srcFits] using hfa)
        (by simpa [srcFits] using hfb) (by simp) (by simp)]
    simp only [srcAns, srcOffL]
    constructor
    · rintro ⟨h0, -, -, h2⟩
      exact ⟨h0, h2⟩
    · rintro ⟨h0, h2⟩
      exact ⟨h0, by rw [h0], by rw [h0], h2⟩

/-! ## The source game -/

variable (Q R sR sL) in
/-- The source game's constraints at the edge `(Introspect false, Introspect true)`: the
input's constraints `srcCons` at the two registers and the two readable input answers,
re-indexed onto the windows of the two Introspect answers. -/
def sourceCons (srcCons : BitStr → BitStr → BitStr → BitStr → List BitStr) (aR bR : BitStr) :
    List BitStr :=
  (srcCons (win aR 0 Q) (win bR 0 Q) (win aR Q (sR (.introspect, false) (win aR 0 Q)))
      (win bR Q (sR (.introspect, true) (win bR 0 Q)))).map
    (reindex Q R (sR (.introspect, false) (win aR 0 Q)) (sL (.introspect, false) (win aR 0 Q))
      (sR (.introspect, true) (win bR 0 Q)) (sL (.introspect, true) (win bR 0 Q))
      (auxLen Q R .introspect) (auxLen Q R .introspect))

/-- **The source game's constraints**: when the source predicate `D` accepts exactly the input
answers of the input's lengths satisfying the input's constraints (`hD`), the re-indexed
constraints hold exactly when `D` accepts the two parsed Introspect answers. -/
theorem sourceCons_iff {srcCons : BitStr → BitStr → BitStr → BitStr → List BitStr}
    {D : (Fin Q → 𝔽₂) → (Fin Q → 𝔽₂) → Verifier.Answers R → Verifier.Answers R → Bool}
    (hD : ∀ ya yb : BitStr, ya.length = Q → yb.length = Q → ∀ α β : Verifier.Answers R,
      D (ofBits Q ya) (ofBits Q yb) α β = true ↔
        α.1.length = sR (.introspect, false) ya + sL (.introspect, false) ya ∧
        β.1.length = sR (.introspect, true) yb + sL (.introspect, true) yb ∧
        ∀ c ∈ srcCons ya yb (α.1.take (sR (.introspect, false) ya))
          (β.1.take (sR (.introspect, true) yb)), Satisfies c (α.1 ++ β.1 ++ [true]))
    {a b : BitStr} (ha : a.length = auxLen Q R .introspect)
    (hb : b.length = auxLen Q R .introspect)
    (hfa : srcFits R sR sL (.introspect, false) (win a 0 Q))
    (hfb : srcFits R sR sL (.introspect, true) (win b 0 Q)) :
    (∀ c ∈ sourceCons Q R sR sL srcCons (a.take (Q + R)) (b.take (Q + R)),
        Satisfies c (a ++ b ++ [true])) ↔
      D (reg Q a 0) (reg Q b 0)
        (AuxiliaryAnswer.bounded R (srcAns Q R sR sL (.introspect, false) a))
        (AuxiliaryAnswer.bounded R (srcAns Q R sR sL (.introspect, true) b)) = true := by
  have hla := length_srcAns ha hfa (by simp)
  have hlb := length_srcAns hb hfb (by simp)
  simp only [srcFits] at hfa hfb
  simp only [auxLen] at ha hb
  rw [reg, reg, hD _ _ (length_win (by omega)) (length_win (by omega)),
    bounded_srcAns_val (by simpa [auxLen] using ha) (by simpa [srcFits] using hfa) (by simp),
    bounded_srcAns_val (by simpa [auxLen] using hb) (by simpa [srcFits] using hfb) (by simp)]
  simp only [hla, hlb, true_and]
  rw [sourceCons]
  simp only [win_take (show 0 + Q ≤ Q + R by omega), List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  have hra : win (a.take (Q + R)) Q (sR (.introspect, false) (win a 0 Q)) =
      win a Q (sR (.introspect, false) (win a 0 Q)) := win_take (by omega)
  have hrb : win (b.take (Q + R)) Q (sR (.introspect, true) (win b 0 Q)) =
      win b Q (sR (.introspect, true) (win b 0 Q)) := win_take (by omega)
  have hta : (srcAns Q R sR sL (.introspect, false) a).take (sR (.introspect, false) (win a 0 Q)) =
      win a Q (sR (.introspect, false) (win a 0 Q)) :=
    List.take_left' (length_win (by omega))
  have htb : (srcAns Q R sR sL (.introspect, true) b).take (sR (.introspect, true) (win b 0 Q)) =
      win b Q (sR (.introspect, true) (win b 0 Q)) :=
    List.take_left' (length_win (by omega))
  rw [hra, hrb, hta, htb]
  refine forall₂_congr fun c _ => ?_
  rw [satisfies_reindex_iff Q R _ _ _ _ (by simpa [auxLen] using ha) (by simpa [auxLen] using hb)
    (by omega) (by simp [auxLen]; omega) (by omega) (by simp [auxLen]; omega)]
  rfl

/-! ## The other orientation -/

/-- A constraint on `(b, a)`, with `b` of length `lb` and `a` of length `la`, as one on
`(a, b)`. -/
def swapCon (la lb : ℕ) (c : BitStr) : BitStr :=
  (c.drop lb).take la ++ c.take lb ++ c.drop (lb + la)

/-- **A swapped constraint holds of `(a, b)` exactly when the constraint holds of `(b, a)`.** -/
theorem satisfies_swapCon {la lb : ℕ} {a b : BitStr} (ha : a.length = la) (hb : b.length = lb)
    (c : BitStr) :
    Satisfies (swapCon la lb c) (a ++ b ++ [true]) ↔ Satisfies c (b ++ a ++ [true]) := by
  by_cases hc : c.length = lb + la + 1
  · set α := (c.drop lb).take la with hα
    set β := c.take lb with hβ
    set ε := c.drop (lb + la) with hε
    have h1 : α.length = la := by simp [α]; omega
    have h2 : β.length = lb := by simp [β]; omega
    have h3 : ε.length = 1 := by simp [ε]; omega
    have hce : c = β ++ α ++ ε := by
      rw [hα, hβ, hε, List.append_assoc, ← List.drop_drop, List.take_append_drop,
        List.take_append_drop]
    have e1 : swapCon la lb c = α ++ β ++ ε := rfl
    rw [e1]
    conv_rhs => rw [hce]
    rw [satisfies_iff_dotL (by simp [h1, h2, h3, ha, hb]),
      satisfies_iff_dotL (by simp [h1, h2, h3, ha, hb]),
      dotL_append (by simp [h1, h2, ha, hb]), dotL_append (by simp [h1, ha]),
      dotL_append (by simp [h1, h2, ha, hb]), dotL_append (by simp [h2, hb])]
    cases dotL α a <;> cases dotL β b <;> cases dotL ε [true] <;> simp
  · constructor
    · rintro ⟨hl, -⟩
      exfalso; apply hc
      simp [swapCon, ha, hb] at hl
      omega
    · rintro ⟨hl, -⟩
      exfalso; apply hc
      simp [ha, hb] at hl
      omega

theorem forall_swapCon_iff {la lb : ℕ} {a b : BitStr} (ha : a.length = la) (hb : b.length = lb)
    (cs : List BitStr) :
    (∀ c ∈ cs.map (swapCon la lb), Satisfies c (a ++ b ++ [true])) ↔
      ∀ c ∈ cs, Satisfies c (b ++ a ++ [true]) := by
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    satisfies_swapCon ha hb]

/-! ## One orientation of the directed checks between auxiliary answers -/

variable (Q R sR sL L) in
/-- The constraints of one orientation of the directed auxiliary checks, on an ordered pair of
auxiliary labels: those of `AuxiliaryQuotient.directed`'s clause for the pair, none when it has
none. -/
noncomputable def dirAux (kg : ∀ S : Finset (Fin Q), CL.RegLinear 𝔽₂ S → List (Fin Q → 𝔽₂))
    (srcCons : BitStr → BitStr → BitStr → BitStr → List BitStr) :
    AuxType 7 × Bool → AuxType 7 × Bool → BitStr → BitStr → List BitStr
  | (.introspect, w), (.sample, v), aR, bR => if w = v then sampleCons Q R sR sL L w aR bR else []
  | (.introspect, w), (.read, v), aR, bR => if w = v then readCons Q R sR sL w aR bR else []
  | (.hide k, w), (.read, v), aR, bR =>
      if w = v ∧ k.val + 1 = 7 then hideReadCons Q R L w aR bR else []
  | (.hide k, w), (.hide j, v), aR, bR =>
      if w = v ∧ k.val + 1 = j.val then hideNextCons Q L kg w k.val aR bR else []
  | (.introspect, false), (.introspect, true), aR, bR => sourceCons Q R sR sL srcCons aR bR
  | _, _, _, _ => []

/-- **One orientation of the directed auxiliary checks as constraints.** -/
theorem dirAux_iff {P PA : Type*} (X Z : P) (project : PA → Fin Q → 𝔽₂)
    {kg : ∀ S : Finset (Fin Q), CL.RegLinear 𝔽₂ S → List (Fin Q → 𝔽₂)} (hkg : KerGens Q kg)
    {srcCons : BitStr → BitStr → BitStr → BitStr → List BitStr}
    {D : (Fin Q → 𝔽₂) → (Fin Q → 𝔽₂) → Verifier.Answers R → Verifier.Answers R → Bool}
    (hD : ∀ ya yb : BitStr, ya.length = Q → yb.length = Q → ∀ α β : Verifier.Answers R,
      D (ofBits Q ya) (ofBits Q yb) α β = true ↔
        α.1.length = sR (.introspect, false) ya + sL (.introspect, false) ya ∧
        β.1.length = sR (.introspect, true) yb + sL (.introspect, true) yb ∧
        ∀ c ∈ srcCons ya yb (α.1.take (sR (.introspect, false) ya))
          (β.1.take (sR (.introspect, true) yb)), Satisfies c (α.1 ++ β.1 ++ [true]))
    (hS : ∀ (w : Bool) (y z : BitStr), ofBits Q y = (L w).eval (ofBits Q z) →
      sR (.introspect, w) y = sR (.sample, w) z ∧ sL (.introspect, w) y = sL (.sample, w) z)
    (hRd : ∀ (w : Bool) (y : BitStr), sR (.introspect, w) y = sR (.read, w) y ∧
      sL (.introspect, w) y = sL (.read, w) y)
    {t u : AuxType 7 × Bool} {a b : BitStr} (ha : a.length = auxLen Q R t.1)
    (hb : b.length = auxLen Q R u.1) (hfa : srcFits R sR sL t (win a 0 Q))
    (hfb : srcFits R sR sL u (win b 0 Q)) :
    (∀ c ∈ dirAux Q R sR sL L kg srcCons t u (a.take (auxLenR Q R t.1))
        (b.take (auxLenR Q R u.1)), Satisfies c (a ++ b ++ [true])) ↔
      AuxiliaryQuotient.directed L X Z project D (.inr t) (.inr u)
        (parsed Q R sR sL t a) (parsed Q R sR sL u b) = true := by
  obtain ⟨t, w⟩ := t
  obtain ⟨u, v⟩ := u
  cases t <;> cases u
  all_goals simp only [auxLenR] at ha hb ⊢
  case introspect.sample =>
    simp only [dirAux, parsed, AuxiliaryQuotient.directed]
    split_ifs with h
    · subst h
      simp only [decide_eq_true_eq]
      exact sampleCons_iff ha hb hfa hfb (hS w)
    · simp
  case introspect.read =>
    simp only [dirAux, parsed, AuxiliaryQuotient.directed]
    split_ifs with h
    · subst h
      simp only [decide_eq_true_eq]
      exact readCons_iff ha hb hfa hfb (hRd w)
    · simp
  case hide.read k =>
    simp only [dirAux, parsed, AuxiliaryQuotient.directed]
    split_ifs with h
    · obtain ⟨rfl, -⟩ := h
      simp only [decide_eq_true_eq]
      exact hideReadCons_iff ha hb _
    · simp
  case hide.hide k j =>
    simp only [auxLen] at ha hb
    simp only [dirAux, parsed, AuxiliaryQuotient.directed]
    split_ifs with h
    · obtain ⟨rfl, -⟩ := h
      simp only [decide_eq_true_eq]
      exact hideNextCons_iff hkg ha hb
    · simp
  case introspect.introspect =>
    cases w <;> cases v
    case false.true =>
      simp only [dirAux, parsed, AuxiliaryQuotient.directed]
      exact sourceCons_iff hD ha hb hfa hfb
    all_goals simp [dirAux, AuxiliaryQuotient.directed]
  all_goals simp [dirAux, AuxiliaryQuotient.directed]

/-! ## A pair of auxiliary answers -/

open Classical in
variable (Q R sR sL L) in
/-- The constraints at an ordered pair of auxiliary labels: when a readable condition `G` holds
at both registers, consistency when the labels agree and the directed checks in both
orientations; otherwise the rejecting constraint alone (the checks' data need not be computable
off `G`). -/
noncomputable def auxPair (G : AuxType 7 × Bool → BitStr → Prop)
    (kg : ∀ S : Finset (Fin Q), CL.RegLinear 𝔽₂ S → List (Fin Q → 𝔽₂))
    (srcCons : BitStr → BitStr → BitStr → BitStr → List BitStr)
    (t u : AuxType 7 × Bool) (aR bR : BitStr) : List BitStr :=
  if G t (win aR 0 Q) ∧ G u (win bR 0 Q) then
    (if t = u then sameCons Q R sR sL t aR bR else []) ++
    (dirAux Q R sR sL L kg srcCons t u aR bR ++
    (dirAux Q R sR sL L kg srcCons u t bR aR).map (swapCon (auxLen Q R t.1) (auxLen Q R u.1)))
  else [rejectConstraint (auxLen Q R t.1 + auxLen Q R u.1)]

theorem auxLenR_add_le (t : AuxType 7) : Q ≤ auxLenR Q R t := by
  cases t <;> simp [auxLenR]

/-- **The constraints at a pair of auxiliary labels**: they hold exactly when the readable
condition holds at both registers, the parsed answers agree when the labels do, and the
directed checks accept in both orientations. -/
theorem auxPair_iff {P PA : Type*} (X Z : P) (project : PA → Fin Q → 𝔽₂)
    {G : AuxType 7 × Bool → BitStr → Prop} (hG : ∀ t y, G t y → srcFits R sR sL t y)
    {kg : ∀ S : Finset (Fin Q), CL.RegLinear 𝔽₂ S → List (Fin Q → 𝔽₂)} (hkg : KerGens Q kg)
    {srcCons : BitStr → BitStr → BitStr → BitStr → List BitStr}
    {D : (Fin Q → 𝔽₂) → (Fin Q → 𝔽₂) → Verifier.Answers R → Verifier.Answers R → Bool}
    (hD : ∀ ya yb : BitStr, ya.length = Q → yb.length = Q → ∀ α β : Verifier.Answers R,
      D (ofBits Q ya) (ofBits Q yb) α β = true ↔
        α.1.length = sR (.introspect, false) ya + sL (.introspect, false) ya ∧
        β.1.length = sR (.introspect, true) yb + sL (.introspect, true) yb ∧
        ∀ c ∈ srcCons ya yb (α.1.take (sR (.introspect, false) ya))
          (β.1.take (sR (.introspect, true) yb)), Satisfies c (α.1 ++ β.1 ++ [true]))
    (hS : ∀ (w : Bool) (y z : BitStr), ofBits Q y = (L w).eval (ofBits Q z) →
      sR (.introspect, w) y = sR (.sample, w) z ∧ sL (.introspect, w) y = sL (.sample, w) z)
    (hRd : ∀ (w : Bool) (y : BitStr), sR (.introspect, w) y = sR (.read, w) y ∧
      sL (.introspect, w) y = sL (.read, w) y)
    {t u : AuxType 7 × Bool} {a b : BitStr} (ha : a.length = auxLen Q R t.1)
    (hb : b.length = auxLen Q R u.1) :
    (∀ c ∈ auxPair Q R sR sL L G kg srcCons t u (a.take (auxLenR Q R t.1))
        (b.take (auxLenR Q R u.1)), Satisfies c (a ++ b ++ [true])) ↔
      G t (win a 0 Q) ∧ G u (win b 0 Q) ∧
        (t = u → (parsed Q R sR sL t a : ParsedAnswer _ _ PA) = parsed Q R sR sL u b) ∧
        AuxiliaryQuotient.directed L X Z project D (.inr t) (.inr u)
          (parsed Q R sR sL t a) (parsed Q R sR sL u b) = true ∧
        AuxiliaryQuotient.directed L X Z project D (.inr u) (.inr t)
          (parsed Q R sR sL u b) (parsed Q R sR sL t a) = true := by
  rw [auxPair, win_take (by have := auxLenR_add_le (Q := Q) (R := R) t.1; omega),
    win_take (by have := auxLenR_add_le (Q := Q) (R := R) u.1; omega)]
  by_cases hg : G t (win a 0 Q) ∧ G u (win b 0 Q)
  · have hfa := hG _ _ hg.1
    have hfb := hG _ _ hg.2
    rw [if_pos hg]
    simp only [hg, true_and, forall_mem_append]
    rw [forall_swapCon_iff ha hb, dirAux_iff X Z project hkg hD hS hRd ha hb hfa hfb,
      dirAux_iff X Z project hkg hD hS hRd hb ha hfb hfa]
    split_ifs with htu
    · subst htu
      rw [sameCons_iff (PA := PA) ha hb hfa hfb]
      simp
    · simp [htu]
  · rw [if_neg hg]
    constructor
    · intro h
      exact absurd (h _ (List.mem_singleton_self _)) (not_satisfies_rejectConstraint _ _)
    · rintro ⟨h1, h2, -⟩
      exact absurd ⟨h1, h2⟩ hg

end MIPRE.Tailored.Intro

end

/- MIPRE.Background.Tailored.Intro.HonestPauli -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/






section

/-!
# The bits of the honest Pauli basis test measurements

The honest strategy answers the twenty-six Pauli question types with
`MIPRE.QLD.Honest.answerOp`, and the introspection verifier reads the answers through their bit
encoding `QLD.PauliAnswerProgram.answerBits` (field elements in Shoup's polynomial basis, rows
flattened). This file shows that every answer bit is a signed permutation observable, and a
diagonal one at the readable `(Pauli, Z)` question (`isXBit_answerOp`, `isZBit_answerOp_pauliZ`):

* the point, line and Pauli answers are `F_q`-linear functions of the outcome of the `X`- or
  `Z`-basis measurement, and the bits of Shoup's representation are `F₂`-linear
  (`shoupXorBits_correct`), so each answer bit is an `F₂`-linear functional of the outcome, whose
  observable is a Weyl operator (`exists_encObs_proj_linear`); every bit of a `Z`-basis outcome
  is a `±1` diagonal;
* the probe answers read `½(1 ± W(c))` of a Weyl operator, and the Magic Square answers the
  cells of `Introspection.HonestMagicSquare.grid` of two Weyl operators, which are signed
  permutations
  (`isSignedPerm_grid`); in the inactive branches the answer is constant.
-/

namespace MIPRE.Tailored.Intro

open Finset Matrix MIPRE.Weyl MIPRE.QLD MIPRE.QLD.Honest
open MIPRE.LowDegree.BinaryPolynomial
open scoped Kronecker

set_option linter.unusedSectionVars false

/-! ## `F₂`-linear bits -/

/-- A bit that is additive (the bit of a sum is the exclusive or) is an `F₂`-linear
functional. -/
theorem exists_dual_of_xor {X : Type*} [AddCommGroup X] [Module (ZMod 2) X] (β : X → Bool)
    (hβ : ∀ x y, β (x + y) = xor (β x) (β y)) :
    ∃ ψ : Module.Dual (ZMod 2) X, ∀ x, β x = decide (ψ x = 1) := by
  have h0 : β 0 = false := by
    have := hβ 0 0
    rw [add_zero] at this
    cases h : β 0 <;> simp_all
  let g : X →+ ZMod 2 :=
    { toFun := fun x => if β x then 1 else 0
      map_zero' := by simp [h0]
      map_add' := fun x y => by
        rw [hβ]
        cases β x <;> cases β y <;> decide }
  refine ⟨g.toZModLinearMap 2, fun x => ?_⟩
  change β x = decide ((if β x then (1 : ZMod 2) else 0) = 1)
  cases β x <;> decide

theorem getD_xorBits (l l' : Cost.BitStr) (h : l.length = l'.length) (i : ℕ) :
    (xorBits l l').getD i false = xor (l.getD i false) (l'.getD i false) := by
  unfold xorBits
  by_cases hi : i < l.length
  · simp [List.getD_eq_getElem?_getD, hi, h ▸ hi]
  · have hi' : ¬i < l'.length := h ▸ hi
    simp [List.getD_eq_getElem?_getD, hi, hi']

section Shoup

variable {k : ℕ} (hk : 1 ≤ k)

theorem length_flatten_vecBits {n : ℕ} (v : Fin n → (SAT.shoupBinField k hk).carrier) :
    ((SAT.shoupBinField k hk).vecBits v).flatten.length = n * k := by
  induction n with
  | zero => simp [SAT.BinField.vecBits]
  | succ n ih =>
    have := ih (fun i => v i.succ)
    simp only [SAT.BinField.vecBits, List.ofFn_succ, List.map_cons, List.flatten_cons,
      List.length_append, SAT.BinField.length_toBits] at this ⊢
    rw [this]
    ring

/-- **The bits of a vector of field elements are additive.** -/
theorem flatten_vecBits_add {n : ℕ} (v w : Fin n → (SAT.shoupBinField k hk).carrier) :
    ((SAT.shoupBinField k hk).vecBits (v + w)).flatten =
      xorBits ((SAT.shoupBinField k hk).vecBits v).flatten
        ((SAT.shoupBinField k hk).vecBits w).flatten := by
  induction n with
  | zero => simp [SAT.BinField.vecBits, xorBits]
  | succ n ih =>
    have := ih (fun i => v i.succ) (fun i => w i.succ)
    simp only [SAT.BinField.vecBits, List.ofFn_succ, List.map_cons, List.flatten_cons,
      Pi.add_apply] at this ⊢
    rw [show ((fun i : Fin n => v i.succ) + fun i : Fin n => w i.succ) =
      fun i : Fin n => v i.succ + w i.succ from rfl] at this
    rw [this, ← SAT.shoupXorBits_correct, xorBits, xorBits, xorBits, List.zipWith_append]
    rw [SAT.BinField.length_toBits, SAT.BinField.length_toBits]

theorem getD_flatten_vecBits_add {n : ℕ} (v w : Fin n → (SAT.shoupBinField k hk).carrier)
    (i : ℕ) :
    ((SAT.shoupBinField k hk).vecBits (v + w)).flatten.getD i false =
      xor (((SAT.shoupBinField k hk).vecBits v).flatten.getD i false)
        (((SAT.shoupBinField k hk).vecBits w).flatten.getD i false) := by
  rw [flatten_vecBits_add, getD_xorBits _ _ (by rw [length_flatten_vecBits,
    length_flatten_vecBits])]

end Shoup

/-! ## The Pauli measurements -/

section Pauli

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m : ℕ}

theorem isSignedPerm_basis (W : Bas) (c : Register F m) : IsSignedPerm (basis W c) := by
  cases W
  · exact isSignedPerm_wX c
  · exact isSignedPerm_wZ c

/-- **An additive bit of a Pauli outcome is a signed permutation.** -/
theorem isXBit_pauliOp (W : Bas) (β : Register F m → Bool)
    (hβ : ∀ x y, β (x + y) = xor (β x) (β y)) : IsXBit (pauliOp (F := F) (m := m) W) β := by
  obtain ⟨ψ, hψ⟩ := exists_dual_of_xor β hβ
  obtain ⟨c, hc⟩ := exists_encObs_proj_linear (basis (F := F) (m := m) W) (k := 1)
    (fun _ => ψ) 0
  unfold IsXBit
  have e : bitObs (pauliOp (F := F) (m := m) W) β =
      encObs (proj (basis W)) (fun e (j : Fin 1) => decide ((fun _ => ψ) j e = 1)) 0 := by
    rw [encObs_eq_bitObs]
    exact congrArg _ (funext hψ)
  rw [e, hc]
  exact isSignedPerm_basis W c

/-- **Every bit of a `Z`-basis outcome is a `±1` diagonal.** -/
theorem isZBit_pauliOp_Z (β : Register F m → Bool) :
    IsZBit (pauliOp (F := F) (m := m) .Z) β := by
  have h := isSignedPerm_encObs_zProj (F := F) (n := Fin m → Bool) (k := 1)
    (fun e _ => β e) 0
  have e : (pauliOp (F := F) (m := m) .Z) = zProj := funext fun c => proj_wZ c
  unfold IsZBit
  rw [e]
  exact h

theorem isXBit_pauliLift (W : Bas) (β : Register F m → Bool)
    (hβ : ∀ x y, β (x + y) = xor (β x) (β y)) :
    IsXBit (QLD.Honest.pauliLift (F := F) (m := m) W) β :=
  (isXBit_pauliOp W β hβ).kronecker_one

theorem isZBit_pauliLift_Z (β : Register F m → Bool) :
    IsZBit (QLD.Honest.pauliLift (F := F) (m := m) .Z) β :=
  (isZBit_pauliOp_Z β).kronecker_one

/-- The probe label is additive in the outcome. -/
theorem probeLabel_add (ω : Omega F m) (W : Bas) (h h' : Register F m) :
    probeLabel ω W (h + h') = probeLabel ω W h + probeLabel ω W h' := by
  rw [← probeVector_trace, ← probeVector_trace, ← probeVector_trace]
  simp [trDot, Finset.sum_add_distrib, mul_add, map_add]

/-- **Any bit of the probe's outcome is a signed permutation**: a binary outcome's bit is
constant or affine, and the probe reads an `F₂`-linear functional of a Pauli outcome. -/
theorem isXBit_probeLift (ω : Omega F m) (W : Bas) (g : ZMod 2 → Bool) :
    IsXBit (probeLift ω W) g := by
  unfold probeLift
  refine IsXBit.kronecker_one ?_
  unfold probeOp
  rw [fibSum_eq_merge, isXBit_merge_iff]
  have hc : ∀ b : ZMod 2, g b = xor (g 0) (xor (g 0) (g 1) && decide (b = 1)) := by
    intro b
    fin_cases b
    · show g 0 = xor (g 0) (xor (g 0) (g 1) && false)
      simp
    · show g 1 = xor (g 0) (xor (g 0) (g 1) && true)
      cases g 0 <;> cases g 1 <;> rfl
  have e : (g ∘ probeLabel ω W) =
      fun h => xor (g 0) (xor (g 0) (g 1) && decide (probeLabel ω W h = 1)) :=
    funext fun h => hc _
  rw [e]
  refine IsXBit.xor (pauliOp_isPVM W).toIn
    (isZBit_const (pauliOp_isPVM W).toIn (g 0)).isXBit (isXBit_pauliOp W _ fun x y => ?_)
  rw [probeLabel_add]
  generalize probeLabel ω W x = a
  generalize probeLabel ω W y = b
  generalize xor (g 0) (g 1) = c
  revert a b c
  decide

theorem ldEnc_add (h h' : Register F m) :
    LowDegree.ldEnc (h + h') = LowDegree.ldEnc h + LowDegree.ldEnc h' := by
  simp [LowDegree.ldEnc, Finset.sum_add_distrib, add_mul]

theorem lineAnswer_add (n : ℕ) (u v : LIDT.Point F m) (h h' : Register F m) :
    lineAnswer n u v (h + h') = lineAnswer n u v h + lineAnswer n u v h' := by
  funext i
  simp [lineAnswer, ldEnc_add, LowDegree.lineRestrict, map_add]

end Pauli

/-! ## Binary measurements and the Magic Square -/

section Square

variable {Ω A B : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype A] [Fintype B]

theorem sum_observableToProjector (O : Matrix Ω Ω ℂ) :
    ∑ b : ZMod 2, LCS.observableToProjector O b = 1 := by
  rw [univ_zmod_two, Finset.sum_pair (by decide)]
  simp only [LCS.observableToProjector, LCS.observableSign]
  simp only [↓reduceIte, one_ne_zero]
  module

theorem isXBit_mul_fst {P : A → Matrix Ω Ω ℂ} {Q : B → Matrix Ω Ω ℂ} (hQ : ∑ b, Q b = 1)
    {f : A → Bool} (h : IsXBit P f) :
    IsXBit (fun ab : A × B => P ab.1 * Q ab.2) fun ab => f ab.1 := by
  unfold IsXBit at *
  rwa [bitObs_mul_fst P Q hQ]

theorem isXBit_mul_snd {P : A → Matrix Ω Ω ℂ} {Q : B → Matrix Ω Ω ℂ} (hP : ∑ a, P a = 1)
    {f : B → Bool} (h : IsXBit Q f) :
    IsXBit (fun ab : A × B => P ab.1 * Q ab.2) fun ab => f ab.2 := by
  unfold IsXBit at *
  rwa [bitObs_mul_snd P Q hP]

/-- A bit of a binary outcome is constant or affine. -/
theorem bool_affine (g : ZMod 2 → Bool) (b : ZMod 2) :
    g b = xor (g 0) (decide (b = 1) && xor (g 0) (g 1)) := by
  fin_cases b
  · show g 0 = xor (g 0) (false && xor (g 0) (g 1))
    simp
  · show g 1 = xor (g 0) (true && xor (g 0) (g 1))
    cases g 0 <;> cases g 1 <;> rfl

/-- **Any bit of the binary measurement `½(1 ± O)` of a signed permutation is one.** -/
theorem isXBit_observableToProjector {O : Matrix Ω Ω ℂ} (hO : IsSignedPerm O)
    (g : ZMod 2 → Bool) : IsXBit (LCS.observableToProjector O) g := by
  unfold IsXBit
  rw [show bitObs (LCS.observableToProjector O) g =
    encObs (LCS.observableToProjector O) (fun b (_ : Fin 1) => g b) 0 from rfl]
  cases h : xor (g 0) (g 1)
  · rw [encObs_observableToProjector_const _ _ 0 (g 0) fun b => by
      rw [bool_affine g b, h]; simp]
    exact isSignedPerm_bitSign_smul_one _
  · rw [encObs_observableToProjector _ _ 0 (g 0) fun b => by
      rw [bool_affine g b, h]; simp]
    cases g 0
    · simpa [bitSign] using hO
    · simpa [bitSign] using hO.neg

end Square

/-! ## The answers -/

section Answers

variable {k : ℕ} (hk : 1 ≤ k) {m d : ℕ} [NeZero m]
variable [Algebra (ZMod 2) (SAT.shoupBinField k hk).carrier]

/-- The `i`-th bit of the encoded answer. -/
noncomputable def answerBit (i : ℕ) (a : Answer (SAT.shoupBinField k hk).carrier m d) : Bool :=
  (PauliAnswerProgram.answerBits (SAT.shoupBinField k hk) a).getD i false

/-- A bit of an answer whose encoding is that of a vector additive in the outcome is
additive. -/
theorem answerBit_add_of {n : ℕ} (a : Register (SAT.shoupBinField k hk).carrier m →
    Answer (SAT.shoupBinField k hk).carrier m d)
    (v : Register (SAT.shoupBinField k hk).carrier m → Fin n → (SAT.shoupBinField k hk).carrier)
    (hav : ∀ h, PauliAnswerProgram.answerBits (SAT.shoupBinField k hk) (a h) =
      ((SAT.shoupBinField k hk).vecBits (v h)).flatten)
    (hv : ∀ h h', v (h + h') = v h + v h') (i : ℕ) (h h' : Register _ m) :
    answerBit hk i (a (h + h')) = xor (answerBit hk i (a h)) (answerBit hk i (a h')) := by
  unfold answerBit
  rw [hav, hav, hav, hv, getD_flatten_vecBits_add]

theorem isXBit_pauliLift_answer {n : ℕ} (W : Bas)
    (a : Register (SAT.shoupBinField k hk).carrier m → Answer (SAT.shoupBinField k hk).carrier m d)
    (v : Register (SAT.shoupBinField k hk).carrier m → Fin n → (SAT.shoupBinField k hk).carrier)
    (hav : ∀ h, PauliAnswerProgram.answerBits (SAT.shoupBinField k hk) (a h) =
      ((SAT.shoupBinField k hk).vecBits (v h)).flatten)
    (hv : ∀ h h', v (h + h') = v h + v h') (i : ℕ) :
    IsXBit (fibSum (QLD.Honest.pauliLift W) a) (answerBit hk i) := by
  rw [fibSum_eq_merge, isXBit_merge_iff]
  exact isXBit_pauliLift W _ (answerBit_add_of hk a v hav hv i)

/-- **Every answer bit of the honest Pauli basis test measurement is a signed permutation.** -/
theorem isXBit_answerOp (hm : m ∣ Fintype.card (SAT.shoupBinField k hk).carrier)
    (q : Question (SAT.shoupBinField k hk).carrier m) (i : ℕ) :
    IsXBit (answerOp (d := d) hm q) (answerBit hk i) := by
  cases q with
  | point W u =>
    refine isXBit_pauliLift_answer hk (n := 1) W _
      (fun h (_ : Fin 1) => MvPolynomial.eval u (LowDegree.ldEnc h)) (fun h => ?_)
      (fun h h' => ?_) i
    · simp [PauliAnswerProgram.answerBits, PauliAnswerProgram.answerRows,
        SAT.BinField.vecBits]
    · funext j
      simp [ldEnc_add]
  | aline W u s =>
    exact isXBit_pauliLift_answer hk W _ _ (fun h => rfl)
      (fun h h' => lineAnswer_add _ _ _ h h') i
  | dline W u s v =>
    exact isXBit_pauliLift_answer hk W _ _ (fun h => rfl)
      (fun h h' => lineAnswer_add _ _ _ h h') i
  | pauli W =>
    exact isXBit_pauliLift_answer hk W _ _ (fun h => rfl) (fun h h' => rfl) i
  | pairB W ω =>
    change IsXBit (fibSum (pairBBranch ω W) Answer.bit) _
    rw [fibSum_eq_merge, isXBit_merge_iff]
    unfold pairBBranch
    split_ifs
    · exact isXBit_probeLift ω W _
    · exact (isZBit_readout _ _).isXBit
  | pair ω =>
    change IsXBit (fibSum (pairBranch ω) Answer.bitPair) _
    rw [fibSum_eq_merge, isXBit_merge_iff]
    unfold pairBranch
    split_ifs
    · rw [fibSum_eq_merge, isXBit_merge_iff]
      have hX := (probeLift_isPVM ω .X).sum_eq_one
      have hZ := (probeLift_isPVM ω .Z).sum_eq_one
      by_cases hi : i = 1
      · subst hi
        have e : ((answerBit hk 1 ∘ Answer.bitPair (F := (SAT.shoupBinField k hk).carrier)
            (m := m) (d := d)) ∘ pairLabel) = fun p => LowDegree.BinaryLinear.bit p.2 := by
          funext p
          simp [answerBit, PauliAnswerProgram.answerBits, PauliAnswerProgram.answerRows,
            pairLabel]
        rw [e]
        exact isXBit_mul_snd hX (isXBit_probeLift ω .Z _)
      · have e : ((answerBit hk i ∘ Answer.bitPair (F := (SAT.shoupBinField k hk).carrier)
            (m := m) (d := d)) ∘ pairLabel) =
            fun p => [LowDegree.BinaryLinear.bit p.1, false].getD i false := by
          funext p
          rcases i with _ | _ | i
          · simp [answerBit, PauliAnswerProgram.answerBits, PauliAnswerProgram.answerRows,
              pairLabel]
          · exact absurd rfl hi
          · simp [answerBit, PauliAnswerProgram.answerBits, PauliAnswerProgram.answerRows]
        rw [e]
        exact isXBit_mul_fst hZ
          (isXBit_probeLift ω .X fun b => [LowDegree.BinaryLinear.bit b, false].getD i false)
    · exact (isZBit_readout _ _).isXBit
  | con c ω =>
    change IsXBit (fibSum (constraintBranch ω c) Answer.bitTriple) _
    rw [fibSum_eq_merge, isXBit_merge_iff]
    unfold constraintBranch
    split_ifs with hg
    · exact (isZBit_readout _ _).isXBit
    · set A := basis .X (probeVector ω .X)
      set B := basis .Z (probeVector ω .Z)
      have hA : IsSignedPerm A := isSignedPerm_basis _ _
      have hB : IsSignedPerm B := isSignedPerm_basis _ _
      set V := fun j : Fin 3 =>
        Introspection.HonestMagicSquare.variableOp A B
          (Introspection.HonestMagicSquare.cellIndex c j)
      have hV : ∀ j, ∑ b, V j b = 1 := fun j => sum_observableToProjector _
      have hVX : ∀ j g, IsXBit (V j) g := fun j g =>
        isXBit_observableToProjector (isSignedPerm_grid hA hB _) g
      set G := answerBit hk i ∘ Answer.bitTriple (F := (SAT.shoupBinField k hk).carrier)
        (m := m) (d := d)
      let J : (ZMod 2 × ZMod 2) × ZMod 2 → Matrix _ _ ℂ := fun p => V 0 p.1.1 * V 1 p.1.2 * V 2 p.2
      have hJ : (Introspection.HonestMagicSquare.constraintOp A B c) =
          fun a => J (Introspection.HonestMagicSquare.tripleEquiv a) := rfl
      have hG : G = (G ∘ Introspection.HonestMagicSquare.tripleEquiv.symm) ∘
          Introspection.HonestMagicSquare.tripleEquiv := by
        funext a
        simp
      unfold IsXBit
      rw [hJ, hG, bitObs_comp_equiv]
      have hG' : G ∘ Introspection.HonestMagicSquare.tripleEquiv.symm =
          fun p => (List.ofFn fun j : Fin 3 =>
            [LowDegree.BinaryLinear.bit (![p.1.1, p.1.2, p.2] j)]).flatten.getD i false := by
        funext p
        rfl
      rw [hG']
      have h01 : ∑ p : ZMod 2 × ZMod 2, V 0 p.1 * V 1 p.2 = 1 := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, hV, mul_one]
        exact hV 0
      rcases i with _ | _ | _ | i
      · refine (isXBit_mul_fst (hV 2) (isXBit_mul_fst (hV 1)
          (hVX 0 LowDegree.BinaryLinear.bit))).congr fun p _ => ?_
        simp [List.ofFn_succ]
      · refine (isXBit_mul_fst (hV 2) (isXBit_mul_snd (hV 0)
          (hVX 1 LowDegree.BinaryLinear.bit))).congr fun p _ => ?_
        simp [List.ofFn_succ]
      · refine (isXBit_mul_snd h01 (hVX 2 LowDegree.BinaryLinear.bit)).congr fun p _ => ?_
        simp [List.ofFn_succ]
      · refine (isXBit_mul_snd h01 (hVX 2 fun _ => false)).congr fun p _ => ?_
        simp [List.ofFn_succ]
  | var j ω =>
    change IsXBit (fibSum (variableBranch ω j) Answer.bit) _
    rw [fibSum_eq_merge, isXBit_merge_iff]
    unfold variableBranch
    split_ifs
    · exact (isZBit_readout _ _).isXBit
    · exact isXBit_observableToProjector (isSignedPerm_grid (isSignedPerm_basis _ _)
        (isSignedPerm_basis _ _) _) _

/-- **Every answer bit of the honest `(Pauli, Z)` measurement is a `±1` diagonal.** -/
theorem isZBit_answerOp_pauliZ (hm : m ∣ Fintype.card (SAT.shoupBinField k hk).carrier)
    (i : ℕ) : IsZBit (answerOp (d := d) hm (.pauli .Z)) (answerBit hk i) := by
  change IsZBit (fibSum (QLD.Honest.pauliLift .Z) Answer.pauliAns) _
  rw [fibSum_eq_merge, isZBit_merge_iff]
  exact isZBit_pauliLift_Z _

end Answers

end MIPRE.Tailored.Intro

end

/- MIPRE.Tailored.Intro.FormProg -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The constraint forms of the introspection processor, in polynomial time

The linear-constraints processor of the tailored introspection verifier writes its constraints
through a handful of forms (`Forms.lean`, `RegCons.lean`, `SourceCons.lean`, `AuxCons.lean`).
This file builds each of them as a `Cost.PolyTimeFun` from already computed data: lengths and
offsets in unary, so that the output, of about `Q` constraints of about `2Q + 2R` bits, is
polynomial in the size of the input; readable conditions as Booleans; coordinate sets
`S ⊆ Fin s` as their bit masks `maskOf S`; vectors of `𝔽₂^s` as their bits `CL.toBits`.

* `placeOf`, `rejectF`: the vector `place n off w` and the rejecting constraint;
* `unitsF`: the unit vectors `units m`, as the orbit of a shift;
* `pairFormF`: the form `place la oa e ++ place lb ob e ++ [false]`;
* `eqConsF`, `guardConsF`, `projEqConsF`, `dualConsF`: `eqCons`, `guardCons`, `projEqCons`,
  `dualCons`;
* `reindexF`, `swapConF`, `swapConsF`: `reindex`, `swapCon` and its map over a list.

Each comes with its `_apply` lemma on arbitrary inputs, and the `_spec` lemma stating that on
the encoding of the semantic data it outputs the semantic list.
-/

namespace MIPRE.Tailored.Intro

open Cost Cost.PolyTimeFun Polynomial CL

/-! ## Pieces on a generic input -/

section Pieces

variable {ι : Type} [SizedEncoding ι]

/-- Concatenation of two computed lists. -/
noncomputable def catF {α : Type} [SizedEncoding α] (F G : PolyTimeFun ι (List α)) :
    PolyTimeFun ι (List α) :=
  append.comp (F.pair G)

@[simp] theorem catF_apply {α : Type} [SizedEncoding α] (F G : PolyTimeFun ι (List α)) (a : ι) :
    catF F G a = F a ++ G a := rfl

/-- `u` zeros. -/
noncomputable def zerosOf (u : PolyTimeFun ι Unary) : PolyTimeFun ι BitStr :=
  replicate.comp (u.pair (const false))

@[simp] theorem zerosOf_apply (u : PolyTimeFun ι Unary) (a : ι) :
    zerosOf u a = List.replicate (u a).length false := rfl

/-- Truncated subtraction of unary numbers. -/
noncomputable def subOf (u v : PolyTimeFun ι Unary) : PolyTimeFun ι Unary := drop.comp (u.pair v)

@[simp] theorem subOf_apply (u v : PolyTimeFun ι Unary) (a : ι) :
    subOf u v a = (u a).drop (v a).length := rfl

/-- The length of a computed list, in unary. -/
noncomputable def lenOf {α : Type} [SizedEncoding α] (l : PolyTimeFun ι (List α)) :
    PolyTimeFun ι Unary :=
  length.comp l

@[simp] theorem lenOf_apply {α : Type} [SizedEncoding α] (l : PolyTimeFun ι (List α)) (a : ι) :
    lenOf l a = unary (l a).length := rfl

/-- A prefix of a computed bit string. -/
noncomputable def takeOf (l : PolyTimeFun ι BitStr) (u : PolyTimeFun ι Unary) :
    PolyTimeFun ι BitStr :=
  take.comp (l.pair u)

@[simp] theorem takeOf_apply (l : PolyTimeFun ι BitStr) (u : PolyTimeFun ι Unary) (a : ι) :
    takeOf l u a = (l a).take (u a).length := rfl

/-- A suffix of a computed bit string. -/
noncomputable def dropOf (l : PolyTimeFun ι BitStr) (u : PolyTimeFun ι Unary) :
    PolyTimeFun ι BitStr :=
  drop.comp (l.pair u)

@[simp] theorem dropOf_apply (l : PolyTimeFun ι BitStr) (u : PolyTimeFun ι Unary) (a : ι) :
    dropOf l u a = (l a).drop (u a).length := rfl

/-- **The placed vector** `place n off w`. -/
noncomputable def placeOf (n off : PolyTimeFun ι Unary) (w : PolyTimeFun ι BitStr) :
    PolyTimeFun ι BitStr :=
  catF (catF (zerosOf off) w) (zerosOf (subOf (subOf n off) (lenOf w)))

@[simp] theorem placeOf_apply (n off : PolyTimeFun ι Unary) (w : PolyTimeFun ι BitStr) (a : ι) :
    placeOf n off w a = place (n a).length (off a).length (w a) := by
  simp [placeOf, place, Nat.sub_sub]

/-- Whether a list is empty. -/
noncomputable def isNilOf {α : Type} [SizedEncoding α] (l : PolyTimeFun ι (List α)) :
    PolyTimeFun ι Bool :=
  (casesList (const true) (const false)).comp ((const ()).pair l)

@[simp] theorem isNilOf_apply {α : Type} [SizedEncoding α] (l : PolyTimeFun ι (List α))
    (a : ι) : isNilOf l a = (l a).isEmpty := by
  simp only [isNilOf, comp_apply, pair_apply, const_apply]
  cases l a <;> rfl

/-- Conjunction of two computed Booleans. -/
noncomputable def andOf (b c : PolyTimeFun ι Bool) : PolyTimeFun ι Bool := ite b c (const false)

@[simp] theorem andOf_apply (b c : PolyTimeFun ι Bool) (a : ι) : andOf b c a = (b a && c a) := by
  change (if b a then c a else false) = _
  cases b a <;> rfl

/-- Equality of two unary numbers. -/
noncomputable def eqUOf (u v : PolyTimeFun ι Unary) : PolyTimeFun ι Bool :=
  andOf (isNilOf (subOf u v)) (isNilOf (subOf v u))

@[simp] theorem eqUOf_apply (u v : PolyTimeFun ι Unary) (a : ι) :
    eqUOf u v a = decide ((u a).length = (v a).length) := by
  simp only [eqUOf, andOf_apply, isNilOf_apply, subOf_apply]
  by_cases h : (u a).length = (v a).length
  · simp [h]
  · simp only [h, decide_false]
    rcases Nat.lt_or_gt_of_ne h with h' | h' <;> simp [Nat.not_le.2 h', le_of_lt h']

end Pieces

/-! ## Unit vectors -/

/-- The shift: a zero in front, the last bit dropped. -/
def shift (w : BitStr) : BitStr := false :: w.dropLast

/-- The shift in polynomial time. -/
noncomputable def shiftF : PolyTimeFun BitStr BitStr :=
  cons (const false) (takeOf (PolyTimeFun.id _) (length.comp tail))

@[simp] theorem shiftF_apply (w : BitStr) : shiftF w = shift w := by
  simp [shiftF, shift, List.dropLast_eq_take]

theorem length_iterate_shift_le (w : BitStr) :
    ∀ n, (shift^[n] w).length ≤ w.length + 1
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    have := length_iterate_shift_le w n
    simp only [shift, List.length_cons, List.length_dropLast]
    omega

theorem esize_iterate_shift_le (n : ℕ) (w : BitStr) :
    esize ((shiftF : BitStr → BitStr)^[n] w) ≤ (C 4 * X + C 5 : Polynomial ℕ).eval (esize w) := by
  have e : (shiftF : BitStr → BitStr) = shift := funext shiftF_apply
  rw [e]
  have h1 := esize_bitStr_le (shift^[n] w)
  have h2 := length_iterate_shift_le w n
  have h3 := length_le_esize_bitStr w
  simp only [eval_add, eval_mul, eval_C, eval_X]
  omega

theorem unit_eq {m i : ℕ} : unit m i = List.replicate i false ++ [true] ++
    List.replicate (m - i - 1) false := by
  simp [unit, place]

theorem shift_unit {m i : ℕ} (h : i + 1 < m) : shift (unit m i) = unit m (i + 1) := by
  rw [unit_eq, unit_eq, show m - i - 1 = (m - (i + 1) - 1) + 1 by omega, List.replicate_succ',
    ← List.append_assoc, shift, List.dropLast_concat, List.replicate_succ]
  simp

theorem iterate_shift_unit {m : ℕ} : ∀ i, i < m → shift^[i] (unit m 0) = unit m i
  | 0, _ => rfl
  | i + 1, h => by
    rw [Function.iterate_succ_apply', iterate_shift_unit i (by omega), shift_unit h]

/-- The unit vectors of length `m`, in order. -/
def units (m : ℕ) : List BitStr := (List.range m).map (unit m)

/-- **The unit vectors**, as the orbit of the first under the shift. -/
noncomputable def unitsF : PolyTimeFun Unary (List BitStr) :=
  congr ((recordIteratesProg shiftF (C 4 * X + C 5) esize_iterate_shift_le).comp
      ((PolyTimeFun.id _).pair (cons (const true) (zerosOf tail))))
    (fun u => units u.length) (by
      intro u
      simp only [comp_apply, pair_apply, id_apply, recordIteratesProg_apply, recordIterates]
      apply List.ext_getElem (by simp [units])
      intro i h1 h2
      simp only [List.getElem_ofFn, units, List.getElem_map, List.getElem_range]
      have e : (shiftF : BitStr → BitStr) = shift := funext shiftF_apply
      rw [e]
      simp only [List.length_ofFn] at h1
      rw [← iterate_shift_unit i h1, unit_eq]
      simp)

@[simp] theorem unitsF_apply (u : Unary) : unitsF u = units u.length := congr_apply _ _ _ _

theorem unit_eq_ofFn {m i : ℕ} (hi : i < m) :
    unit m i = List.ofFn fun j : Fin m => decide (j.val = i) := by
  rw [unit_eq]
  apply List.ext_getElem (by simp; omega)
  intro j h1 h2
  simp only [List.getElem_ofFn]
  rcases Nat.lt_trichotomy j i with h | rfl | h
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
    simp; omega
  · rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
    simp
  · rw [List.getElem_append_right (by simp; omega)]
    simp; omega

theorem toBits_single {s : ℕ} (i : Fin s) : CL.toBits (Pi.single i (1 : 𝔽₂)) = unit s i := by
  rw [unit_eq_ofFn i.isLt, CL.toBits]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h, Fin.val_ne_of_ne h]

theorem units_eq_map_finRange (s : ℕ) :
    units s = (List.finRange s).map fun i => CL.toBits (Pi.single i (1 : 𝔽₂)) := by
  apply List.ext_getElem (by simp [units])
  intro i h1 h2
  simp [units, toBits_single]

/-! ## The two-sided form -/

/-- The layout of a two-sided form: the lengths and offsets `((la, oa), (lb, ob))`. -/
abbrev Lay := (Unary × Unary) × (Unary × Unary)

/-- The layout of `(la, oa, lb, ob)`. -/
def lay (la oa lb ob : ℕ) : Lay := ((unary la, unary oa), (unary lb, unary ob))

/-- The constraint `⟨e, a_{oa..}⟩ + ⟨e, b_{ob..}⟩ = 0`. -/
def pairForm (la oa lb ob : ℕ) (e : BitStr) : BitStr := place la oa e ++ place lb ob e ++ [false]

/-- The two-sided form in polynomial time, on `(e, layout)`. -/
noncomputable def pairFormF : PolyTimeFun (BitStr × Lay) BitStr :=
  catF (catF (placeOf (fst.comp (fst.comp snd)) (snd.comp (fst.comp snd)) fst)
    (placeOf (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd)) fst)) (const [false])

@[simp] theorem pairFormF_apply (e : BitStr) (L : Lay) :
    pairFormF (e, L) = pairForm L.1.1.length L.1.2.length L.2.1.length L.2.2.length e := by
  simp [pairFormF, pairForm]

/-! ## Equality of windows -/

theorem eqCons_eq_units (la lb oa ob m : ℕ) :
    eqCons la lb oa ob m = (units m).map (pairForm la oa lb ob) := by
  simp [eqCons, units, pairForm]

/-- **The window equality constraints** `eqCons`, on `(layout, m)`. -/
noncomputable def eqConsF : PolyTimeFun (Lay × Unary) (List BitStr) :=
  (mapWith pairFormF).comp ((unitsF.comp snd).pair fst)

@[simp] theorem eqConsF_apply (L : Lay) (m : Unary) :
    eqConsF (L, m) = eqCons L.1.1.length L.2.1.length L.1.2.length L.2.2.length m.length := by
  simp [eqConsF, eqCons_eq_units]

theorem eqConsF_spec (la lb oa ob m : ℕ) :
    eqConsF (lay la oa lb ob, unary m) = eqCons la lb oa ob m := by
  simp [lay]

/-! ## Readable guards -/

/-- The rejecting constraint `rejectConstraint d`, `d` in unary. -/
noncomputable def rejectF : PolyTimeFun Unary BitStr :=
  catF (zerosOf (PolyTimeFun.id _)) (const [true])

@[simp] theorem rejectF_apply (u : Unary) : rejectF u = rejectConstraint u.length := by
  simp [rejectF, rejectConstraint]

/-- **The readable guard** `guardCons`, on `(b, d)`. -/
noncomputable def guardConsF : PolyTimeFun (Bool × Unary) (List BitStr) :=
  ite fst (const []) (cons (rejectF.comp snd) (const []))

@[simp] theorem guardConsF_apply (b : Bool) (d : Unary) :
    guardConsF (b, d) = guardCons b d.length := by
  cases b <;> simp [guardConsF, guardCons]

theorem guardConsF_spec (b : Bool) (d : ℕ) : guardConsF (b, unary d) = guardCons b d := by
  simp

/-! ## Equality on a coordinate set -/

/-- The bit mask of a coordinate set. -/
def maskOf {s : ℕ} (S : Finset (Fin s)) : BitStr := List.ofFn fun i => decide (i ∈ S)

@[simp] theorem length_maskOf {s : ℕ} (S : Finset (Fin s)) : (maskOf S).length = s := by
  simp [maskOf]

/-- The entries of `l` selected by the mask `m`. -/
def selectL {α : Type} (l : List α) (m : BitStr) : List α :=
  ((l.zip m).map fun p => if p.2 then [p.1] else []).flatten

theorem selectL_map {α β : Type} (f : β → α) (p : β → Bool) :
    ∀ l : List β, selectL (l.map f) (l.map p) = (l.filter p).map f
  | [] => rfl
  | b :: l => by
    have ih := selectL_map f p l
    simp only [selectL] at ih ⊢
    rw [List.map_cons, List.map_cons, List.zip_cons_cons, List.map_cons, List.flatten_cons, ih,
      List.filter_cons]
    cases p b <;> simp

/-- The selection by a mask in polynomial time, on `(l, m)`. -/
noncomputable def selectF {α : Type} [SizedEncoding α] :
    PolyTimeFun (List α × BitStr) (List α) :=
  RepProg.flattenF.comp ((map (ite snd (cons fst (const [])) (const []))).comp zip)

@[simp] theorem selectF_apply {α : Type} [SizedEncoding α] (l : List α) (m : BitStr) :
    selectF (l, m) = selectL l m := by
  simp only [selectF, comp_apply, zip_apply, map_apply, RepProg.flattenF_apply, selectL]
  congr 1

theorem projEqCons_eq_select {s : ℕ} (la lb oa ob : ℕ) (S : Finset (Fin s)) :
    projEqCons la lb oa ob S = (selectL (units s) (maskOf S)).map (pairForm la oa lb ob) := by
  rw [units_eq_map_finRange, maskOf, List.ofFn_eq_map, selectL_map, projEqCons, List.map_map]
  rfl

/-- **The coordinate-set equality constraints** `projEqCons`, on `(layout, mask)`. -/
noncomputable def projEqConsF : PolyTimeFun (Lay × BitStr) (List BitStr) :=
  (mapWith pairFormF).comp ((selectF.comp ((unitsF.comp (length.comp snd)).pair snd)).pair fst)

@[simp] theorem projEqConsF_apply (L : Lay) (m : BitStr) :
    projEqConsF (L, m) = (selectL (units m.length) m).map
      (pairForm L.1.1.length L.1.2.length L.2.1.length L.2.2.length) := by
  simp [projEqConsF]

theorem projEqConsF_spec {s : ℕ} (la lb oa ob : ℕ) (S : Finset (Fin s)) :
    projEqConsF (lay la oa lb ob, maskOf S) = projEqCons la lb oa ob S := by
  rw [projEqConsF_apply, projEqCons_eq_select, length_maskOf]
  simp [lay]

/-! ## Equality of duals -/

/-- The bits of `g` masked by `m`. -/
def andMask (g m : BitStr) : BitStr := (g.zip m).map fun p => p.1 && p.2

/-- The masking in polynomial time, on `(g, m)`. -/
noncomputable def andMaskF : PolyTimeFun (BitStr × BitStr) BitStr :=
  (map (andOf fst snd)).comp zip

@[simp] theorem andMaskF_apply (g m : BitStr) : andMaskF (g, m) = andMask g m := by
  simp [andMaskF, andMask]

theorem toBits_proj {s : ℕ} (S : Finset (Fin s)) (z : Fin s → 𝔽₂) :
    CL.toBits (proj S z) = andMask (CL.toBits z) (maskOf S) := by
  apply List.ext_getElem (by simp [andMask, CL.toBits, maskOf])
  intro i h1 h2
  simp only [CL.toBits, List.length_ofFn] at h1
  simp only [CL.toBits, andMask, maskOf, List.getElem_ofFn, List.getElem_map, List.getElem_zip,
    proj_apply]
  by_cases h : (⟨i, h1⟩ : Fin s) ∈ S <;> simp [h]

theorem dualCons_eq_map {s : ℕ} (la lb oa ob : ℕ) (S : Finset (Fin s))
    (gens : List (Fin s → 𝔽₂)) :
    dualCons la lb oa ob S gens =
      ((gens.map CL.toBits).map fun g => andMask g (maskOf S)).map (pairForm la oa lb ob) := by
  simp only [dualCons, List.map_map]
  apply List.map_congr_left
  intro z _
  simp [regForm, pairForm, toBits_proj]

/-- **The dual equality constraints** `dualCons`, on `(layout, mask, generators)`. -/
noncomputable def dualConsF : PolyTimeFun (Lay × BitStr × List BitStr) (List BitStr) :=
  (mapWith pairFormF).comp
    (((mapWith andMaskF).comp ((snd.comp snd).pair (fst.comp snd))).pair fst)

@[simp] theorem dualConsF_apply (L : Lay) (m : BitStr) (gs : List BitStr) :
    dualConsF (L, m, gs) = (gs.map fun g => andMask g m).map
      (pairForm L.1.1.length L.1.2.length L.2.1.length L.2.2.length) := by
  simp [dualConsF]

theorem dualConsF_spec {s : ℕ} (la lb oa ob : ℕ) (S : Finset (Fin s))
    (gens : List (Fin s → 𝔽₂)) :
    dualConsF (lay la oa lb ob, maskOf S, gens.map CL.toBits) = dualCons la lb oa ob S gens := by
  rw [dualConsF_apply, dualCons_eq_map]
  simp [lay]

/-! ## Re-indexed input constraints -/

/-- The parameters of a re-indexing: `((Q, R), ((lRa, lLa), (lRb, lLb)), (la, lb))`. -/
abbrev RParams := (Unary × Unary) × ((Unary × Unary) × (Unary × Unary)) × (Unary × Unary)

/-- The parameters of `reindex Q R lRa lLa lRb lLb la lb`. -/
def rparams (Q R lRa lLa lRb lLb la lb : ℕ) : RParams :=
  ((unary Q, unary R), ((unary lRa, unary lLa), (unary lRb, unary lLb)), (unary la, unary lb))

section Reindex

variable {ι : Type} [SizedEncoding ι]

/-- The vector `place2 n o₁ w₁ o₂ w₂`. -/
noncomputable def place2Of (n o₁ : PolyTimeFun ι Unary) (w₁ : PolyTimeFun ι BitStr)
    (o₂ : PolyTimeFun ι Unary) (w₂ : PolyTimeFun ι BitStr) : PolyTimeFun ι BitStr :=
  catF (catF (zerosOf o₁) w₁)
    (placeOf (subOf (subOf n o₁) (lenOf w₁)) (subOf (subOf o₂ o₁) (lenOf w₁)) w₂)

@[simp] theorem place2Of_apply (n o₁ : PolyTimeFun ι Unary) (w₁ : PolyTimeFun ι BitStr)
    (o₂ : PolyTimeFun ι Unary) (w₂ : PolyTimeFun ι BitStr) (a : ι) :
    place2Of n o₁ w₁ o₂ w₂ a =
      place2 (n a).length (o₁ a).length (w₁ a) (o₂ a).length (w₂ a) := by
  simp [place2Of, place2, Nat.sub_sub]

end Reindex

section ReindexProj

/-- The projections of the input `(c, params)` of the re-indexing. -/
noncomputable def rQ : PolyTimeFun (BitStr × RParams) Unary := fst.comp (fst.comp snd)
noncomputable def rR : PolyTimeFun (BitStr × RParams) Unary := snd.comp (fst.comp snd)
noncomputable def rRa : PolyTimeFun (BitStr × RParams) Unary :=
  fst.comp (fst.comp (fst.comp (snd.comp snd)))
noncomputable def rLa : PolyTimeFun (BitStr × RParams) Unary :=
  snd.comp (fst.comp (fst.comp (snd.comp snd)))
noncomputable def rRb : PolyTimeFun (BitStr × RParams) Unary :=
  fst.comp (snd.comp (fst.comp (snd.comp snd)))
noncomputable def rLb : PolyTimeFun (BitStr × RParams) Unary :=
  snd.comp (snd.comp (fst.comp (snd.comp snd)))
noncomputable def rla : PolyTimeFun (BitStr × RParams) Unary := fst.comp (snd.comp (snd.comp snd))
noncomputable def rlb : PolyTimeFun (BitStr × RParams) Unary := snd.comp (snd.comp (snd.comp snd))

end ReindexProj

/-- **The re-indexing** `reindex`, on `(c, params)`. -/
noncomputable def reindexF : PolyTimeFun (BitStr × RParams) BitStr :=
  let s₁ := catF rRa rLa
  let s₂ := catF s₁ rRb
  let s₃ := catF s₂ rLb
  ite (eqUOf (lenOf fst) (catF s₃ (const [()])))
    (catF (catF
      (place2Of rla rQ (takeOf fst rRa) (catF rQ rR) (takeOf (dropOf fst rRa) rLa))
      (place2Of rlb rQ (takeOf (dropOf fst s₁) rRb) (catF rQ rR) (takeOf (dropOf fst s₂) rLb)))
      (cons ((headD false).comp (dropOf fst s₃)) (const [])))
    (rejectF.comp (catF rla rlb))

theorem getD_eq_headD_drop (c : BitStr) (k : ℕ) : c.getD k false = (c.drop k).headD false := by
  simp [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]

@[simp] theorem reindexF_apply (c : BitStr) (P : RParams) :
    reindexF (c, P) = reindex P.1.1.length P.1.2.length P.2.1.1.1.length P.2.1.1.2.length
      P.2.1.2.1.length P.2.1.2.2.length P.2.2.1.length P.2.2.2.length c := by
  obtain ⟨⟨Q, R⟩, ⟨⟨lRa, lLa⟩, ⟨lRb, lLb⟩⟩, ⟨la, lb⟩⟩ := P
  simp [reindexF, rQ, rR, rRa, rLa, rRb, rLb, rla, rlb, reindex, Nat.add_assoc]

theorem reindexF_spec (Q R lRa lLa lRb lLb la lb : ℕ) (c : BitStr) :
    reindexF (c, rparams Q R lRa lLa lRb lLb la lb) = reindex Q R lRa lLa lRb lLb la lb c := by
  simp [rparams]

/-! ## The other orientation -/

/-- **The swapped constraint** `swapCon`, on `(c, (la, lb))`. -/
noncomputable def swapConF : PolyTimeFun (BitStr × (Unary × Unary)) BitStr :=
  catF (catF (takeOf (dropOf fst (snd.comp snd)) (fst.comp snd)) (takeOf fst (snd.comp snd)))
    (dropOf fst (catF (snd.comp snd) (fst.comp snd)))

@[simp] theorem swapConF_apply (c : BitStr) (la lb : Unary) :
    swapConF (c, (la, lb)) = swapCon la.length lb.length c := by
  simp [swapConF, swapCon]

/-- **The swapped constraints** of a list, on `(cs, (la, lb))`. -/
noncomputable def swapConsF : PolyTimeFun (List BitStr × (Unary × Unary)) (List BitStr) :=
  mapWith swapConF

@[simp] theorem swapConsF_apply (cs : List BitStr) (la lb : Unary) :
    swapConsF (cs, (la, lb)) = cs.map (swapCon la.length lb.length) := by
  simp [swapConsF]

theorem swapConsF_spec (cs : List BitStr) (la lb : ℕ) :
    swapConsF (cs, (unary la, unary lb)) = cs.map (swapCon la lb) := by
  simp

end MIPRE.Tailored.Intro

end


