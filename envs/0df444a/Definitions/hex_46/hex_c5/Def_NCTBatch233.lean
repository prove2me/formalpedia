-- Prove2me | Definitions.hex_46.hex_c5.Def_NCTBatch233
-- name    : NCTBatch233
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:55:09.450965+00:00
-- url     : https://prove2.me/theorems/46c57564-1f4d-50a8-8318-31ea4fb6eaa0
-- title:
--   Implementing the first hiding check
-- statement:
--   The first hiding condition is expressed as controlled linear constraints. The implementing program computes their coefficients from the permitted verifier data.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/Tailored/Intro/PauliConsUnit.lean
--   Companion modules in the same revision include MIPRE.Background.Tailored.Intro.PauliHide, MIPRE.Background.Tailored.Intro.PauliHideProg.

import Definitions.hex_95.hex_cb.Def_NCTBatch228
import Definitions.hex_a6.hex_55.Def_NCTBatch229
import Definitions.hex_55.hex_55.Def_NCTBatch171
import Definitions.hex_58.hex_85.Def_NCTBatch202
import Definitions.hex_dc.hex_30.Def_NCTBatch191
import Definitions.hex_a4.hex_e5.Def_NCTBatch197
import Definitions.hex_34.hex_d3.Def_NCTBatch117
import Definitions.hex_9f.hex_d9.Def_NCTBatch107

/- MIPRE.Background.Tailored.Intro.PauliHide -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# The first hiding edge as controlled linear constraints

The first hiding edge of the introspection verifier compares an `X`-basis Pauli answer `a` with
a Hide answer `(y, y', x)` of level `0`, three registers of `Q = 2^(2^j) k` bits. The kernel
reads the Pauli answer as the register `Π a = pauliProject (pauliDecode a)`: its field elements
expanded in the self-dual normal basis (`QLD.PauliFullAnswerProgram.registerVector`). The check
is the quotient relaxation `AuxiliaryQuotient.hidingPauli`: the duals of `y'` and of `Π a` under
the first stage of the conditionally linear function `P` agree, and `Π a` and `x` agree off the
first factor `S = P.factorOfPrefix 0 0`.

`Π` is `F₂`-linear in the answer bits (`pauliXProj`, `pauliXProj_eq`), so both halves are linear
checks on the two answers, with coefficients computed from `P`:

* for `z` in a list `gens` spanning the kernel of `stageLinear P 0 0`:
  `∑ zᵢ (proj S (Π a))ᵢ + ∑ zᵢ (proj S y')ᵢ = 0`, which over the whole list is the equality
  of duals (`AuxiliaryDual.registerDual_eq_iff_dot`, as in `MIPRE.Tailored.Intro.dualCons_iff`);
* for `i ∉ S`, enumerated along `List.finRange`: `(Π a)ᵢ = xᵢ`.

`hideChecks` writes them for the two answers at arbitrary offsets of one bit vector, and
`hideChecks_iff` is their meaning; `pauliHideCons` (Pauli answer first) and `pauliHideConsRev`
(Hide answer first) are the constraint lists of the two orientations of the edge, and
`pauliHideCons_iff`, `pauliHideConsRev_iff` the main theorems.

The file also records the byte round trip of the Pauli answers at their label lengths
(`answerBits_decodeBits_of_length`), for every label.
-/

noncomputable section

namespace MIPRE.Tailored.Intro.PauliHide

open Cost MIPRE.SAT MIPRE.LowDegree MIPRE.QLD MIPRE.QLD.PauliAnswerProgram
open MIPRE.Introspection MIPRE.Introspection.FieldTableProgram MIPRE.Tailored.Intro.PauliCons

/-! ## The byte round trip -/

/-- **The byte round trip of Pauli answers**: an answer of its label's length is the encoding of
its decoding, at every label. -/
theorem answerBits_decodeBits_of_length (k : ℕ) (hk : 1 ≤ k) (m : ℕ) (T : Ty) (a : BitStr)
    (ha : a.length = pauliLen m k T) :
    answerBits (shoupBinField k hk) (decodeBits (shoupBinField k hk) m 1 T a) = a :=
  answerBits_decodeBits k hk m 1 T a ((parser_iff_length k hk T m a).2 ha)

/-- The decoded answer has the format of the decoded question (any payloads). -/
theorem decodeBits_fmtOk (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) (j : ℕ) (T : Ty)
    (q a : BitStr) :
    (PauliBinaryProgram.questionOfBits k hk hodd j T q).fmtOk
      (decodeBits (shoupBinField k hk) (2 ^ j) 1 T a) = true :=
  DecisionKernel.Answer.pauliDecode_format k hk hodd j T q a

/-! ## Registers of the answer bits -/

variable {N : ℕ}

/-- The register of `s` bits starting at position `o`. -/
def regAt (N o s : ℕ) : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin s → ZMod 2) :=
  LinearMap.pi fun i : Fin s => getv N (o + i)

theorem regAt_eq {v : Fin N → ZMod 2} {o o' s : ℕ} {w : BitStr} (h : Reads v o w)
    (hw : o' + s ≤ w.length) : regAt N (o + o') s v = CL.ofBits s (w.drop o') := by
  funext i
  have := h (o' + i) (by omega)
  simp only [regAt, LinearMap.pi_apply, Nat.add_assoc, this, CL.ofBits, ofBool,
    List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem ofBits_append_left (s : ℕ) (u w : BitStr) (hu : u.length = s) :
    CL.ofBits s (u ++ w) = CL.ofBits s u := by
  funext i
  simp only [CL.ofBits, List.getD_append _ _ _ _ (show (i : ℕ) < u.length by omega)]

/-- The inner product with `w`, as a linear form. -/
def dotForm {s : ℕ} (w : Fin s → ZMod 2) : (Fin s → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := ∑ i, w i * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_left_comm]

@[simp] theorem dotForm_apply {s : ℕ} (w x : Fin s → ZMod 2) : dotForm w x = ∑ i, w i * x i :=
  rfl

variable (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) (j : ℕ)

/-- **The full Pauli register of the answer at position `o`**: the field element of entry `z`
is read at `o + z k` (`z` numbered by `cubeEnumeration`) and expanded in the self-dual normal
basis, in the numbering `registerNumbering`. -/
def pauliXProj (N o : ℕ) : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin (2 ^ 2 ^ j * k) → ZMod 2) :=
  LinearMap.pi fun i =>
    LinearMap.proj ((PauliFullAnswerProgram.registerNumbering (2 ^ j) k).symm i).2 ∘ₗ
      (shoupSelfDualNormalBasis k hk hodd).equivFun.toLinearMap ∘ₗ
        fldAt k hk N (o + (cubeEnumeration (2 ^ j)
          ((PauliFullAnswerProgram.registerNumbering (2 ^ j) k).symm i).1 : ℕ) * k)

/-- **`pauliXProj` reads the kernel's register of a Pauli answer** of its label's length, in
either basis. -/
theorem pauliXProj_eq (W : Bas) {v : Fin N → ZMod 2} {o : ℕ} {a : BitStr} (h : Reads v o a)
    (ha : a.length = pauliLen (2 ^ j) k (.pauli W)) :
    pauliXProj k hk hodd j N o v =
      DecisionKernel.Answer.pauliProject (shoupSelfDualNormalBasis k hk hodd)
        (DecisionKernel.Answer.pauliDecode (shoupBinField k hk) (2 ^ j) (.inl (.pauli W)) a) := by
  have hr := answerBits_decodeBits_of_length k hk (2 ^ j) (.pauli W) a ha
  have hf := decodeBits_format (shoupBinField k hk) (d := 1)
    (Question.pauli W : Question (shoupBinField k hk).carrier (2 ^ j)) a
  obtain ⟨g, hg⟩ := eq_pauliAns_of_fmtOk hf
  change decodeBits (shoupBinField k hk) (2 ^ j) 1 (.pauli W) a = _ at hg
  change _ = DecisionKernel.Answer.pauliProject (shoupSelfDualNormalBasis k hk hodd)
    (decodeBits (shoupBinField k hk) (2 ^ j) 1 (.pauli W) a)
  rw [hg] at hr ⊢
  rw [← hr] at h
  funext i
  simp only [pauliXProj, LinearMap.pi_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.coe_proj, Function.eval, read_pauliAns h, DecisionKernel.Answer.pauliProject,
    PauliFullAnswerProgram.registerVector]

/-! ## The checks -/

/-- The checks of the first hiding edge, for a Pauli answer at `oP` and a Hide answer
`(y, y', x)` at `oH`, its registers at `oH`, `oH + Q`, `oH + 2Q`. -/
def hideChecks (N oP oH : ℕ) {ℓ : ℕ} (P : CL.CLFun CL.𝔽₂ (Fin (2 ^ 2 ^ j * k)) ℓ)
    (gens : List (Fin (2 ^ 2 ^ j * k) → CL.𝔽₂)) : List (LinCheck N) :=
  gens.map (fun z => ⟨dotForm (CL.proj (P.factorOfPrefix 0 0) z) ∘ₗ
      (pauliXProj k hk hodd j N oP + regAt N (oH + 2 ^ 2 ^ j * k) (2 ^ 2 ^ j * k)), 0⟩) ++
    ((List.finRange (2 ^ 2 ^ j * k)).filter fun i => decide (i ∉ P.factorOfPrefix 0 0)).map
      fun i => ⟨LinearMap.proj i ∘ₗ (pauliXProj k hk hodd j N oP +
        regAt N (oH + 2 * (2 ^ 2 ^ j * k)) (2 ^ 2 ^ j * k)), 0⟩

/-- **The checks of the first hiding edge hold exactly when `hidingPauli` does**, for registers
read off the bit vector. -/
theorem hideChecks_iff {N oP oH ℓ : ℕ} (P : CL.CLFun CL.𝔽₂ (Fin (2 ^ 2 ^ j * k)) ℓ)
    (gens : List (Fin (2 ^ 2 ^ j * k) → CL.𝔽₂))
    (hgens : ∀ g ∈ gens, CLChecks.stageLinear P 0 0 g = 0)
    (hspan : ∀ z, CLChecks.stageLinear P 0 0 z = 0 →
      z ∈ Submodule.span CL.𝔽₂ {g | g ∈ gens})
    (v : Fin N → ZMod 2) (X Y Y' X' : Fin (2 ^ 2 ^ j * k) → CL.𝔽₂)
    (hX : pauliXProj k hk hodd j N oP v = X)
    (hY' : regAt N (oH + 2 ^ 2 ^ j * k) (2 ^ 2 ^ j * k) v = Y')
    (hX' : regAt N (oH + 2 * (2 ^ 2 ^ j * k)) (2 ^ 2 ^ j * k) v = X') :
    (∀ χ ∈ hideChecks k hk hodd j N oP oH P gens, χ.Holds v) ↔
      AuxiliaryQuotient.hidingPauli P X (Y, Y', X') := by
  simp only [hideChecks, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq]
  have hsplit : ∀ (p q : LinCheck N → Prop), (∀ χ, p χ ∨ q χ → χ.Holds v) ↔
      (∀ χ, p χ → χ.Holds v) ∧ (∀ χ, q χ → χ.Holds v) :=
    fun p q => ⟨fun h => ⟨fun χ hp => h χ (.inl hp), fun χ hq => h χ (.inr hq)⟩,
      fun h χ hpq => hpq.elim (h.1 χ) (h.2 χ)⟩
  rw [hsplit]
  simp only [forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, LinCheck.Holds,
    LinearMap.comp_apply, LinearMap.add_apply, hX, hY', hX', dotForm_apply, LinearMap.coe_proj,
    Function.eval, Pi.add_apply]
  unfold AuxiliaryQuotient.hidingPauli AuxiliaryDual.stageDual
  dsimp only
  rw [AuxiliaryDual.registerDual_eq_iff_dot]
  apply and_congr
  · have key : ∀ z : Fin (2 ^ 2 ^ j * k) → CL.𝔽₂,
        ∑ i, CL.proj (P.factorOfPrefix 0 0) z i * (X i + Y' i) =
          ∑ i, z i * CL.proj (P.factorOfPrefix 0 0) (Y' - X) i := by
      intro z
      rw [← sum_proj_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.sub_apply, sub_eq_add_neg, ZMod.neg_eq_self_mod_two, add_comm (Y' i)]
    simp only [key]
    constructor
    · intro h z hz
      let φ : (Fin (2 ^ 2 ^ j * k) → CL.𝔽₂) →ₗ[CL.𝔽₂] CL.𝔽₂ :=
        dotForm (CL.proj (P.factorOfPrefix 0 0) (Y' - X))
      have hker : Submodule.span CL.𝔽₂ {g | g ∈ gens} ≤ LinearMap.ker φ := by
        rw [Submodule.span_le]
        intro g hg
        change ∑ i, CL.proj (P.factorOfPrefix 0 0) (Y' - X) i * g i = 0
        simpa [mul_comm] using h g hg
      have := hker (hspan z hz)
      rw [LinearMap.mem_ker] at this
      change ∑ i, CL.proj (P.factorOfPrefix 0 0) (Y' - X) i * z i = 0 at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · intro h z hz
      exact h z (hgens z hz)
  · constructor
    · intro h
      funext i
      simp only [CL.proj_apply, Finset.mem_compl]
      split_ifs with hi
      · rfl
      · exact (zmod2_add_eq_zero _ _).1 (h i hi)
    · intro h i hi
      have := congrFun h i
      simp only [CL.proj_apply, Finset.mem_compl, hi, not_false_eq_true, ite_true] at this
      rw [zmod2_add_eq_zero]
      exact this

/-! ## The constraints of the two orientations -/

/-- **The constraints of the first hiding edge, Pauli answer first**: the Pauli answer has
`Q = 2^(2^j) k` bits and the Hide answer `3Q`. -/
def pauliHideCons {ℓ : ℕ} (P : CL.CLFun CL.𝔽₂ (Fin (2 ^ 2 ^ j * k)) ℓ)
    (gens : List (Fin (2 ^ 2 ^ j * k) → CL.𝔽₂)) : List BitStr :=
  (hideChecks k hk hodd j (4 * (2 ^ 2 ^ j * k)) 0 (2 ^ 2 ^ j * k) P gens).map LinCheck.toCon

/-- **The constraints of the first hiding edge, Hide answer first.** -/
def pauliHideConsRev {ℓ : ℕ} (P : CL.CLFun CL.𝔽₂ (Fin (2 ^ 2 ^ j * k)) ℓ)
    (gens : List (Fin (2 ^ 2 ^ j * k) → CL.𝔽₂)) : List BitStr :=
  (hideChecks k hk hodd j (4 * (2 ^ 2 ^ j * k)) (3 * (2 ^ 2 ^ j * k)) 0 P gens).map
    LinCheck.toCon

theorem length_of_mem_pauliHideCons {ℓ : ℕ} (P : CL.CLFun CL.𝔽₂ (Fin (2 ^ 2 ^ j * k)) ℓ)
    (gens : List (Fin (2 ^ 2 ^ j * k) → CL.𝔽₂)) {c : BitStr}
    (hc : c ∈ pauliHideCons k hk hodd j P gens) :
    c.length = pauliLen (2 ^ j) k (.pauli .X) + 3 * (2 ^ 2 ^ j * k) + 1 := by
  obtain ⟨χ, -, rfl⟩ := List.mem_map.1 hc
  rw [LinCheck.length_toCon, pauliLen_pauli]
  ring

theorem length_of_mem_pauliHideConsRev {ℓ : ℕ}
    (P : CL.CLFun CL.𝔽₂ (Fin (2 ^ 2 ^ j * k)) ℓ)
    (gens : List (Fin (2 ^ 2 ^ j * k) → CL.𝔽₂)) {c : BitStr}
    (hc : c ∈ pauliHideConsRev k hk hodd j P gens) :
    c.length = 3 * (2 ^ 2 ^ j * k) + pauliLen (2 ^ j) k (.pauli .X) + 1 := by
  obtain ⟨χ, -, rfl⟩ := List.mem_map.1 hc
  rw [LinCheck.length_toCon, pauliLen_pauli]
  ring

/-- The Hide registers read off a Hide answer at `oH`. -/
theorem hide_regs {v : Fin N → ZMod 2} {oH Q : ℕ} {y y' x : BitStr}
    (h : Reads v oH (y ++ y' ++ x))
    (hy : y.length = Q) (hy' : y'.length = Q) (hx : x.length = Q) :
    regAt N (oH + Q) Q v = CL.ofBits Q y' ∧ regAt N (oH + 2 * Q) Q v = CL.ofBits Q x := by
  constructor
  · rw [regAt_eq h (by simp; omega), List.append_assoc, List.drop_append_of_le_length (by omega),
      List.drop_eq_nil_of_le (by omega), List.nil_append, ofBits_append_left Q _ _ hy']
  · rw [regAt_eq h (by simp; omega), List.drop_append_of_le_length (by simp; omega)]
    rw [List.drop_eq_nil_of_le (by simp; omega), List.nil_append]

/-- **The first hiding edge as linear constraints, Pauli answer first.** -/
theorem pauliHideCons_iff {ℓ : ℕ} (P : CL.CLFun CL.𝔽₂ (Fin (2 ^ 2 ^ j * k)) ℓ)
    (gens : List (Fin (2 ^ 2 ^ j * k) → CL.𝔽₂))
    (hgens : ∀ g ∈ gens, CLChecks.stageLinear P 0 0 g = 0)
    (hspan : ∀ z, CLChecks.stageLinear P 0 0 z = 0 →
      z ∈ Submodule.span CL.𝔽₂ {g | g ∈ gens})
    (a y y' x : BitStr) (ha : a.length = pauliLen (2 ^ j) k (.pauli .X))
    (hy : y.length = 2 ^ 2 ^ j * k) (hy' : y'.length = 2 ^ 2 ^ j * k)
    (hx : x.length = 2 ^ 2 ^ j * k) :
    (∀ c ∈ pauliHideCons k hk hodd j P gens, Satisfies c (a ++ (y ++ y' ++ x) ++ [true])) ↔
      AuxiliaryQuotient.hidingPauli P
        (DecisionKernel.Answer.pauliProject (shoupSelfDualNormalBasis k hk hodd)
          (DecisionKernel.Answer.pauliDecode (shoupBinField k hk) (2 ^ j) (.inl (.pauli .X)) a))
        (CL.ofBits _ y, CL.ofBits _ y', CL.ofBits _ x) := by
  rw [pauliLen_pauli] at ha
  have hN : (a ++ (y ++ y' ++ x)).length = 4 * (2 ^ 2 ^ j * k) := by simp; omega
  simp only [pauliHideCons, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  rw [forall₂_congr fun χ _ => satisfies_toCon_iff χ _ hN]
  have hA := reads_left a (y ++ y' ++ x) hN.le
  have hB := reads_right a (y ++ y' ++ x) hN.le
  rw [ha] at hB
  obtain ⟨h1, h2⟩ := hide_regs hB hy hy' hx
  exact hideChecks_iff k hk hodd j P gens hgens hspan _ _ _ _ _
    (pauliXProj_eq k hk hodd j .X hA (by rw [ha, pauliLen_pauli])) h1 h2

/-- **The first hiding edge as linear constraints, Hide answer first.** -/
theorem pauliHideConsRev_iff {ℓ : ℕ} (P : CL.CLFun CL.𝔽₂ (Fin (2 ^ 2 ^ j * k)) ℓ)
    (gens : List (Fin (2 ^ 2 ^ j * k) → CL.𝔽₂))
    (hgens : ∀ g ∈ gens, CLChecks.stageLinear P 0 0 g = 0)
    (hspan : ∀ z, CLChecks.stageLinear P 0 0 z = 0 →
      z ∈ Submodule.span CL.𝔽₂ {g | g ∈ gens})
    (a y y' x : BitStr) (ha : a.length = pauliLen (2 ^ j) k (.pauli .X))
    (hy : y.length = 2 ^ 2 ^ j * k) (hy' : y'.length = 2 ^ 2 ^ j * k)
    (hx : x.length = 2 ^ 2 ^ j * k) :
    (∀ c ∈ pauliHideConsRev k hk hodd j P gens, Satisfies c ((y ++ y' ++ x) ++ a ++ [true])) ↔
      AuxiliaryQuotient.hidingPauli P
        (DecisionKernel.Answer.pauliProject (shoupSelfDualNormalBasis k hk hodd)
          (DecisionKernel.Answer.pauliDecode (shoupBinField k hk) (2 ^ j) (.inl (.pauli .X)) a))
        (CL.ofBits _ y, CL.ofBits _ y', CL.ofBits _ x) := by
  have ha' := ha
  rw [pauliLen_pauli] at ha'
  have hN : ((y ++ y' ++ x) ++ a).length = 4 * (2 ^ 2 ^ j * k) := by simp; omega
  simp only [pauliHideConsRev, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  rw [forall₂_congr fun χ _ => satisfies_toCon_iff χ _ hN]
  have hB := reads_left (y ++ y' ++ x) a hN.le
  have hA := reads_right (y ++ y' ++ x) a hN.le
  have hl : (y ++ y' ++ x).length = 3 * (2 ^ 2 ^ j * k) := by simp; omega
  rw [hl] at hA
  obtain ⟨h1, h2⟩ := hide_regs hB hy hy' hx
  exact hideChecks_iff k hk hodd j P gens hgens hspan _ _ _ _ _
    (pauliXProj_eq k hk hodd j .X hA ha) h1 h2

end MIPRE.Tailored.Intro.PauliHide

end

end

/- MIPRE.Background.Tailored.Intro.PauliHideProg -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/








section

/-!
# The first hiding edge's constraints as polynomial-time programs

`PauliHide.pauliHideCons` and `pauliHideConsRev` are lists of register forms
`∑ wᵣ ((Π a)ᵣ + xᵣ) = 0`, for `w` the masked generators `proj S z` and the unit vectors off `S`,
with `Π a` the kernel's register of the Pauli answer and `x` a register of the Hide answer. This
file computes them by programs (`Cost.PolyTimeFun`), from the kernel's parameter triple, the mask
of `S = P.factorOfPrefix 0 0` and the generators' bits; the mask and the generators are inputs,
computed elsewhere from the sampler.

The coefficient of a Hide bit is a coordinate of `w`. The coefficient of the Pauli bit `i` of
block `bb` is `∑_s C i s · w (bb, s)`, with `C i s` the `s`-th self-dual coordinate of the `i`-th
canonical (Shoup) basis element `bsh i` (`dot_pauliXProj_unitV`): `Π` expands each field element
of the answer in the self-dual basis. So with the rows `C i ·` computed once (`ctxProg`, by the
kernel's basis conversion `BasisProgram.toSelfDualRowsProg` on the identity rows), the Pauli
coefficients are those rows applied to each block of `w` (`coefProg`, `coefProg_eq`).

* `toCon_hideCon`, `toCon_hideCon_seg`: the constraint vector of a register form, position by
  position, and by segments of `Q` bits when the two registers sit at multiples of `Q`;
* `hideChecks_toCon`: `hideChecks` as such register forms;
* `pauliHideProg_eq`, `pauliHideRevProg_eq`: **the programs compute the constraint lists**,
  exactly, for every `P` and every list of generators.
-/

noncomputable section

namespace MIPRE.Tailored.Intro.PauliHideProg

open Cost MIPRE.SAT MIPRE.LowDegree MIPRE.QLD MIPRE.Introspection
open MIPRE.Introspection.FieldTableProgram MIPRE.Tailored.Intro.PauliCons
open MIPRE.Tailored.Intro.PauliHide

/-! ## Unit vectors -/

/-- The unit vector at `l`, in the form `LinCheck.toCon` evaluates. -/
abbrev unitV {N : ℕ} (l : Fin N) : Fin N → ZMod 2 := fun i => if l = i then 1 else 0

theorem getv_unitV {N : ℕ} (l : Fin N) (p : ℕ) :
    getv N p (unitV l) = if p = l then 1 else 0 := by
  unfold getv
  by_cases h : p < N
  · rw [dif_pos h]
    change (if l = ⟨p, h⟩ then (1 : ZMod 2) else 0) = _
    by_cases hp : p = l
    · rw [if_pos (Fin.ext hp.symm), if_pos hp]
    · rw [if_neg (fun he => hp (by rw [he])), if_neg hp]
  · rw [dif_neg h, if_neg (by omega)]
    rfl

/-- The block reading of `i·k` bits: `bb·k ≤ i₀ + k·bb₀ < bb·k + k` exactly when `bb = bb₀`. -/
theorem block_iff {k i₀ bb bb₀ : ℕ} (hi : i₀ < k) :
    (bb * k ≤ i₀ + k * bb₀ ∧ i₀ + k * bb₀ < bb * k + k) ↔ bb = bb₀ := by
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : (bb + 1) * k ≤ bb₀ * k := Nat.mul_le_mul_right _ h
      rw [Nat.succ_mul] at this
      rw [Nat.mul_comm k] at h2
      omega
    · have : (bb₀ + 1) * k ≤ bb * k := Nat.mul_le_mul_right _ h
      rw [Nat.succ_mul] at this
      rw [Nat.mul_comm k] at h1
      omega
  · rintro rfl
    rw [Nat.mul_comm k]
    omega

/-- The register coefficients of a register form. -/
theorem dot_regAt_unitV {N s : ℕ} (o : ℕ) (w : Fin s → ZMod 2) (l : Fin N) :
    ∑ r, w r * regAt N o s (unitV l) r =
      if h : o ≤ l ∧ (l : ℕ) < o + s then w ⟨l - o, by omega⟩ else 0 := by
  simp only [regAt, LinearMap.pi_apply, getv_unitV, mul_ite, mul_one, mul_zero]
  by_cases h : o ≤ (l : ℕ) ∧ (l : ℕ) < o + s
  · rw [dif_pos h, Finset.sum_eq_single ⟨l - o, by omega⟩]
    · rw [if_pos (by simp only; omega)]
    · intro r _ hr
      rw [if_neg]
      intro he
      exact hr (Fin.ext (by simp only; omega))
    · simp
  · rw [dif_neg h]
    exact Finset.sum_eq_zero fun r _ => if_neg (by omega)

/-- A window at `a·Q` read at the position `t + Q·σ` of the `σ`-th segment. -/
theorem seg_dite {Q : ℕ} (p σ a : ℕ) (t : Fin Q) (f : Fin Q → ZMod 2) (hp : p = t + Q * σ) :
    (if h : a * Q ≤ p ∧ p < a * Q + Q then
        f ⟨p - a * Q, by omega⟩ else 0) = if σ = a then f t else 0 := by
  subst hp
  by_cases hσ : σ = a
  · subst hσ
    have h : σ * Q ≤ (t : ℕ) + Q * σ ∧ (t : ℕ) + Q * σ < σ * Q + Q := by
      rw [Nat.mul_comm Q]; omega
    rw [dif_pos h, if_pos rfl]
    congr 1
    ext
    simp only
    rw [Nat.mul_comm Q]; omega
  · rw [if_neg hσ, dif_neg]
    intro h
    exact hσ ((block_iff t.2).1 h).symm

variable (k : ℕ) (hk : 1 ≤ k)

/-- The `i`-th element of the canonical (Shoup polynomial) basis. -/
def bsh (i : Fin k) : (shoupBinField k hk).carrier :=
  (shoupCoordinateEquiv k hk).symm (Pi.single i 1)

theorem fldAt_unitV {N : ℕ} (o : ℕ) (l : Fin N) :
    fldAt k hk N o (unitV l) =
      if h : o ≤ l ∧ (l : ℕ) < o + k then bsh k hk ⟨l - o, by omega⟩ else 0 := by
  apply (shoupCoordinateEquiv k hk).injective
  funext i
  simp only [fldAt, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply, LinearMap.pi_apply, getv_unitV]
  by_cases h : o ≤ (l : ℕ) ∧ (l : ℕ) < o + k
  · rw [dif_pos h]
    simp only [bsh, LinearEquiv.apply_symm_apply, Pi.single_apply, Fin.ext_iff]
    by_cases hi : (i : ℕ) = l - o
    · rw [if_pos hi, if_pos (by omega)]
    · rw [if_neg hi, if_neg (by omega)]
  · rw [dif_neg h, map_zero, Pi.zero_apply, if_neg (by omega)]

variable [NeZero k] (hodd : Odd k) (j : ℕ)

/-- The self-dual coordinates of the canonical basis: `C i s`. -/
def cm (i s : Fin k) : ZMod 2 := (shoupSelfDualNormalBasis k hk hodd).equivFun (bsh k hk i) s

/-- The coefficients of the Pauli bits in `∑ wᵣ (Π a)ᵣ`: at block `bb`, bit `i`,
`∑_s C i s · w (bb, s)`. -/
def coef (w : Fin (2 ^ 2 ^ j * k) → ZMod 2) : Fin (2 ^ 2 ^ j * k) → ZMod 2 := fun r =>
  ∑ s : Fin k, cm k hk hodd (finProdFinEquiv.symm r).2 s *
    w (finProdFinEquiv ((finProdFinEquiv.symm r).1, s))

set_option maxHeartbeats 600000 in
/-- **The Pauli coefficients of a register form.** -/
theorem dot_pauliXProj_unitV {N : ℕ} (o : ℕ) (w : Fin (2 ^ 2 ^ j * k) → ZMod 2) (l : Fin N) :
    ∑ r, w r * pauliXProj k hk hodd j N o (unitV l) r =
      if h : o ≤ l ∧ (l : ℕ) < o + 2 ^ 2 ^ j * k then coef k hk hodd j w ⟨l - o, by omega⟩
      else 0 := by
  rw [← (PauliFullAnswerProgram.registerNumbering (2 ^ j) k).sum_comp, Fintype.sum_prod_type]
  simp only [pauliXProj, LinearMap.pi_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.coe_proj, Function.eval, Equiv.symm_apply_apply]
  rw [← (cubeEnumeration (2 ^ j)).symm.sum_comp]
  simp only [Equiv.apply_symm_apply, PauliFullAnswerProgram.registerNumbering, Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map, Equiv.apply_symm_apply, Equiv.refl_apply, fldAt_unitV]
  split_ifs with hl
  · set r : Fin (2 ^ 2 ^ j * k) := ⟨l - o, by omega⟩
    obtain ⟨⟨bb₀, i₀⟩, hr⟩ : ∃ p, finProdFinEquiv p = r := ⟨_, finProdFinEquiv.apply_symm_apply r⟩
    have hrv : (l : ℕ) - o = i₀ + k * bb₀ := by
      have := congrArg Fin.val hr
      simp only [finProdFinEquiv, Equiv.coe_fn_mk] at this
      simp only [r] at this
      omega
    rw [Finset.sum_eq_single bb₀]
    · have hsymm : finProdFinEquiv.symm r = (bb₀, i₀) := by rw [← hr]; simp
      simp only [coef, hsymm]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hc : o + (bb₀ : ℕ) * k ≤ l ∧ (l : ℕ) < o + bb₀ * k + k := by
        have := (block_iff (bb := bb₀) (bb₀ := bb₀) i₀.2).2 rfl
        omega
      rw [dif_pos hc, mul_comm]
      unfold cm
      have hi : ∀ hlt : (l : ℕ) - (o + bb₀ * k) < k,
          (⟨(l : ℕ) - (o + bb₀ * k), hlt⟩ : Fin k) = i₀ :=
        fun _ => Fin.ext (by simp only; rw [Nat.mul_comm k] at hrv; omega)
      rw [hi]
    · intro bb _ hbb
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [dif_neg]
      · simp
      · intro hc
        apply hbb
        exact Fin.ext ((block_iff i₀.2).1 ⟨by omega, by omega⟩)
    · simp
  · refine Finset.sum_eq_zero fun bb _ => Finset.sum_eq_zero fun s _ => ?_
    rw [dif_neg]
    · simp
    · intro hc
      have : (bb : ℕ) * k + k ≤ 2 ^ 2 ^ j * k := by
        have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt bb.2)
        rwa [Nat.succ_mul] at this
      omega

/-- The register form `∑ wᵣ ((Π a)ᵣ + xᵣ)`, the Pauli register at `oP`, the other at `oR`. -/
def hideCon (N oP oR : ℕ) (w : Fin (2 ^ 2 ^ j * k) → ZMod 2) : LinCheck N :=
  ⟨dotForm w ∘ₗ (pauliXProj k hk hodd j N oP + regAt N oR (2 ^ 2 ^ j * k)), 0⟩

/-- **The constraint vector of a register form**, position by position. -/
theorem toCon_hideCon (N oP oR : ℕ) (w : Fin (2 ^ 2 ^ j * k) → ZMod 2) :
    (hideCon k hk hodd j N oP oR w).toCon =
      List.ofFn (fun l : Fin N => BinaryLinear.bit
        ((if h : oP ≤ l ∧ (l : ℕ) < oP + 2 ^ 2 ^ j * k then
            coef k hk hodd j w ⟨l - oP, by omega⟩ else 0) +
          (if h : oR ≤ l ∧ (l : ℕ) < oR + 2 ^ 2 ^ j * k then w ⟨l - oR, by omega⟩ else 0))) ++
        [false] := by
  unfold LinCheck.toCon
  congr 1
  apply congrArg List.ofFn
  funext l
  change BinaryLinear.bit (∑ i, w i * ((pauliXProj k hk hodd j N oP (unitV l) +
    regAt N oR (2 ^ 2 ^ j * k) (unitV l) : Fin (2 ^ 2 ^ j * k) → ZMod 2) i)) = _
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, dot_pauliXProj_unitV]
  rw [dot_regAt_unitV (N := N) (s := 2 ^ 2 ^ j * k) oR w l]

/-- **The constraint vector of a register form, by segments of `Q` bits**: the Pauli register
in segment `a`, the other in segment `b`. -/
theorem toCon_hideCon_seg (a b : ℕ) (hab : a ≠ b) (w : Fin (2 ^ 2 ^ j * k) → ZMod 2) :
    (hideCon k hk hodd j (4 * (2 ^ 2 ^ j * k)) (a * (2 ^ 2 ^ j * k)) (b * (2 ^ 2 ^ j * k))
        w).toCon =
      (List.ofFn fun σ : Fin 4 =>
        if (σ : ℕ) = a then CL.toBits (coef k hk hodd j w)
        else if (σ : ℕ) = b then CL.toBits w
        else List.replicate (2 ^ 2 ^ j * k) false).flatten ++ [false] := by
  rw [toCon_hideCon, CL.ofFn_eq_flatten_blocks]
  congr 2
  apply congrArg List.ofFn
  funext σ
  have hv : ∀ t : Fin (2 ^ 2 ^ j * k),
      ((finProdFinEquiv (σ, t) : Fin (4 * (2 ^ 2 ^ j * k))) : ℕ) = t + 2 ^ 2 ^ j * k * σ :=
    fun t => rfl
  have hr : (if (σ : ℕ) = a then CL.toBits (coef k hk hodd j w)
      else if (σ : ℕ) = b then CL.toBits w else List.replicate (2 ^ 2 ^ j * k) false) =
      List.ofFn fun t : Fin (2 ^ 2 ^ j * k) => BinaryLinear.bit
        ((if (σ : ℕ) = a then coef k hk hodd j w t else 0) + if (σ : ℕ) = b then w t else 0) := by
    by_cases ha : (σ : ℕ) = a
    · have hb : (σ : ℕ) ≠ b := by omega
      simp [ha, hab, CL.toBits, BinaryLinear.bit]
    · by_cases hb : (σ : ℕ) = b
      · simp [hb, Ne.symm hab, CL.toBits, BinaryLinear.bit]
      · simp [ha, hb, BinaryLinear.bit, List.ofFn_const]
  rw [hr]
  apply congrArg List.ofFn
  funext t
  rw [seg_dite _ (σ : ℕ) a t (coef k hk hodd j w) (hv t), seg_dite _ (σ : ℕ) b t w (hv t)]

/-! ## The constraints of `hideChecks` as register forms -/

theorem proj_eq_dotForm {s : ℕ} (i : Fin s) :
    (LinearMap.proj i : (Fin s → ZMod 2) →ₗ[ZMod 2] ZMod 2) = dotForm (Pi.single i 1) := by
  ext x
  simp [dotForm_apply, Pi.single_apply, @eq_comm _ i]

theorem flatten_map_ite {α β : Type*} (l : List α) (p : α → Bool) (g : α → β) :
    (l.map fun x => if p x then [] else [g x]).flatten = (l.filter fun x => !p x).map g := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [h, ih]

/-- **`hideChecks` by segments**: the register forms of `hideChecks` at offsets that are
multiples of `Q`. -/
theorem hideChecks_toCon {ℓ : ℕ} (P : CL.CLFun CL.𝔽₂ (Fin (2 ^ 2 ^ j * k)) ℓ)
    (gens : List (Fin (2 ^ 2 ^ j * k) → CL.𝔽₂)) (oP oH a b c : ℕ)
    (hoP : oP = a * (2 ^ 2 ^ j * k)) (hb' : oH + 2 ^ 2 ^ j * k = b * (2 ^ 2 ^ j * k))
    (hc' : oH + 2 * (2 ^ 2 ^ j * k) = c * (2 ^ 2 ^ j * k)) :
    (hideChecks k hk hodd j (4 * (2 ^ 2 ^ j * k)) oP oH P gens).map LinCheck.toCon =
      (gens.map fun z => (hideCon k hk hodd j (4 * (2 ^ 2 ^ j * k)) (a * (2 ^ 2 ^ j * k))
          (b * (2 ^ 2 ^ j * k)) (CL.proj (P.factorOfPrefix 0 0) z)).toCon) ++
        (((List.finRange (2 ^ 2 ^ j * k)).filter fun i => decide (i ∉ P.factorOfPrefix 0 0)).map
          fun i => (hideCon k hk hodd j (4 * (2 ^ 2 ^ j * k)) (a * (2 ^ 2 ^ j * k))
            (c * (2 ^ 2 ^ j * k)) (Pi.single i 1)).toCon) := by
  subst hoP
  simp only [hideChecks, List.map_append, List.map_map, hb', hc']
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, hideCon, proj_eq_dotForm]

/-! ## The programs -/

/-- The data the coefficient programs share: the self-dual coordinate rows of the canonical
basis, `k` and `2^j` in unary. -/
abbrev Ctx : Type := List BitStr × Unary × Unary

/-- The shared data, from the kernel's parameter triple. -/
def ctxProg : PolyTimeFun PauliSamplerParameters.Parameters Ctx :=
  (BasisProgram.toSelfDualRowsProg.comp
      (PolyTimeFun.fst.pair (BinaryLinear.identityBitsProg.comp PolyTimeFun.fst))).pair
    (PolyTimeFun.fst.pair (PolyTimeFun.snd.comp PolyTimeFun.snd))

/-- The coefficients of the Pauli bits of a register form `w`: block by block, the coordinate
rows applied to the block of `w`. -/
def coefProg : PolyTimeFun (BitStr × Ctx) BitStr :=
  BinaryBlock.flattenProg.comp ((PolyTimeFun.mapWith (BinaryLinear.applyBitsProg.comp
      (PolyTimeFun.snd.pair PolyTimeFun.fst))).comp
    ((FieldAnswerParser.rowsProg.comp
      ((FieldAnswerParser.scalePowerOfTwoProg.comp ((PolyTimeFun.const 1).pair
          (PolyTimeFun.snd.comp (PolyTimeFun.snd.comp PolyTimeFun.snd)))).pair
        ((PolyTimeFun.fst.comp (PolyTimeFun.snd.comp PolyTimeFun.snd)).pair
          PolyTimeFun.fst))).pair (PolyTimeFun.fst.comp PolyTimeFun.snd)))

/-- `Q` zeros, `Q` the length of the register form. -/
def zerosProg : PolyTimeFun (BitStr × Ctx) BitStr :=
  PolyTimeFun.replicate.comp ((PolyTimeFun.length.comp PolyTimeFun.fst).pair
    (PolyTimeFun.const false))

/-- The constraint of a register form: four segments of `Q` bits, the Pauli coefficients in
segment `a`, the form in segment `b`, zeros elsewhere, then `J`'s coefficient `0`. -/
def segProg (a b : ℕ) : PolyTimeFun (BitStr × Ctx) BitStr :=
  PolyTimeFun.append.comp ((BinaryBlock.flattenProg.comp (PolyTimeFun.listOf (List.ofFn
    fun σ : Fin 4 => if (σ : ℕ) = a then coefProg else if (σ : ℕ) = b then PolyTimeFun.fst
      else zerosProg))).pair (PolyTimeFun.const [false]))

/-- The input of the hiding programs: parameters, the mask of `S`, the generators. -/
abbrev HideInput : Type := PauliSamplerParameters.Parameters × BitStr × List BitStr

/-- The constraints of the generators. -/
def genFamily (a b : ℕ) : PolyTimeFun HideInput (List BitStr) :=
  (PolyTimeFun.mapWith ((segProg a b).comp ((AuxiliaryBits.mask.comp
      ((PolyTimeFun.fst.comp PolyTimeFun.snd).pair PolyTimeFun.fst)).pair
      (PolyTimeFun.snd.comp PolyTimeFun.snd)))).comp
    ((PolyTimeFun.snd.comp PolyTimeFun.snd).pair
      ((PolyTimeFun.fst.comp PolyTimeFun.snd).pair (ctxProg.comp PolyTimeFun.fst)))

/-- The constraints of the coordinates off the mask. -/
def offFamily (a c : ℕ) : PolyTimeFun HideInput (List BitStr) :=
  BinaryLinear.flattenBitsProg.comp ((PolyTimeFun.mapWith (PolyTimeFun.ite
      (PolyTimeFun.fst.comp PolyTimeFun.fst) (PolyTimeFun.const [])
      (PolyTimeFun.cons ((segProg a c).comp
        ((PolyTimeFun.snd.comp PolyTimeFun.fst).pair PolyTimeFun.snd))
        (PolyTimeFun.const [])))).comp
    ((PolyTimeFun.zip.comp ((PolyTimeFun.fst.comp PolyTimeFun.snd).pair
      (BinaryLinear.identityBitsProg.comp
        (PolyTimeFun.length.comp (PolyTimeFun.fst.comp PolyTimeFun.snd))))).pair
      (ctxProg.comp PolyTimeFun.fst)))

/-- **The first hiding edge's constraints, Pauli answer first, as a program.** -/
def pauliHideProg : PolyTimeFun HideInput (List BitStr) :=
  PolyTimeFun.append.comp ((genFamily 0 2).pair (offFamily 0 3))

/-- **The first hiding edge's constraints, Hide answer first, as a program.** -/
def pauliHideRevProg : PolyTimeFun HideInput (List BitStr) :=
  PolyTimeFun.append.comp ((genFamily 3 1).pair (offFamily 3 2))

/-! ## Correctness of the programs -/

omit [NeZero k] in
/-- The canonical bits of a field element are its coordinate vector. -/
theorem toBits_eq_vectorBits (x : (shoupBinField k hk).carrier) :
    (shoupBinField k hk).toBits x = BinaryLinear.vectorBits (shoupCoordinateEquiv k hk x) := by
  rw [shoupCoordinateEquiv_apply,
    BinaryLinear.vectorBits_vectorValue k _ ((shoupBinField k hk).length_toBits x)]

omit [NeZero k] in
theorem identityBits_eq :
    BinaryLinear.identityBits k = (shoupBinField k hk).vecBits (bsh k hk) := by
  apply List.ext_getElem (by simp [BinaryLinear.identityBits])
  intro i h1 h2
  simp only [BinaryLinear.identityBits, List.getElem_map, List.getElem_range, BinField.vecBits,
    List.getElem_ofFn]
  have hi : i < k := by simpa [BinaryLinear.identityBits] using h1
  rw [toBits_eq_vectorBits, bsh, LinearEquiv.apply_symm_apply]
  exact BinaryLinear.unitBits_eq_vectorBits (n := k) ⟨i, hi⟩

/-- The coordinate rows: row `i` is `C i ·`. -/
def cRows : List BitStr := List.ofFn fun i : Fin k => CL.toBits fun s => cm k hk hodd i s

theorem ctxProg_eq :
    ctxProg (unary k, unary j, unary (2 ^ j)) = (cRows k hk hodd, unary k, unary (2 ^ j)) := by
  simp only [ctxProg, PolyTimeFun.pair_apply, PolyTimeFun.comp_apply, PolyTimeFun.fst_apply,
    PolyTimeFun.snd_apply, BinaryLinear.identityBitsProg, PolyTimeFun.congr_apply, length_unary]
  rw [identityBits_eq k hk, BasisProgram.toSelfDualRowsProg_correct k hk hodd]
  rfl

omit [NeZero k] in
theorem toBits_blocks (w : Fin (2 ^ 2 ^ j * k) → ZMod 2) :
    CL.toBits w = (List.ofFn fun bb : Fin (2 ^ 2 ^ j) =>
      CL.toBits fun s : Fin k => w (finProdFinEquiv (bb, s))).flatten := by
  rw [CL.toBits, CL.ofFn_eq_flatten_blocks]
  rfl

theorem coefProg_eq (w : Fin (2 ^ 2 ^ j * k) → ZMod 2) :
    coefProg (CL.toBits w, cRows k hk hodd, unary k, unary (2 ^ j)) =
      CL.toBits (coef k hk hodd j w) := by
  have hmin : min (1 * 2 ^ 2 ^ j) (CL.toBits w).length = 2 ^ 2 ^ j := by
    rw [CL.length_toBits, one_mul]
    exact Nat.min_eq_left (Nat.le_mul_of_pos_right _ (by omega))
  simp only [coefProg, PolyTimeFun.comp_apply, PolyTimeFun.pair_apply, PolyTimeFun.fst_apply,
    PolyTimeFun.snd_apply, PolyTimeFun.const_apply, FieldAnswerParser.rowsProg_apply,
    FieldAnswerParser.scalePowerOfTwoProg_apply, length_unary, hmin,
    PolyTimeFun.mapWith_apply, BinaryLinear.applyBitsProg_apply, BinaryBlock.flattenProg_apply]
  rw [toBits_blocks k j w, toBits_blocks k j (coef k hk hodd j w)]
  have hlen := List.length_ofFn (f := fun bb : Fin (2 ^ 2 ^ j) =>
    CL.toBits fun s : Fin k => w (finProdFinEquiv (bb, s)))
  have hs := BinaryBlock.splitBlocks_flatten k (List.ofFn fun bb : Fin (2 ^ 2 ^ j) =>
    CL.toBits fun s : Fin k => w (finProdFinEquiv (bb, s))) (by
      intro v hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      simp)
  rw [hlen] at hs
  rw [hs]
  rw [List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext bb
  simp only [Function.comp_apply, BinaryLinear.applyBits, cRows, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply]
  change BinaryLinear.dotBits (BinaryLinear.vectorBits _) (BinaryLinear.vectorBits _) = _
  rw [BinaryLinear.dotBits_vectorBits]
  simp only [coef, Equiv.symm_apply_apply]
  rfl

theorem segProg_eq (a b : ℕ) (w : Fin (2 ^ 2 ^ j * k) → ZMod 2) :
    segProg a b (CL.toBits w, cRows k hk hodd, unary k, unary (2 ^ j)) =
      (List.ofFn fun σ : Fin 4 =>
        if (σ : ℕ) = a then CL.toBits (coef k hk hodd j w)
        else if (σ : ℕ) = b then CL.toBits w
        else List.replicate (2 ^ 2 ^ j * k) false).flatten ++ [false] := by
  simp only [segProg, PolyTimeFun.comp_apply, PolyTimeFun.pair_apply, PolyTimeFun.append_apply,
    PolyTimeFun.const_apply, BinaryBlock.flattenProg_apply, PolyTimeFun.listOf_apply,
    List.map_ofFn]
  congr 2
  apply congrArg List.ofFn
  funext σ
  simp only [Function.comp_apply]
  split_ifs
  · exact coefProg_eq k hk hodd j w
  · rfl
  · simp [zerosProg]

omit [NeZero k] in
theorem zip_indicator_identity (S : Finset (Fin (2 ^ 2 ^ j * k))) :
    (CL.indicatorBits S).zip (BinaryLinear.identityBits (2 ^ 2 ^ j * k)) =
      (List.finRange (2 ^ 2 ^ j * k)).map fun i =>
        (decide (i ∈ S), CL.toBits (Pi.single i 1 : Fin (2 ^ 2 ^ j * k) → ZMod 2)) := by
  apply List.ext_getElem (by simp [CL.indicatorBits, BinaryLinear.identityBits])
  intro i h1 h2
  have hi : i < 2 ^ 2 ^ j * k := by simpa using h2
  simp only [List.getElem_zip, CL.indicatorBits, List.getElem_ofFn, BinaryLinear.identityBits,
    List.getElem_map, List.getElem_range, List.getElem_finRange]
  congr 1
  exact BinaryLinear.unitBits_eq_vectorBits (n := 2 ^ 2 ^ j * k) ⟨i, hi⟩

theorem families_eq {ℓ : ℕ} (P : CL.CLFun CL.𝔽₂ (Fin (2 ^ 2 ^ j * k)) ℓ)
    (gens : List (Fin (2 ^ 2 ^ j * k) → CL.𝔽₂)) (a b c : ℕ) (hab : a ≠ b) (hac : a ≠ c) :
    PolyTimeFun.append ((genFamily a b) ((unary k, unary j, unary (2 ^ j)),
        CL.indicatorBits (P.factorOfPrefix 0 0), gens.map CL.toBits),
      (offFamily a c) ((unary k, unary j, unary (2 ^ j)),
        CL.indicatorBits (P.factorOfPrefix 0 0), gens.map CL.toBits)) =
      (gens.map fun z => (hideCon k hk hodd j (4 * (2 ^ 2 ^ j * k)) (a * (2 ^ 2 ^ j * k))
          (b * (2 ^ 2 ^ j * k)) (CL.proj (P.factorOfPrefix 0 0) z)).toCon) ++
        (((List.finRange (2 ^ 2 ^ j * k)).filter fun i => decide (i ∉ P.factorOfPrefix 0 0)).map
          fun i => (hideCon k hk hodd j (4 * (2 ^ 2 ^ j * k)) (a * (2 ^ 2 ^ j * k))
            (c * (2 ^ 2 ^ j * k)) (Pi.single i 1)).toCon) := by
  rw [PolyTimeFun.append_apply]
  congr 1
  · simp only [genFamily, PolyTimeFun.comp_apply, PolyTimeFun.pair_apply, PolyTimeFun.fst_apply,
      PolyTimeFun.snd_apply, PolyTimeFun.mapWith_apply, List.map_map, ctxProg_eq k hk hodd j]
    apply List.map_congr_left
    intro z _
    simp only [Function.comp_apply, AuxiliaryBits.mask_correct, segProg_eq k hk hodd j,
      toCon_hideCon_seg k hk hodd j a b hab]
  · simp only [offFamily, PolyTimeFun.comp_apply, PolyTimeFun.pair_apply, PolyTimeFun.fst_apply,
      PolyTimeFun.snd_apply, PolyTimeFun.mapWith_apply, ctxProg_eq k hk hodd j,
      PolyTimeFun.zip_apply,
      PolyTimeFun.length_apply, length_unary, BinaryLinear.identityBitsProg,
      BinaryLinear.flattenBitsProg, PolyTimeFun.congr_apply]
    have hlen : (CL.indicatorBits (P.factorOfPrefix 0 0)).length = 2 ^ 2 ^ j * k := by
      simp [CL.indicatorBits]
    rw [hlen, zip_indicator_identity, List.map_map]
    have hstep : ∀ i : Fin (2 ^ 2 ^ j * k),
        ((PolyTimeFun.fst.comp PolyTimeFun.fst).ite (PolyTimeFun.const [])
            (((segProg a c).comp ((PolyTimeFun.snd.comp PolyTimeFun.fst).pair
              PolyTimeFun.snd)).cons (PolyTimeFun.const [])) :
            PolyTimeFun ((Bool × BitStr) × Ctx) (List BitStr))
          ((decide (i ∈ P.factorOfPrefix 0 0),
            CL.toBits (Pi.single i 1 : Fin (2 ^ 2 ^ j * k) → ZMod 2)),
            cRows k hk hodd, unary k, unary (2 ^ j)) =
        if decide (i ∈ P.factorOfPrefix 0 0) then []
        else [(hideCon k hk hodd j (4 * (2 ^ 2 ^ j * k)) (a * (2 ^ 2 ^ j * k))
          (c * (2 ^ 2 ^ j * k)) (Pi.single i 1)).toCon] := by
      intro i
      simp only [PolyTimeFun.ite_apply, PolyTimeFun.comp_apply, PolyTimeFun.fst_apply,
        PolyTimeFun.const_apply, PolyTimeFun.cons_apply, PolyTimeFun.pair_apply,
        PolyTimeFun.snd_apply, segProg_eq k hk hodd j, toCon_hideCon_seg k hk hodd j a c hac]
    simp only [Function.comp_def]
    rw [List.map_congr_left (l := List.finRange (2 ^ 2 ^ j * k))
      (g := fun i => if decide (i ∈ P.factorOfPrefix 0 0) then []
        else [(hideCon k hk hodd j (4 * (2 ^ 2 ^ j * k)) (a * (2 ^ 2 ^ j * k))
          (c * (2 ^ 2 ^ j * k)) (Pi.single i 1)).toCon]) (fun i _ => hstep i)]
    rw [flatten_map_ite]
    congr 1
    simp only [decide_not]

/-- **`pauliHideProg` computes `pauliHideCons`**, from the kernel's parameter triple, the mask of
the first factor `S = P.factorOfPrefix 0 0` and the generators' bits. -/
theorem pauliHideProg_eq {ℓ : ℕ} (P : CL.CLFun CL.𝔽₂ (Fin (2 ^ 2 ^ j * k)) ℓ)
    (gens : List (Fin (2 ^ 2 ^ j * k) → CL.𝔽₂)) :
    pauliHideProg ((unary k, unary j, unary (2 ^ j)), CL.indicatorBits (P.factorOfPrefix 0 0),
        gens.map CL.toBits) = pauliHideCons k hk hodd j P gens := by
  rw [pauliHideCons, hideChecks_toCon k hk hodd j P gens 0 _ 0 2 3 (by simp) (by ring) (by ring),
    ← families_eq k hk hodd j P gens 0 2 3 (by decide) (by decide)]
  rfl

/-- **`pauliHideRevProg` computes `pauliHideConsRev`.** -/
theorem pauliHideRevProg_eq {ℓ : ℕ} (P : CL.CLFun CL.𝔽₂ (Fin (2 ^ 2 ^ j * k)) ℓ)
    (gens : List (Fin (2 ^ 2 ^ j * k) → CL.𝔽₂)) :
    pauliHideRevProg ((unary k, unary j, unary (2 ^ j)),
        CL.indicatorBits (P.factorOfPrefix 0 0), gens.map CL.toBits) =
      pauliHideConsRev k hk hodd j P gens := by
  rw [pauliHideConsRev, hideChecks_toCon k hk hodd j P gens _ 0 3 1 2 rfl (by ring) (by ring),
    ← families_eq k hk hodd j P gens 3 1 2 (by decide) (by decide)]
  rfl

end MIPRE.Tailored.Intro.PauliHideProg

end

end

/- MIPRE.Background.Tailored.Intro.PauliConsUnit -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The Pauli constraints at unit vectors

A linear check's constraint vector (`LinCheck.toCon`) is its value at the unit vectors of the
answer bits, then its target (`toCon_eq_ofFn`); the `k` coordinate checks of a field equation
`E(z) = κ` are the coordinates of `E` at the unit vectors (`fieldChecks_toCon`). A unit vector is
the bit vector of a unit bit string (`bitVec_unitBits`), so its value under a check of
`PauliCons` is the check's expression on the two answers that string decodes to: `line_value`,
`pauli_value`, `prb_value`, `bitEq_value` evaluate the checks of the line, table, probe and
bit-equality rules on readings of the answers. This is what the programs of
`PauliConsProg` compute.
-/

noncomputable section

namespace MIPRE.Tailored.Intro.PauliConsUnit

open Cost MIPRE.SAT MIPRE.LowDegree MIPRE.QLD MIPRE.QLD.PauliAnswerProgram
open MIPRE.Introspection.FieldTableProgram MIPRE.Tailored.Intro.PauliCons
open MIPRE.Tailored.Intro.PauliHideProg (unitV getv_unitV)
open MvPolynomial (eval)

variable {N : ℕ}

/-! ## Constraint vectors from unit evaluations -/

theorem toCon_eq_ofFn (χ : LinCheck N) :
    χ.toCon = (List.ofFn fun p => BinaryLinear.bit (χ.φ (unitV p))) ++
      [BinaryLinear.bit χ.c] := rfl

variable (k : ℕ) (hk : 1 ≤ k)

theorem bit_coord (x : (shoupBinField k hk).carrier) (s : Fin k) :
    BinaryLinear.bit (shoupCoordinateEquiv k hk x s) =
      ((shoupBinField k hk).toBits x).getD s false := by
  simp [shoupCoordinateEquiv_apply, BinaryLinear.vectorValue]

/-- The constraint vectors of a field equation: coordinate `s` of `E` at every unit vector. -/
theorem fieldChecks_toCon (E : (Fin N → ZMod 2) →ₗ[ZMod 2] (shoupBinField k hk).carrier)
    (κ : (shoupBinField k hk).carrier) :
    (fieldChecks k hk E κ).map LinCheck.toCon =
      List.ofFn fun s : Fin k =>
        (List.ofFn fun p : Fin N => ((shoupBinField k hk).toBits (E (unitV p))).getD s false) ++
          [((shoupBinField k hk).toBits κ).getD s false] := by
  simp only [fieldChecks, List.map_ofFn]
  apply congrArg List.ofFn
  funext s
  simp only [Function.comp_apply, toCon_eq_ofFn, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, LinearMap.coe_proj, Function.eval, bit_coord]

theorem toBits_zero : (shoupBinField k hk).toBits 0 = List.replicate k false := by
  rw [PauliHideProg.toBits_eq_vectorBits, map_zero]
  apply List.ext_getElem (by simp [BinaryLinear.vectorBits])
  intro i h1 h2
  simp [BinaryLinear.vectorBits, BinaryLinear.bit]

theorem bitVec_unitBits (p : Fin N) : bitVec N (BinaryLinear.unitBits N p) = unitV p := by
  funext l
  simp only [bitVec, BinaryLinear.unitBits, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range l.2, Option.map_some, Option.getD_some, unitV]
  by_cases h : (l : ℕ) = p
  · simp [h, Fin.ext_iff, ofBool]
  · have : ¬p = l := fun e => h (by rw [e])
    simp [h, this, ofBool]

/-! ## The values of the checks -/

variable {k hk} {M : ℕ} (v : Fin N → ZMod 2)

theorem line_value {n : ℕ} {oP oL : ℕ} (τ : (shoupBinField k hk).carrier)
    {f : Fin (n + 1) → (shoupBinField k hk).carrier} {a : (shoupBinField k hk).carrier}
    (hP : fldAt k hk N oP v = a) (hL : ∀ i : Fin (n + 1), fldAt k hk N (oL + i * k) v = f i) :
    ((∑ i : Fin (n + 1), LinearMap.mulRight (ZMod 2) (τ ^ (i : ℕ)) ∘ₗ
        fldAt k hk N (oL + i * k)) - fldAt k hk N oP) v = (∑ i, f i * τ ^ (i : ℕ)) + a := by
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.mulRight_apply, hP, hL, CharTwo.sub_eq_add]

theorem pauli_value {oP oQ : ℕ} (y : Fin M → (shoupBinField k hk).carrier)
    {h : (Fin M → Bool) → (shoupBinField k hk).carrier} {a : (shoupBinField k hk).carrier}
    (hP : fldAt k hk N oP v = a)
    (hQ : ∀ z, fldAt k hk N (oQ + (cubeEnumeration M z : ℕ) * k) v = h z) :
    ((∑ z : Fin M → Bool, LinearMap.mulRight (ZMod 2)
        (eval y (ind z : MvPolynomial (Fin M) (shoupBinField k hk).carrier)) ∘ₗ
          fldAt k hk N (oQ + (cubeEnumeration M z : ℕ) * k)) - fldAt k hk N oP) v =
      eval y (ldEnc h) + a := by
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.mulRight_apply, hP, hQ, CharTwo.sub_eq_add, ldEnc, map_sum, map_mul,
    MvPolynomial.eval_C]

theorem prb_value (r : (shoupBinField k hk).carrier) {oP oB : ℕ}
    {a : (shoupBinField k hk).carrier} {b : ZMod 2}
    (hP : fldAt k hk N oP v = a) (hB : getv N oB v = b) :
    (prbCheck k hk N r oP oB).φ v = prb a r + b := by
  simp only [prbCheck, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulRight_apply, hP,
    hB, prb]

theorem bitEq_value {o o' : ℕ} {b b' : ZMod 2} (h : getv N o v = b) (h' : getv N o' v = b') :
    (bitEq N o o').φ v = b + b' := by
  simp only [bitEq, LinearMap.add_apply, h, h']

end MIPRE.Tailored.Intro.PauliConsUnit

end

end


