-- Prove2me | Definitions.hex_61.hex_46.Def_NCTBatch245
-- name    : NCTBatch245
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T08:03:50.176406+00:00
-- url     : https://prove2.me/theorems/6146f615-cb7e-5236-8736-27cf763a30d1
-- title:
--   The constraint processor of the answer-reduced verifier
-- statement:
--   The processor computes the linear checks on a pair of questions after types have been removed. It implements the constraints of the reduced answer layout.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/Tailored/AnswerReduction/ArLpCost.lean
--   Companion modules in the same revision include MIPRE.Background.Tailored.AnswerReduction.ArLpCons, MIPRE.Background.Tailored.AnswerReduction.ArLp, MIPRE.Background.Tailored.AnswerReduction.ArCost.

import Definitions.hex_cf.hex_19.Def_NCTBatch242
import Definitions.hex_27.hex_06.Def_NCTBatch230
import Definitions.hex_72.hex_80.Def_NCTBatch163
import Definitions.hex_36.hex_62.Def_NCTBatch187
import Definitions.hex_5e.hex_bd.Def_NCTBatch159

/- MIPRE.Background.Tailored.AnswerReduction.ArLpCons -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The constraints at two detyped questions, as a program

Slice P4h of `planning/aldous-lyons-track.md`: the last stage of the answer-reduced verifier's
linear-constraints processor. From the parameters, the two questions' bits, the readable answers
and the constraints of the two questions' proof checks, it decodes the edge the two graph views sit
on by a finite table (`edgeF`), checks the readable lengths (`lenOkF`), and on the edge's pair of
types runs the four checks' programs (`finBranchF`), as the typed data does (`Typed.cons`):
`lpFinal_eq`. The proof checks need the circuits of the two seeds, which the routine's circuit
function computes from the input verifier's programs; the processor runs it, and the proof check,
as earlier stages on encodings (`ArRoutine.prfInF`, `proof_lX`, `proof_lY`), so that no program
has to be decoded from data.
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Cost Cost.PolyTimeFun MIPRE.CL MIPRE.CL.Detyping MIPRE.SAT MIPRE.Tailored.Intro

variable {t : ℕ} {ht : 1 ≤ t}

/-! ## The input -/

/-- **The input of the processor's last stage**: the parameters; the two questions' bits and the
two readable answers; Alice's and Bob's questions of the input sampler at the first question's
seed, then at the second's; the input verifier's programs, `(λ, μ, σ)` and the index. -/
abbrev LpIn : Type := ArParams × (BitStr × BitStr × BitStr × BitStr) ×
  (BitStr × BitStr × BitStr × BitStr) × ((Prog × Prog × Prog) × (ℕ × ℕ × ℕ) × ℕ)

def lP : PolyTimeFun LpIn ArParams := fst
def lX : PolyTimeFun LpIn BitStr := fst.comp (fst.comp snd)
def lY : PolyTimeFun LpIn BitStr := fst.comp (snd.comp (fst.comp snd))
def lA : PolyTimeFun LpIn BitStr := fst.comp (snd.comp (snd.comp (fst.comp snd)))
def lB : PolyTimeFun LpIn BitStr := snd.comp (snd.comp (snd.comp (fst.comp snd)))
def lAx : PolyTimeFun LpIn BitStr := fst.comp (fst.comp (snd.comp snd))
def lBx : PolyTimeFun LpIn BitStr := fst.comp (snd.comp (fst.comp (snd.comp snd)))
def lAy : PolyTimeFun LpIn BitStr := fst.comp (snd.comp (snd.comp (fst.comp (snd.comp snd))))
def lBy : PolyTimeFun LpIn BitStr := snd.comp (snd.comp (snd.comp (fst.comp (snd.comp snd))))
def lV : PolyTimeFun LpIn (Prog × Prog × Prog) := fst.comp (snd.comp (snd.comp snd))
def lLms : PolyTimeFun LpIn (ℕ × ℕ × ℕ) := fst.comp (snd.comp (snd.comp (snd.comp snd)))
def lN : PolyTimeFun LpIn ℕ := snd.comp (snd.comp (snd.comp (snd.comp snd)))

/-! ## The pieces of a question -/

/-- `D t = (2M + 1) t`, the number of a question's low-degree bits. -/
def dtF : PolyTimeFun ArParams Unary :=
  mulU.comp ((ap₂ append (ap₂ append pM pM) (const (unary 1))).pair pT)

/-- The vector part of a question's bits: after the graph view. -/
def vecF (q : PolyTimeFun LpIn BitStr) : PolyTimeFun LpIn BitStr :=
  ap₂ drop q (const (unary gdA))

/-- The low-degree bits of a question: the last `D t` bits of its vector part. -/
def ldbF (q : PolyTimeFun LpIn BitStr) : PolyTimeFun LpIn BitStr :=
  AnswerReduction.rightBP.comp ((vecF q).pair (dtF.comp lP))

/-- A question's readable length, by the calculator's function. -/
def lenRq (q : PolyTimeFun LpIn BitStr) : PolyTimeFun LpIn Unary :=
  lenF.comp (lP.pair (q.pair (const false)))

/-- A question's length. -/
def lenq (q : PolyTimeFun LpIn BitStr) : PolyTimeFun LpIn Unary :=
  ap₂ append (lenRq q) (lenF.comp (lP.pair (q.pair (const true))))

/-- The first question's length, `Na`. -/
def nAF : PolyTimeFun LpIn Unary := lenq lX
/-- The two questions' lengths, `N`. -/
def nF : PolyTimeFun LpIn Unary := ap₂ append (lenq lX) (lenq lY)

/-- The number of slots of a role. -/
def kF : Role → PolyTimeFun ArParams Unary
  | .oracle => ap₂ append (fst.comp (snd.comp lenParF)) (fst.comp (snd.comp (snd.comp lenParF)))
  | _ => const (unary 2)

/-- The number of coefficients of a codeword at a type. -/
def ncF : LIDT.CL.Ty → PolyTimeFun ArParams Unary
  | .point => const (unary 1)
  | .aline => fst.comp (snd.comp (snd.comp (snd.comp lenParF)))
  | .dline => snd.comp (snd.comp (snd.comp (snd.comp lenParF)))

/-- The gates of a circuit. -/
def gatesF : PolyTimeFun Circuit (List Gate) :=
  snd.comp (ofEncodeEq (fun C : Circuit => (C.inputs, C.gates)) fun _ => rfl)

@[simp] theorem gatesF_apply (C : Circuit) : gatesF C = C.gates := rfl

/-- The point coordinates of a question: the first run of its low-degree blocks. -/
def ptsF (q : PolyTimeFun LpIn BitStr) : PolyTimeFun LpIn (List BitStr) :=
  fst.comp (blkF.comp ((pT.comp lP).pair ((pM.comp lP).pair (ldbF q))))

/-! ## The checks at a pair of types -/

/-- The low-degree checks' input at a pair of types. -/
def ldInF (u v : Role × LIDT.CL.Ty) : PolyTimeFun LpIn LdCIn :=
  ((pT.comp lP).pair ((pJ.comp lP).pair ((pM.comp lP).pair (pD.comp lP)))).pair
    ((((kF u.1).comp lP).pair (nAF.pair nF)).pair
      (((const u.2).pair (ldbF lX)).pair ((const v.2).pair (ldbF lY))))

/-- The consistency checks' input at a pair of types. -/
def ccInF (u v : Role × LIDT.CL.Ty) : PolyTimeFun LpIn ConsIn :=
  (pT.comp lP).pair (((ncF u.2).comp lP).pair (nAF.pair (nF.pair ((rcF.comp lP).pair
    (const (u.1, v.1))))))

/-- The indifference checks' input of a question of type `r` at offset `o`. -/
def indInF (o : PolyTimeFun LpIn Unary) (r : Role × LIDT.CL.Ty) (q : PolyTimeFun LpIn BitStr) :
    PolyTimeFun LpIn IndCIn :=
  lP.pair (o.pair (nF.pair ((const r).pair (ldbF q))))

namespace ArRoutine

variable (R : ArRoutine)

/-- The circuit of a question's seed, from the input sampler's questions there. -/
def circQ (qa qb : PolyTimeFun LpIn BitStr) : PolyTimeFun LpIn Circuit :=
  R.circF.comp (lV.pair (lLms.pair (lN.pair (lP.pair (qa.pair qb)))))

/-- The proof check's input of a question at offset `o`, with readable answer `aR`. -/
def prfInF (o : PolyTimeFun LpIn Unary) (q aR qa qb : PolyTimeFun LpIn BitStr) :
    PolyTimeFun LpIn PrfIn :=
  lP.pair (o.pair (nF.pair ((ptsF q).pair (aR.pair (gatesF.comp (R.circQ qa qb))))))

end ArRoutine

/-! ## The edge and the lengths -/

/-- The edge two graph views sit on, Alice's first. -/
def selF (p : (Fin gdA → 𝔽₂) × (Fin gdA → 𝔽₂)) :
    Option ((Role × LIDT.CL.Ty) × (Role × LIDT.CL.Ty)) :=
  DeciderProgram.selectedEdge arGraph (pull graphEquiv.toEmbedding p.1)
    (pull graphEquiv.toEmbedding p.2)

/-- **The edge of two questions**, by a finite table on their graph views. -/
def edgeF : PolyTimeFun LpIn (Option ((Role × LIDT.CL.Ty) × (Role × LIDT.CL.Ty))) :=
  (finiteFunction selF).comp (((Program.readVector gdA).comp lX).pair
    ((Program.readVector gdA).comp lY))

/-- A unary number as a natural number. -/
def uNat : PolyTimeFun Unary ℕ := ap₂ addUnary (const 0) (PolyTimeFun.id _)

/-- **The length check**: both readable answers have their questions' readable lengths. -/
def lenOkF : PolyTimeFun LpIn Bool :=
  andF.comp ((ap₂ ArrayProg.eqNat (DeciderProgram.lengthNat.comp lA) (uNat.comp (lenRq lX))).pair
    (ap₂ ArrayProg.eqNat (DeciderProgram.lengthNat.comp lB) (uNat.comp (lenRq lY))))

/-! ## The last stage -/

/-- **The input of the processor's last stage**: the parameters, the two questions' bits and
readable answers, and the constraints of the two questions' proof checks, which earlier stages
compute. -/
abbrev LpFin : Type :=
  ArParams × (BitStr × BitStr × BitStr × BitStr) × (List BitStr × List BitStr)

/-- The typed view of the last stage's input, without input sampler questions or programs. -/
def embF : PolyTimeFun LpFin LpIn :=
  fst.pair ((fst.comp snd).pair ((const (([], [], [], []) : BitStr × BitStr × BitStr × BitStr)).pair
    (const ((default : Prog × Prog × Prog), ((0, 0, 0) : ℕ × ℕ × ℕ), (0 : ℕ)))))

/-- **The checks at a pair of types**: the low-degree checks at one role, the consistency checks
at one low-degree type, the indifference checks of each answer, and the proof check of each
oracle point answer, read off the input. -/
def finBranchF (u v : Role × LIDT.CL.Ty) : PolyTimeFun LpFin (List BitStr) :=
  let ld := if u.1 = v.1 then (ldConsF.comp (ldInF u v)).comp embF else const []
  let cc := if u.2 = v.2 then (consConsF.comp (ccInF u v)).comp embF else const []
  let i₁ := (indConsF.comp (indInF (const (unary 0)) u lX)).comp embF
  let i₂ := (indConsF.comp (indInF nAF v lY)).comp embF
  let p₁ := if u = (.oracle, .point) then fst.comp (snd.comp snd) else const []
  let p₂ := if v = (.oracle, .point) then snd.comp (snd.comp snd) else const []
  ap₂ append (ap₂ append (ap₂ append (ap₂ append (ap₂ append ld cc) i₁) i₂) p₁) p₂

/-- **The processor's last stage**: on the edge of the two questions, if the readable answers
have their lengths, the checks at the edge's pair of types; nothing otherwise. -/
def lpFinal : PolyTimeFun LpFin (List BitStr) :=
  ite (lenOkF.comp embF) (choose (edgeF.comp embF) (fun e => match e with
    | some (u, v) => finBranchF u v
    | none => const []) (const [])) (const [])

/-! ## Correctness of the pieces -/

theorem kF_arParams (t j d : ℕ) (L : PcpDims) (e : Data) (r : Role) :
    kF r (arParams t j d L e) = unary (slotsOf L r).length := by
  cases r <;> simp [kF, lenParF_arParams, lenPar, slotsOf, rOf, lOf, unary_append_unary]

theorem ncF_arParams (t j d : ℕ) (L : PcpDims) (e : Data) (S : LIDT.CL.Ty) :
    ncF S (arParams t j d L e) = unary (ncoef j d S) := by
  cases S <;> simp [ncF, lenParF_arParams, lenPar, ncoef]

theorem dtF_arParams (t j d : ℕ) (L : PcpDims) (e : Data) :
    dtF (arParams t j d L e) = unary (D j * t) := by
  apply unary_ext
  simp only [dtF, comp_apply, pair_apply, ap₂_apply, append_apply, const_apply, pM_arParams,
    pT_arParams, unary_append_unary, mulU_apply, length_unary, D]
  ring

/-- A typed view's indices are its type's. -/
theorem idxAt_of_typeOf {s : ℕ} {q : Coord (Role × LIDT.CL.Ty) (Fin s) → 𝔽₂}
    {u : Role × LIDT.CL.Ty} (h : typeOf arGraph q = some u) (κ : Bool) :
    idxAt (pull Function.Embedding.inl q) κ = (cntIdx u.1 κ, ncIdx u.2) := by
  unfold typeOf at h
  unfold idxAt
  cases hd : decodeView arGraph (pull Function.Embedding.inl q) with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    simp [h]

/-- The edge of two detyped questions is read off their selected edge. -/
theorem edgeOf_eq_selectedEdge {s : ℕ} (x y : Coord (Role × LIDT.CL.Ty) (Fin s) → 𝔽₂) :
    edgeOf arGraph x y = (DeciderProgram.selectedEdge arGraph (pull Function.Embedding.inl x)
      (pull Function.Embedding.inl y)).map fun uv =>
        ((uv.1, pull Function.Embedding.inr x), (uv.2, pull Function.Embedding.inr y)) := by
  unfold edgeOf DeciderProgram.selectedEdge
  cases select arGraph false (pull Function.Embedding.inl x) <;>
    cases select arGraph true (pull Function.Embedding.inl y) <;> try rfl
  dsimp only
  split_ifs <;> rfl

section Reads

variable {s : ℕ} (p : ArParams) (qx qy : Coord (Role × LIDT.CL.Ty) (Fin s) → 𝔽₂)
  (aR bR : BitStr) (w : BitStr × BitStr × BitStr × BitStr)
  (c : (Prog × Prog × Prog) × (ℕ × ℕ × ℕ) × ℕ)

/-- The input at two detyped questions. -/
abbrev lpIn : LpIn :=
  (p, (toBits (DeciderProgram.vectorEquiv s qx), toBits (DeciderProgram.vectorEquiv s qy), aR, bR),
    w, c)

theorem edgeF_lpIn : edgeF (lpIn p qx qy aR bR w c) =
    DeciderProgram.selectedEdge arGraph (pull Function.Embedding.inl qx)
      (pull Function.Embedding.inl qy) := by
  have hx := DeciderProgram.graphOfBits_register s qx
  have hy := DeciderProgram.graphOfBits_register s qy
  simp only [graphOfBits] at hx hy
  simp only [edgeF, comp_apply, pair_apply, finiteFunction_apply, Program.readVector_apply, lX, lY,
    fst_apply, snd_apply, selF]
  rw [show DeciderProgram.vectorEquiv s qx = push (registerEquiv s).toEmbedding qx from rfl,
    show DeciderProgram.vectorEquiv s qy = push (registerEquiv s).toEmbedding qy from rfl, hx, hy]

theorem lenF_lpIn_x {t j d : ℕ} {L : PcpDims} {e : Data} (hp : p = arParams t j d L e)
    {u : Role × LIDT.CL.Ty} (hu : typeOf arGraph qx = some u) (κ : Bool) :
    lenF (p, toBits (DeciderProgram.vectorEquiv s qx), κ) =
      unary (if κ then lenL t j d L u else lenR t j d L u) := by
  apply unary_ext
  rw [length_lenF, length_unary, hp, lenParF_arParams,
    show DeciderProgram.vectorEquiv s qx = push (registerEquiv s).toEmbedding qx from rfl,
    DeciderProgram.graphOfBits_register, idxAt_of_typeOf hu, lenOfIdx_lenPar]

theorem lenOkF_lpIn {t j d : ℕ} {L : PcpDims} {e : Data} (hp : p = arParams t j d L e)
    {u v : Role × LIDT.CL.Ty} (hu : typeOf arGraph qx = some u)
    (hv : typeOf arGraph qy = some v) :
    lenOkF (lpIn p qx qy aR bR w c) =
      decide (aR.length = lenR t j d L u ∧ bR.length = lenR t j d L v) := by
  have h1 := lenF_lpIn_x p qx hp hu false
  have h2 := lenF_lpIn_x p qy hp hv false
  simp only [Bool.false_eq_true, ite_false] at h1 h2
  simp only [lenOkF, comp_apply, pair_apply, andF_apply, ap₂_apply, ArrayProg.eqNat_apply,
    DeciderProgram.lengthNat_apply, lA, lB, lX, lY, lP, fst_apply, snd_apply, lenRq,
    const_apply, h1, h2, uNat, addUnary_apply, id_apply, length_unary, zero_add,
    Bool.decide_and]

end Reads

/-- **The family's selector is the introspection stage's selector program.** -/
theorem LdFamily.sel_chi (F : LdFamily) (n : ℕ) (a : Fq (F.t n) (F.ht n)) :
    (((F.sel n).χ a : Fin (2 ^ F.j n)) : ℕ) = Introspection.SeedProgram.selectorProg
      (unary (F.t n), unary (F.j n), (shoupBinField (F.t n) (F.ht n)).toBits a) :=
  (Introspection.SeedProgram.selectorProg_correct (shoupBinField (F.t n) (F.ht n)) (F.j n)
    (F.hjt n) a).symm

/-! ## The checks on the processor's input -/

section Parts

variable {j d : ℕ} {L : PcpDims} {e : Data} {rV : ℕ} {p : ArParams}
  (hp : p = arParams t j d L e)
  (qx qy : Coord (Role × LIDT.CL.Ty) (Fin (rV + D j * t)) → 𝔽₂) (aR bR : BitStr)
  (w : BitStr × BitStr × BitStr × BitStr) (c : (Prog × Prog × Prog) × (ℕ × ℕ × ℕ) × ℕ)
  {u v : Role × LIDT.CL.Ty} (hu : typeOf arGraph qx = some u) (hv : typeOf arGraph qy = some v)

include hp

/-- The low-degree bits of a question's vector part. -/
theorem ldbF_toBits (q : PolyTimeFun LpIn BitStr) (z : Coord (Role × LIDT.CL.Ty)
      (Fin (rV + D j * t)) → 𝔽₂) (inp : LpIn) (hpi : lP inp = p)
    (hq : q inp = toBits (DeciderProgram.vectorEquiv _ z)) :
    ldbF q inp = (toBits (pull Function.Embedding.inr z)).drop rV := by
  simp only [ldbF, comp_apply, pair_apply, vecF, ap₂_apply, const_apply, drop_apply,
    length_unary, hpi, hp, dtF_arParams, AnswerReduction.rightBP_apply, hq]
  rw [show DeciderProgram.vectorEquiv _ z = push (registerEquiv _).toEmbedding z from rfl,
    DeciderProgram.drop_register, length_toBits]
  congr 1
  omega

include hu hv

omit hv in
theorem nAF_lpIn : nAF (lpIn p qx qy aR bR w c) = unary (len t j d L u) := by
  have h1 := lenF_lpIn_x p qx hp hu false
  have h2 := lenF_lpIn_x p qx hp hu true
  simp only [Bool.false_eq_true, ite_false, ite_true] at h1 h2
  simp only [nAF, lenq, lenRq, ap₂_apply, comp_apply, pair_apply, lP, lX, fst_apply, snd_apply,
    const_apply, h1, h2, append_unary, len]

theorem nF_lpIn : nF (lpIn p qx qy aR bR w c) = unary (len t j d L u + len t j d L v) := by
  have h1 := lenF_lpIn_x p qx hp hu false
  have h2 := lenF_lpIn_x p qx hp hu true
  have h3 := lenF_lpIn_x p qy hp hv false
  have h4 := lenF_lpIn_x p qy hp hv true
  simp only [Bool.false_eq_true, ite_false, ite_true] at h1 h2 h3 h4
  simp only [nF, lenq, lenRq, ap₂_apply, comp_apply, pair_apply, lP, lX, lY, fst_apply, snd_apply,
    const_apply, h1, h2, h3, h4, append_unary, len]

theorem ldInF_lpIn : ldInF u v (lpIn p qx qy aR bR w c) =
    ldIn (t := t) (j := j) (d := d) (slotsOf L u.1).length (len t j d L u)
      (len t j d L u + len t j d L v) u.2 v.2 (pull Function.Embedding.inr qx)
      (pull Function.Embedding.inr qy) := by
  subst hp
  simp only [ldInF, pair_apply, comp_apply, const_apply, lP, fst_apply, pT_arParams,
    pJ_arParams, pM_arParams, pD_arParams, kF_arParams, nAF_lpIn rfl qx qy aR bR w c hu,
    nF_lpIn rfl qx qy aR bR w c hu hv,
    ldbF_toBits rfl lX qx (lpIn (arParams t j d L e) qx qy aR bR w c) rfl rfl,
    ldbF_toBits rfl lY qy (lpIn (arParams t j d L e) qx qy aR bR w c) rfl rfl]

theorem ccInF_lpIn : ccInF u v (lpIn p qx qy aR bR w c) =
    (unary t, unary (ncoef j d u.2), unary (len t j d L u), unary (len t j d L u + len t j d L v),
      unary (rSlots L).length, (u.1, v.1)) := by
  subst hp
  simp only [ccInF, pair_apply, comp_apply, const_apply, lP, fst_apply, pT_arParams,
    ncF_arParams, rcF_arParams, nAF_lpIn rfl qx qy aR bR w c hu, nF_lpIn rfl qx qy aR bR w c hu hv]

theorem indInF_lX : indInF (const (unary 0)) u lX (lpIn p qx qy aR bR w c) =
    (arParams t j d L e, unary 0, unary (len t j d L u + len t j d L v), u,
      (toBits (pull Function.Embedding.inr qx)).drop rV) := by
  subst hp
  simp only [indInF, pair_apply, const_apply, lP, fst_apply,
    nF_lpIn rfl qx qy aR bR w c hu hv,
    ldbF_toBits rfl lX qx (lpIn (arParams t j d L e) qx qy aR bR w c) rfl rfl]

theorem indInF_lY : indInF nAF v lY (lpIn p qx qy aR bR w c) =
    (arParams t j d L e, unary (len t j d L u), unary (len t j d L u + len t j d L v), v,
      (toBits (pull Function.Embedding.inr qy)).drop rV) := by
  subst hp
  simp only [indInF, pair_apply, const_apply, lP, fst_apply,
    nAF_lpIn rfl qx qy aR bR w c hu, nF_lpIn rfl qx qy aR bR w c hu hv,
    ldbF_toBits rfl lY qy (lpIn (arParams t j d L e) qx qy aR bR w c) rfl rfl]

end Parts

theorem ptsF_getD {j d : ℕ} {L : PcpDims} {e : Data} {rV : ℕ} {p : ArParams}
    (hp : p = arParams t j d L e) (q : PolyTimeFun LpIn BitStr)
    (z : Coord (Role × LIDT.CL.Ty) (Fin (rV + D j * t)) → 𝔽₂) (inp : LpIn) (hpi : lP inp = p)
    (hq : q inp = toBits (DeciderProgram.vectorEquiv _ z)) (hLM : L.m ≤ 2 ^ j) (X : Fin L.m) :
    (ptsF q inp).getD X [] = (shoupBinField t ht).toBits
      (ptm L hLM ((regs j).ptOf (ldPart t ht j rV (pull Function.Embedding.inr z))) X) := by
  have hX : (X : ℕ) < 2 ^ j := lt_of_lt_of_le X.2 hLM
  simp only [ptsF, comp_apply, pair_apply, fst_apply, hpi, hp, pT_arParams, pM_arParams,
    ldbF_toBits hp q z inp hpi hq, blkF_apply, blocks1_ldPart (ht := ht), BinField.vecBits]
  rw [List.getD_eq_getElem _ _ (by simpa using hX)]
  simp [ptm, Fin.castLE]

namespace ArRoutine

section Correct

variable (R : ArRoutine) (lam mu sigma n : ℕ) {ℓ : ℕ} (V : TailoredVerifier (ℓ + 1))

/-- **The processor's last stage's input** at two detyped questions of the answer-reduced game:
with the input sampler's questions at their seeds, and the input's programs. -/
abbrev qIn (qx qy : Coord (Role × LIDT.CL.Ty) (Fin (V.sampler.dim n +
      D ((R.fam lam mu sigma).j n) * (R.fam lam mu sigma).t n)) → 𝔽₂) (aR bR : BitStr) : LpIn :=
  lpIn (R.params lam mu sigma n) qx qy aR bR
    (toBits ((V.sampler.cl n .alice).eval (rolePart ((R.fam lam mu sigma).t n)
        ((R.fam lam mu sigma).j n) (V.sampler.dim n) (pull Function.Embedding.inr qx))),
      toBits ((V.sampler.cl n .bob).eval (rolePart ((R.fam lam mu sigma).t n)
        ((R.fam lam mu sigma).j n) (V.sampler.dim n) (pull Function.Embedding.inr qx))),
      toBits ((V.sampler.cl n .alice).eval (rolePart ((R.fam lam mu sigma).t n)
        ((R.fam lam mu sigma).j n) (V.sampler.dim n) (pull Function.Embedding.inr qy))),
      toBits ((V.sampler.cl n .bob).eval (rolePart ((R.fam lam mu sigma).t n)
        ((R.fam lam mu sigma).j n) (V.sampler.dim n) (pull Function.Embedding.inr qy))))
    (V.progs, (lam, mu, sigma), n)

/-- **The proof check of the first question**, an oracle point question, on the processor's
input. -/
theorem proof_lX (qx qy : Coord (Role × LIDT.CL.Ty) (Fin (V.sampler.dim n +
      D ((R.fam lam mu sigma).j n) * (R.fam lam mu sigma).t n)) → 𝔽₂) (aR bR : BitStr)
    {u v : Role × LIDT.CL.Ty} (hu : typeOf arGraph qx = some u)
    (hv : typeOf arGraph qy = some v) :
    proofConsF (R.prfInF (const (unary 0)) lX lA lAx lBx (R.qIn lam mu sigma n V qx qy aR bR)) =
      proofCons ((R.fam lam mu sigma).j n) (R.d lam mu sigma n) (R.L lam mu sigma n)
        (R.hLM lam mu sigma n)
        (len ((R.fam lam mu sigma).t n) ((R.fam lam mu sigma).j n) (R.d lam mu sigma n)
          (R.L lam mu sigma n) u + len ((R.fam lam mu sigma).t n) ((R.fam lam mu sigma).j n)
          (R.d lam mu sigma n) (R.L lam mu sigma n) v) 0
        (circOf (R.L lam mu sigma n) V n (R.circ lam mu sigma n V) (R.circ_wires lam mu sigma n V)
          (rolePart ((R.fam lam mu sigma).t n) ((R.fam lam mu sigma).j n) (V.sampler.dim n)
            (pull Function.Embedding.inr qx)))
        ((regs ((R.fam lam mu sigma).j n)).ptOf (ldPart ((R.fam lam mu sigma).t n)
          ((R.fam lam mu sigma).ht n) ((R.fam lam mu sigma).j n) (V.sampler.dim n)
          (pull Function.Embedding.inr qx))) aR :=
  proofConsF_eq (inp := R.prfInF (const (unary 0)) lX lA lAx lBx
      (R.qIn lam mu sigma n V qx qy aR bR)) rfl rfl (nF_lpIn rfl qx qy aR bR _ _ hu hv)
    (fun X => ptsF_getD rfl lX qx _ rfl rfl (R.hLM lam mu sigma n) X) _ (R.circ_wf _)
    (R.circ_wires lam mu sigma n V _) (R.circ_inputs' lam mu sigma n V _)
    (R.circ_size' lam mu sigma n V _) rfl rfl

/-- **The proof check of the second question**, an oracle point question, on the processor's
input. -/
theorem proof_lY (qx qy : Coord (Role × LIDT.CL.Ty) (Fin (V.sampler.dim n +
      D ((R.fam lam mu sigma).j n) * (R.fam lam mu sigma).t n)) → 𝔽₂) (aR bR : BitStr)
    {u v : Role × LIDT.CL.Ty} (hu : typeOf arGraph qx = some u)
    (hv : typeOf arGraph qy = some v) :
    proofConsF (R.prfInF nAF lY lB lAy lBy (R.qIn lam mu sigma n V qx qy aR bR)) =
      proofCons ((R.fam lam mu sigma).j n) (R.d lam mu sigma n) (R.L lam mu sigma n)
        (R.hLM lam mu sigma n)
        (len ((R.fam lam mu sigma).t n) ((R.fam lam mu sigma).j n) (R.d lam mu sigma n)
          (R.L lam mu sigma n) u + len ((R.fam lam mu sigma).t n) ((R.fam lam mu sigma).j n)
          (R.d lam mu sigma n) (R.L lam mu sigma n) v)
        (len ((R.fam lam mu sigma).t n) ((R.fam lam mu sigma).j n) (R.d lam mu sigma n)
          (R.L lam mu sigma n) u)
        (circOf (R.L lam mu sigma n) V n (R.circ lam mu sigma n V) (R.circ_wires lam mu sigma n V)
          (rolePart ((R.fam lam mu sigma).t n) ((R.fam lam mu sigma).j n) (V.sampler.dim n)
            (pull Function.Embedding.inr qy)))
        ((regs ((R.fam lam mu sigma).j n)).ptOf (ldPart ((R.fam lam mu sigma).t n)
          ((R.fam lam mu sigma).ht n) ((R.fam lam mu sigma).j n) (V.sampler.dim n)
          (pull Function.Embedding.inr qy))) bR :=
  proofConsF_eq (inp := R.prfInF nAF lY lB lAy lBy (R.qIn lam mu sigma n V qx qy aR bR))
    rfl (nAF_lpIn rfl qx qy aR bR _ _ hu) (nF_lpIn rfl qx qy aR bR _ _ hu hv)
    (fun X => ptsF_getD rfl lY qy _ rfl rfl (R.hLM lam mu sigma n) X) _
    (R.circ_wf _) (R.circ_wires lam mu sigma n V _) (R.circ_inputs' lam mu sigma n V _)
    (R.circ_size' lam mu sigma n V _) rfl rfl

/-- **The processor's last stage outputs the presented game's constraints**, at every pair of
detyped questions, given the constraints of the two questions' proof checks. -/
theorem lpFinal_eq (qx qy : Coord (Role × LIDT.CL.Ty) (Fin (V.sampler.dim n +
      D ((R.fam lam mu sigma).j n) * (R.fam lam mu sigma).t n)) → 𝔽₂) (aR bR : BitStr)
    {ℓ' : ℕ} (P : Bool → Role × LIDT.CL.Ty → CLFun (ZMod 2) (Fin (V.sampler.dim n +
      D ((R.fam lam mu sigma).j n) * (R.fam lam mu sigma).t n)) ℓ') (B : ℕ) :
    lpFinal (R.params lam mu sigma n, (toBits (DeciderProgram.vectorEquiv _ qx),
        toBits (DeciderProgram.vectorEquiv _ qy), aR, bR),
        (proofConsF (R.prfInF (const (unary 0)) lX lA lAx lBx (R.qIn lam mu sigma n V qx qy aR bR)),
          proofConsF (R.prfInF nAF lY lB lAy lBy (R.qIn lam mu sigma n V qx qy aR bR)))) =
      (arPresented (R.d lam mu sigma n) ((R.fam lam mu sigma).dvd n) ((R.fam lam mu sigma).sel n)
        (R.L lam mu sigma n) (R.hLM lam mu sigma n) V n (R.circ lam mu sigma n V)
        (R.circ_wires lam mu sigma n V) P B).cons qx qy aR bR := by
  set w₀ : BitStr × BitStr × BitStr × BitStr := ([], [], [], [])
  set c₀ : (Prog × Prog × Prog) × (ℕ × ℕ × ℕ) × ℕ := (default, (0, 0, 0), 0)
  have hemb : embF (R.params lam mu sigma n, (toBits (DeciderProgram.vectorEquiv _ qx),
      toBits (DeciderProgram.vectorEquiv _ qy), aR, bR),
      (proofConsF (R.prfInF (const (unary 0)) lX lA lAx lBx (R.qIn lam mu sigma n V qx qy aR bR)),
        proofConsF (R.prfInF nAF lY lB lAy lBy (R.qIn lam mu sigma n V qx qy aR bR)))) =
      lpIn (R.params lam mu sigma n) qx qy aR bR w₀ c₀ := rfl
  unfold arPresented presented TypedData.detype
  dsimp only
  rw [edgeOf_eq_selectedEdge]
  simp only [lpFinal, PolyTimeFun.ite_apply, choose_apply, comp_apply]
  rw [hemb, edgeF_lpIn]
  cases hs : DeciderProgram.selectedEdge arGraph (pull Function.Embedding.inl qx)
      (pull Function.Embedding.inl qy) with
  | none => simp
  | some uv =>
    obtain ⟨u, v⟩ := uv
    have hed : edgeOf arGraph qx qy =
        some ((u, pull Function.Embedding.inr qx), (v, pull Function.Embedding.inr qy)) := by
      rw [edgeOf_eq_selectedEdge, hs]; rfl
    obtain ⟨hu, hv, -, -⟩ := TypedData.typeOf_of_edgeOf arGraph hed
    dsimp only [Option.map_some]
    have hok : lenOkF (lpIn (R.params lam mu sigma n) qx qy aR bR w₀ c₀) =
        decide (aR.length = lenR _ _ _ (R.L lam mu sigma n) u ∧
          bR.length = lenR _ _ _ (R.L lam mu sigma n) v) :=
      lenOkF_lpIn _ qx qy aR bR _ _ rfl hu hv
    rw [hok]
    simp only [tdata, cons]
    by_cases hl : aR.length = lenR ((R.fam lam mu sigma).t n) ((R.fam lam mu sigma).j n)
        (R.d lam mu sigma n) (R.L lam mu sigma n) u ∧ bR.length = lenR ((R.fam lam mu sigma).t n)
        ((R.fam lam mu sigma).j n) (R.d lam mu sigma n) (R.L lam mu sigma n) v
    · rw [if_pos (by simpa using hl), if_pos hl]
      simp only [finBranchF, ap₂_apply, append_apply]
      congr 1; congr 1; congr 1; congr 1; congr 1
      · split_ifs with h
        · rw [comp_apply, hemb]
          exact (congrArg ldConsF.toFun (ldInF_lpIn rfl qx qy aR bR _ _ hu hv)).trans
            (ldConsF_eq _ (LdFamily.sel_chi _ n) _ _ _ _ _ _ _)
        · rfl
      · split_ifs with h
        · rw [comp_apply, hemb]
          exact (congrArg consConsF.toFun (ccInF_lpIn rfl qx qy aR bR _ _ hu hv)).trans
            (consConsF_eq _ _ _ _ _ _ _ _)
        · rfl
      · rw [comp_apply, hemb]
        exact (congrArg indConsF.toFun (indInF_lX rfl qx qy aR bR _ _ hu hv)).trans
          (indConsF_eq _ (LdFamily.sel_chi _ n) (R.hLM lam mu sigma n) _ _ _ _ _ _ _)
      · rw [comp_apply, hemb]
        exact (congrArg indConsF.toFun (indInF_lY rfl qx qy aR bR _ _ hu hv)).trans
          (indConsF_eq _ (LdFamily.sel_chi _ n) (R.hLM lam mu sigma n) _ _ _ _ _ _ _)
      · split_ifs with h
        · subst h
          exact R.proof_lX lam mu sigma n V qx qy aR bR hu hv
        · rfl
      · split_ifs with h
        · subst h
          exact R.proof_lY lam mu sigma n V qx qy aR bR hu hv
        · rfl
    · rw [if_neg (by simpa using hl), if_neg hl]
      rfl

end Correct

end ArRoutine


end MIPRE.Tailored.AnsRed.Typed

end
end

/- MIPRE.Background.Tailored.AnswerReduction.ArLp -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The linear-constraints processor of the answer-reduced verifier

Slice P4h of `planning/aldous-lyons-track.md`: the linear-constraints processor of the output
tailored verifier of the answer reduction, as a staged program. On `(n, x, y, a^R, b^R)`, with the
input verifier's programs and `(λ, μ, σ)` hardcoded, it runs

1. the routine's parameter program on `((λ, μ, σ), n)` (`ArRoutine.parCore`);
2. to 5. the input sampler on the marginal queries of Alice and Bob at the seeds of `x` and of
   `y`, through the universal machine;
6. and 7. the routine's circuit function on the input's programs, the parameters and the two
   questions at each seed, on its encoding;
8. and 9. the proof check of each question, on its encoding, the circuit's gates spliced in;

and then the last stage `lpFinal` on what it read. No stage decodes a program: the circuit
function and the proof check run on encodings assembled from the context.

* `lpRuns`: the run, and `lpD_lpIs`: the processor outputs the presented answer-reduced game's
  constraints at every pair of detyped questions.
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Cost Cost.PolyTimeFun MIPRE.CL MIPRE.CL.Detyping MIPRE.SAT

/-! ## Reading the context -/

/-- The hardcoded data, `(V.progs, λ, μ, σ)`, after `k` stages. -/
def hdL (k : ℕ) : PolyTimeFun Data Data := treeHead.comp (AnswerReduction.tails k)
/-- The input tuple `(n, x, y, a^R, b^R)`, after `k` stages. -/
def inL (k : ℕ) : PolyTimeFun Data Data := treeTail.comp (AnswerReduction.tails k)
/-- The index. -/
def nL (k : ℕ) : PolyTimeFun Data Data := treeHead.comp (inL k)
/-- The first question. -/
def xL (k : ℕ) : PolyTimeFun Data Data := treeHead.comp (treeTail.comp (inL k))
/-- The second question. -/
def yL (k : ℕ) : PolyTimeFun Data Data := treeHead.comp (treeTail.comp (treeTail.comp (inL k)))
/-- The first readable answer. -/
def aL (k : ℕ) : PolyTimeFun Data Data :=
  treeHead.comp (treeTail.comp (treeTail.comp (treeTail.comp (inL k))))
/-- The second readable answer. -/
def bL (k : ℕ) : PolyTimeFun Data Data :=
  treeTail.comp (treeTail.comp (treeTail.comp (treeTail.comp (inL k))))
/-- The input verifier's programs. -/
def progsL (k : ℕ) : PolyTimeFun Data Data := treeHead.comp (hdL k)
/-- `(λ, μ, σ)`. -/
def lmsL (k : ℕ) : PolyTimeFun Data Data := treeTail.comp (hdL k)

/-- The parameters, the first stage's result, after `k ≥ 1` stages. -/
def parL (k : ℕ) : PolyTimeFun Data ArParams := readParams.comp (AnswerReduction.res (k - 1))

/-- **The typed view of the context** after `k ≥ 1` stages: the parameters, the questions and the
readable answers, without input sampler questions or programs. -/
def preL (k : ℕ) : PolyTimeFun Data LpIn :=
  (parL k).pair (((Program.readBits.comp (xL k)).pair ((Program.readBits.comp (yL k)).pair
    ((Program.readBits.comp (aL k)).pair (Program.readBits.comp (bL k))))).pair
    ((const (([], [], [], []) : BitStr × BitStr × BitStr × BitStr)).pair
      (const ((default : Prog × Prog × Prog), ((0, 0, 0) : ℕ × ℕ × ℕ), (0 : ℕ)))))

/-! ## The stages' arguments -/

/-- Stage 1's argument: `((λ, μ, σ), n)`. -/
def argParL : PolyTimeFun Data Data := ap₂ treePair (lmsL 0) (nL 0)

/-- The seed bits of a question, after `k ≥ 1` stages: its vector part before the low-degree
bits. -/
def seedL (k : ℕ) (q : ℕ → PolyTimeFun Data Data) : PolyTimeFun Data BitStr :=
  AnswerReduction.leftBP.comp ((ap₂ drop (Program.readBits.comp (q k)) (const (unary gdA))).pair
    (dtF.comp (parL k)))

/-- A marginal call's argument, after `k` stages: the input sampler's program and the query
`(n, marginal w (ℓ + 1) z)` at the seed `z` of a question. -/
def argMgL (ℓ k : ℕ) (q : ℕ → PolyTimeFun Data Data) (w : Player) : PolyTimeFun Data Data :=
  ap₂ treePair (treeHead.comp (progsL k)) (ap₂ treePair (nL k) (Program.encoded.comp
    ((const (1 : ℕ)).pair ((const w).pair ((const (ℓ + 1)).pair ((seedL k q).pair
      (const ([] : BitStr))))))))

/-- A circuit stage's argument, after `k` stages: the encoding of the circuit function's input,
from the input's programs, `(λ, μ, σ)`, the index, the parameters and the input sampler's
questions `rA` and `rB` stages back, read as bit strings — so that the argument is an encoding on
every input, whatever the input sampler output. -/
def argCircL (k rA rB : ℕ) : PolyTimeFun Data Data :=
  ap₂ treePair (progsL k) (ap₂ treePair (lmsL k) (ap₂ treePair (nL k) (ap₂ treePair
    (AnswerReduction.res (k - 1)) (ap₂ treePair
      (Program.encoded.comp (Program.readBits.comp (AnswerReduction.res rA)))
      (Program.encoded.comp (Program.readBits.comp (AnswerReduction.res rB)))))))

/-- A proof stage's argument, after `k` stages: the encoding of the proof check's input of a
question at offset `o`, with readable answer `a` read as a bit string, the gates of the circuit
`rC` stages back. -/
def argPrfL (k rC : ℕ) (o : PolyTimeFun LpIn Unary) (q : PolyTimeFun LpIn BitStr)
    (a : ℕ → PolyTimeFun Data Data) : PolyTimeFun Data Data :=
  ap₂ treePair (AnswerReduction.res (k - 1)) (ap₂ treePair (Program.encoded.comp (o.comp (preL k)))
    (ap₂ treePair (Program.encoded.comp (nF.comp (preL k))) (ap₂ treePair
      (Program.encoded.comp ((ptsF q).comp (preL k))) (ap₂ treePair
        (Program.encoded.comp (Program.readBits.comp (a k)))
        (treeTail.comp (AnswerReduction.res rC))))))

/-- A list of bit strings from its encoding. -/
def readBL : PolyTimeFun Data (List BitStr) := (map Program.readBits).comp AnswerReduction.rawListP

/-- The last stage's reader, after the nine stages. -/
def finRead : PolyTimeFun Data LpFin :=
  (parL 9).pair (((Program.readBits.comp (xL 9)).pair ((Program.readBits.comp (yL 9)).pair
    ((Program.readBits.comp (aL 9)).pair (Program.readBits.comp (bL 9))))).pair
    ((readBL.comp (AnswerReduction.res 1)).pair (readBL.comp (AnswerReduction.res 0))))

namespace ArRoutine

variable (R : ArRoutine)

/-- **The processor's core**, on `((V.progs, λ, μ, σ), (n, x, y, a^R, b^R))`, for an input sampler
of level `ℓ + 1`. -/
def lpCore (ℓ : ℕ) : Prog :=
  seqProg (AnswerReduction.stg argParL R.parCore) <|
  seqProg (AnswerReduction.stg (argMgL ℓ 1 xL .alice) selfUniversal.univ) <|
  seqProg (AnswerReduction.stg (argMgL ℓ 2 xL .bob) selfUniversal.univ) <|
  seqProg (AnswerReduction.stg (argMgL ℓ 3 yL .alice) selfUniversal.univ) <|
  seqProg (AnswerReduction.stg (argMgL ℓ 4 yL .bob) selfUniversal.univ) <|
  seqProg (AnswerReduction.stg (argCircL 5 3 2) R.circF.code) <|
  seqProg (AnswerReduction.stg (argCircL 6 2 1) R.circF.code) <|
  seqProg (AnswerReduction.stg (argPrfL 7 1 (const (unary 0)) lX aL) proofConsF.code) <|
  seqProg (AnswerReduction.stg (argPrfL 8 1 nAF lY bL) proofConsF.code)
    (lpFinal.comp finRead).code

theorem lpCore_closed (ℓ : ℕ) : (R.lpCore ℓ).WellScoped 1 := by
  have hu := selfUniversal.closed
  have hc := R.circF.closed
  have hp := proofConsF.closed
  exact seqProg_closed (AnswerReduction.stg_closed _ R.closed) <|
    seqProg_closed (AnswerReduction.stg_closed _ hu) <|
    seqProg_closed (AnswerReduction.stg_closed _ hu) <|
    seqProg_closed (AnswerReduction.stg_closed _ hu) <|
    seqProg_closed (AnswerReduction.stg_closed _ hu) <|
    seqProg_closed (AnswerReduction.stg_closed _ hc) <|
    seqProg_closed (AnswerReduction.stg_closed _ hc) <|
    seqProg_closed (AnswerReduction.stg_closed _ hp) <|
    seqProg_closed (AnswerReduction.stg_closed _ hp) (PolyTimeFun.closed _)

/-- **The linear-constraints processor**, for the input programs `V` and `(λ, μ, σ)`. -/
def lpD (ℓ : ℕ) (V : Prog × Prog × Prog) (lam mu sigma : ℕ) : Decider :=
  ⟨hardcode (R.lpCore ℓ) (encode (V, lam, mu, sigma)), hardcode_wellScoped (R.lpCore_closed ℓ) _⟩

/-- Its program, from the input programs and `(λ, μ, σ)`, in polynomial time. -/
def lpPF (ℓ : ℕ) : PolyTimeFun ((Prog × Prog × Prog) × ℕ × ℕ × ℕ) Prog :=
  (PolyTimeFun.smn ((Prog × Prog × Prog) × ℕ × ℕ × ℕ)).comp
    ((const (R.lpCore ℓ)).pair (PolyTimeFun.id _))

theorem lpPF_eq (ℓ : ℕ) (V : Prog × Prog × Prog) (lam mu sigma : ℕ) :
    R.lpPF ℓ (V, lam, mu, sigma) = (R.lpD ℓ V lam mu sigma).prog :=
  rfl

end ArRoutine

/-! ## The run -/

theorem readBL_encode (l : List BitStr) : readBL (encode l) = l := by
  simp only [readBL, comp_apply, AnswerReduction.rawListP, ofEncodeEq_apply,
    AnswerReduction.rawList_encode, map_apply, List.map_map]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun s _ => Program.readBits_encode s

/-- The seed bits of a question's bits are its role part's. -/
theorem leftBP_rolePart {t j rV : ℕ} (y : Fin (rV + D j * t) → 𝔽₂) :
    AnswerReduction.leftBP (toBits y, unary (D j * t)) = toBits (rolePart t j rV y) := by
  rw [AnswerReduction.leftBP_apply, length_toBits, length_unary, Nat.add_sub_cancel, rolePart,
    take_toBits]

namespace ArRoutine

section Run

variable (R : ArRoutine) (lam mu sigma n : ℕ) {ℓ : ℕ} (V : TailoredVerifier (ℓ + 1))
  (qx qy : Coord (Role × LIDT.CL.Ty) (Fin (V.sampler.dim n +
    D ((R.fam lam mu sigma).j n) * (R.fam lam mu sigma).t n)) → 𝔽₂) (aR bR : BitStr)

/-- The core's input. -/
abbrev lpX0 : Data := .cons (encode (V.progs, lam, mu, sigma))
  (encode (n, toBits (DeciderProgram.vectorEquiv _ qx), toBits (DeciderProgram.vectorEquiv _ qy),
    aR, bR))

/-- A question's seed, as a question of the input verifier. -/
abbrev seedOf (q : Coord (Role × LIDT.CL.Ty) (Fin (V.sampler.dim n +
    D ((R.fam lam mu sigma).j n) * (R.fam lam mu sigma).t n)) → 𝔽₂) : V.Questions n :=
  rolePart ((R.fam lam mu sigma).t n) ((R.fam lam mu sigma).j n) (V.sampler.dim n)
    (pull Function.Embedding.inr q)

/-- The input sampler's question of player `w` at a question's seed, as data. -/
abbrev margD (w : Player) (q : Coord (Role × LIDT.CL.Ty) (Fin (V.sampler.dim n +
    D ((R.fam lam mu sigma).j n) * (R.fam lam mu sigma).t n)) → 𝔽₂) : Data :=
  encode (toBits ((V.sampler.cl n w).eval (R.seedOf lam mu sigma n V q)))

theorem seedL_eq (k : ℕ) (X : Data) (q : ℕ → PolyTimeFun Data Data)
    (z : Coord (Role × LIDT.CL.Ty) (Fin (V.sampler.dim n +
      D ((R.fam lam mu sigma).j n) * (R.fam lam mu sigma).t n)) → 𝔽₂)
    (hp : AnswerReduction.res (k - 1) X = encode (R.params lam mu sigma n))
    (hq : q k X = encode (toBits (DeciderProgram.vectorEquiv _ z))) :
    seedL k q X = toBits (R.seedOf lam mu sigma n V z) := by
  simp only [seedL, comp_apply, pair_apply, ap₂_apply, const_apply, drop_apply, length_unary,
    hq, Program.readBits_encode, parL, hp, readParams_encode, ArRoutine.params, dtF_arParams]
  rw [show DeciderProgram.vectorEquiv _ z = push (registerEquiv _).toEmbedding z from rfl,
    DeciderProgram.drop_register, leftBP_rolePart]

/-- A marginal call's argument is the query at the question's seed. -/
theorem argMgL_eq (k : ℕ) (X : Data) (q : ℕ → PolyTimeFun Data Data) (w : Player)
    (z : Coord (Role × LIDT.CL.Ty) (Fin (V.sampler.dim n +
      D ((R.fam lam mu sigma).j n) * (R.fam lam mu sigma).t n)) → 𝔽₂)
    (hp : AnswerReduction.res (k - 1) X = encode (R.params lam mu sigma n))
    (hq : q k X = encode (toBits (DeciderProgram.vectorEquiv _ z)))
    (hs : treeHead (progsL k X) = encode V.sampler.prog) (hn : nL k X = encode n) :
    argMgL ℓ k q w X = .cons (encode V.sampler.prog)
      (encode (n, Sampler.Query.marginal w (ℓ + 1) (toBits (R.seedOf lam mu sigma n V z)))) := by
  simp only [argMgL, ap₂_apply, treePair_apply, comp_apply, pair_apply, const_apply,
    Program.encoded_apply, hs, hn, R.seedL_eq lam mu sigma n V k X q z hp hq, encode_prod]
  rfl

/-- The input sampler's run on a marginal query at a question's seed. -/
theorem marg_runs (w : Player) (z : Coord (Role × LIDT.CL.Ty) (Fin (V.sampler.dim n +
      D ((R.fam lam mu sigma).j n) * (R.fam lam mu sigma).t n)) → 𝔽₂) :
    ∃ t, selfUniversal.univ.Runs (.cons (encode V.sampler.prog)
      (encode (n, Sampler.Query.marginal w (ℓ + 1) (toBits (R.seedOf lam mu sigma n V z)))))
      (R.margD lam mu sigma n V w z) t := by
  have h := OracleDecider.univ_marginal V.sampler n (ℓ + 1) (by omega) le_rfl w
    (toBits (R.seedOf lam mu sigma n V z)) (length_toBits _)
  simpa [OracleDecider.margBits] using h

/-- **The core's run**: it outputs the presented answer-reduced game's constraints. -/
theorem lpCore_runs {ℓ' : ℕ} (P : Bool → Role × LIDT.CL.Ty → CLFun (ZMod 2) (Fin (V.sampler.dim n +
      D ((R.fam lam mu sigma).j n) * (R.fam lam mu sigma).t n)) ℓ') (B : ℕ) :
    ∃ t, (R.lpCore ℓ).Runs (R.lpX0 lam mu sigma n V qx qy aR bR)
      (encode ((arPresented (R.d lam mu sigma n) ((R.fam lam mu sigma).dvd n)
        ((R.fam lam mu sigma).sel n) (R.L lam mu sigma n) (R.hLM lam mu sigma n) V n
        (R.circ lam mu sigma n V) (R.circ_wires lam mu sigma n V) P B).cons qx qy aR bR)) t := by
  have hu := selfUniversal.closed
  have hc := R.circF.closed
  have hpf := proofConsF.closed
  set X0 := R.lpX0 lam mu sigma n V qx qy aR bR with hX0
  set prm := R.params lam mu sigma n with hprm
  set qI := R.qIn lam mu sigma n V qx qy aR bR with hqI
  set rAx := R.margD lam mu sigma n V .alice qx
  set rBx := R.margD lam mu sigma n V .bob qx
  set rAy := R.margD lam mu sigma n V .alice qy
  set rBy := R.margD lam mu sigma n V .bob qy
  -- stage 1: the parameters
  have r1 := AnswerReduction.stg_runs argParL R.closed X0 (encode prm) (by
    simpa [argParL, lmsL, nL, hdL, inL, X0, encode_prod] using R.parCore_runs lam mu sigma n)
  set X1 := Data.cons (encode prm) X0
  -- stages 2 to 5: the marginal calls
  have r2 := AnswerReduction.stg_runs (argMgL ℓ 1 xL .alice) hu X1 rAx (by
    rw [R.argMgL_eq lam mu sigma n V 1 X1 xL .alice qx (by simp [AnswerReduction.res, X1, hprm])
      (by simp [xL, inL, X1, X0, encode_prod]) (by simp [progsL, hdL, X1, X0, encode_prod]; rfl)
      (by simp [nL, inL, X1, X0, encode_prod])]
    exact R.marg_runs lam mu sigma n V .alice qx)
  set X2 := Data.cons rAx X1
  have r3 := AnswerReduction.stg_runs (argMgL ℓ 2 xL .bob) hu X2 rBx (by
    rw [R.argMgL_eq lam mu sigma n V 2 X2 xL .bob qx (by simp [AnswerReduction.res, X2, X1, hprm])
      (by simp [xL, inL, X2, X1, X0, encode_prod])
      (by simp [progsL, hdL, X2, X1, X0, encode_prod]; rfl)
      (by simp [nL, inL, X2, X1, X0, encode_prod])]
    exact R.marg_runs lam mu sigma n V .bob qx)
  set X3 := Data.cons rBx X2
  have r4 := AnswerReduction.stg_runs (argMgL ℓ 3 yL .alice) hu X3 rAy (by
    rw [R.argMgL_eq lam mu sigma n V 3 X3 yL .alice qy
      (by simp [AnswerReduction.res, X3, X2, X1, hprm])
      (by simp [yL, inL, X3, X2, X1, X0, encode_prod])
      (by simp [progsL, hdL, X3, X2, X1, X0, encode_prod]; rfl)
      (by simp [nL, inL, X3, X2, X1, X0, encode_prod])]
    exact R.marg_runs lam mu sigma n V .alice qy)
  set X4 := Data.cons rAy X3
  have r5 := AnswerReduction.stg_runs (argMgL ℓ 4 yL .bob) hu X4 rBy (by
    rw [R.argMgL_eq lam mu sigma n V 4 X4 yL .bob qy
      (by simp [AnswerReduction.res, X4, X3, X2, X1, hprm])
      (by simp [yL, inL, X4, X3, X2, X1, X0, encode_prod])
      (by simp [progsL, hdL, X4, X3, X2, X1, X0, encode_prod]; rfl)
      (by simp [nL, inL, X4, X3, X2, X1, X0, encode_prod])]
    exact R.marg_runs lam mu sigma n V .bob qy)
  set X5 := Data.cons rBy X4
  -- stages 6 and 7: the circuits
  set Cx := R.circ lam mu sigma n V (R.seedOf lam mu sigma n V qx)
  set Cy := R.circ lam mu sigma n V (R.seedOf lam mu sigma n V qy)
  have r6 := AnswerReduction.stg_runs (argCircL 5 3 2) hc X5 (encode Cx) (by
    obtain ⟨t, -, ht⟩ := R.circF.computes (V.progs, (lam, mu, sigma), n, prm,
      toBits ((V.sampler.cl n .alice).eval (R.seedOf lam mu sigma n V qx)),
      toBits ((V.sampler.cl n .bob).eval (R.seedOf lam mu sigma n V qx)))
    refine ⟨t, ?_⟩
    convert ht using 1
    · simp [argCircL, progsL, lmsL, nL, hdL, inL, AnswerReduction.res, X5, X4, X3, X2, X1, X0,
        encode_prod, rAx, rBx, ArRoutine.margD, hprm, Program.readBits_encode]
    · rfl)
  set X6 := Data.cons (encode Cx) X5
  have r7 := AnswerReduction.stg_runs (argCircL 6 2 1) hc X6 (encode Cy) (by
    obtain ⟨t, -, ht⟩ := R.circF.computes (V.progs, (lam, mu, sigma), n, prm,
      toBits ((V.sampler.cl n .alice).eval (R.seedOf lam mu sigma n V qy)),
      toBits ((V.sampler.cl n .bob).eval (R.seedOf lam mu sigma n V qy)))
    refine ⟨t, ?_⟩
    convert ht using 1
    · simp [argCircL, progsL, lmsL, nL, hdL, inL, AnswerReduction.res, X6, X5, X4, X3, X2, X1, X0,
        encode_prod, rAy, rBy, ArRoutine.margD, hprm, Program.readBits_encode]
    · rfl)
  set X7 := Data.cons (encode Cy) X6
  -- stages 8 and 9: the proof checks
  have hpre7 : preL 7 X7 = lpIn prm qx qy aR bR ([], [], [], []) (default, (0, 0, 0), 0) := by
    simp [preL, parL, xL, yL, aL, bL, inL, AnswerReduction.res, X7, X6, X5, X4, X3, X2, X1, X0,
      encode_prod, readParams_encode, Program.readBits_encode]
  have r8 := AnswerReduction.stg_runs (argPrfL 7 1 (const (unary 0)) lX aL) hpf X7
    (encode (proofConsF (R.prfInF (const (unary 0)) lX lA lAx lBx qI))) (by
    obtain ⟨t, -, ht⟩ := proofConsF.computes (R.prfInF (const (unary 0)) lX lA lAx lBx qI)
    refine ⟨t, ?_⟩
    convert ht using 1
    simp only [argPrfL, ap₂_apply, treePair_apply, comp_apply, Program.encoded_apply, hpre7]
    simp [AnswerReduction.res, aL, inL, X7, X6, X5, X4, X3, X2, X1, X0, encode_prod, Cx,
      Program.readBits_encode]
    rfl)
  set X8 := Data.cons (encode (proofConsF (R.prfInF (const (unary 0)) lX lA lAx lBx qI))) X7
  have hpre8 : preL 8 X8 = lpIn prm qx qy aR bR ([], [], [], []) (default, (0, 0, 0), 0) := by
    simp [preL, parL, xL, yL, aL, bL, inL, AnswerReduction.res, X8, X7, X6, X5, X4, X3, X2, X1,
      X0, encode_prod, readParams_encode, Program.readBits_encode]
  have r9 := AnswerReduction.stg_runs (argPrfL 8 1 nAF lY bL) hpf X8
    (encode (proofConsF (R.prfInF nAF lY lB lAy lBy qI))) (by
    obtain ⟨t, -, ht⟩ := proofConsF.computes (R.prfInF nAF lY lB lAy lBy qI)
    refine ⟨t, ?_⟩
    convert ht using 1
    simp only [argPrfL, ap₂_apply, treePair_apply, comp_apply, Program.encoded_apply, hpre8]
    simp [AnswerReduction.res, bL, inL, X8, X7, X6, X5, X4, X3, X2, X1, X0, encode_prod, Cy,
      Program.readBits_encode]
    rfl)
  set X9 := Data.cons (encode (proofConsF (R.prfInF nAF lY lB lAy lBy qI))) X8
  -- the last stage
  obtain ⟨t10, -, r10⟩ := (lpFinal.comp finRead).computes X9
  have hfin : finRead X9 = (prm, (toBits (DeciderProgram.vectorEquiv _ qx),
      toBits (DeciderProgram.vectorEquiv _ qy), aR, bR),
      (proofConsF (R.prfInF (const (unary 0)) lX lA lAx lBx qI),
        proofConsF (R.prfInF nAF lY lB lAy lBy qI))) := by
    simp [finRead, parL, xL, yL, aL, bL, inL, AnswerReduction.res, X9, X8, X7, X6, X5, X4, X3, X2,
      X1, X0, encode_prod, readParams_encode, Program.readBits_encode, readBL_encode]
  rw [encode_data, comp_apply, hfin, R.lpFinal_eq lam mu sigma n V qx qy aR bR P B] at r10
  exact AnswerReduction.ParRoutine.seq_runs (by
      exact seqProg_closed (AnswerReduction.stg_closed _ hu) <|
        seqProg_closed (AnswerReduction.stg_closed _ hu) <|
        seqProg_closed (AnswerReduction.stg_closed _ hu) <|
        seqProg_closed (AnswerReduction.stg_closed _ hu) <|
        seqProg_closed (AnswerReduction.stg_closed _ hc) <|
        seqProg_closed (AnswerReduction.stg_closed _ hc) <|
        seqProg_closed (AnswerReduction.stg_closed _ hpf) <|
        seqProg_closed (AnswerReduction.stg_closed _ hpf) (PolyTimeFun.closed _)) r1 <|
    AnswerReduction.ParRoutine.seq_runs (by
      exact seqProg_closed (AnswerReduction.stg_closed _ hu) <|
        seqProg_closed (AnswerReduction.stg_closed _ hu) <|
        seqProg_closed (AnswerReduction.stg_closed _ hu) <|
        seqProg_closed (AnswerReduction.stg_closed _ hc) <|
        seqProg_closed (AnswerReduction.stg_closed _ hc) <|
        seqProg_closed (AnswerReduction.stg_closed _ hpf) <|
        seqProg_closed (AnswerReduction.stg_closed _ hpf) (PolyTimeFun.closed _)) r2 <|
    AnswerReduction.ParRoutine.seq_runs (by
      exact seqProg_closed (AnswerReduction.stg_closed _ hu) <|
        seqProg_closed (AnswerReduction.stg_closed _ hu) <|
        seqProg_closed (AnswerReduction.stg_closed _ hc) <|
        seqProg_closed (AnswerReduction.stg_closed _ hc) <|
        seqProg_closed (AnswerReduction.stg_closed _ hpf) <|
        seqProg_closed (AnswerReduction.stg_closed _ hpf) (PolyTimeFun.closed _)) r3 <|
    AnswerReduction.ParRoutine.seq_runs (by
      exact seqProg_closed (AnswerReduction.stg_closed _ hu) <|
        seqProg_closed (AnswerReduction.stg_closed _ hc) <|
        seqProg_closed (AnswerReduction.stg_closed _ hc) <|
        seqProg_closed (AnswerReduction.stg_closed _ hpf) <|
        seqProg_closed (AnswerReduction.stg_closed _ hpf) (PolyTimeFun.closed _)) r4 <|
    AnswerReduction.ParRoutine.seq_runs (by
      exact seqProg_closed (AnswerReduction.stg_closed _ hc) <|
        seqProg_closed (AnswerReduction.stg_closed _ hc) <|
        seqProg_closed (AnswerReduction.stg_closed _ hpf) <|
        seqProg_closed (AnswerReduction.stg_closed _ hpf) (PolyTimeFun.closed _)) r5 <|
    AnswerReduction.ParRoutine.seq_runs (by
      exact seqProg_closed (AnswerReduction.stg_closed _ hc) <|
        seqProg_closed (AnswerReduction.stg_closed _ hpf) <|
        seqProg_closed (AnswerReduction.stg_closed _ hpf) (PolyTimeFun.closed _)) r6 <|
    AnswerReduction.ParRoutine.seq_runs (by
      exact seqProg_closed (AnswerReduction.stg_closed _ hpf) <|
        seqProg_closed (AnswerReduction.stg_closed _ hpf) (PolyTimeFun.closed _)) r7 <|
    AnswerReduction.ParRoutine.seq_runs (by
      exact seqProg_closed (AnswerReduction.stg_closed _ hpf) (PolyTimeFun.closed _)) r8 <|
    AnswerReduction.ParRoutine.seq_runs (PolyTimeFun.closed _) r9 ⟨t10, r10⟩

/-- **The processor outputs the presented answer-reduced game's constraints** at every pair of
detyped questions. -/
theorem lpD_lpIs {ℓ' : ℕ} (P : Bool → Role × LIDT.CL.Ty → CLFun (ZMod 2) (Fin (V.sampler.dim n +
      D ((R.fam lam mu sigma).j n) * (R.fam lam mu sigma).t n)) ℓ') (B : ℕ) :
    LpIs (R.lpD ℓ V.progs lam mu sigma) n (toBits (DeciderProgram.vectorEquiv _ qx))
      (toBits (DeciderProgram.vectorEquiv _ qy)) aR bR
      ((arPresented (R.d lam mu sigma n) ((R.fam lam mu sigma).dvd n)
        ((R.fam lam mu sigma).sel n) (R.L lam mu sigma n) (R.hLM lam mu sigma n) V n
        (R.circ lam mu sigma n V) (R.circ_wires lam mu sigma n V) P B).cons qx qy aR bR) := by
  obtain ⟨t, ht⟩ := R.lpCore_runs lam mu sigma n V qx qy aR bR P B
  exact ⟨_, _, hardcode_time (R.lpCore_closed ℓ) ht, Data.bitsListD_encode _⟩

end Run

/-! ## The output verifier -/

section Output

variable (R : ArRoutine) {ℓ : ℕ} (V : TailoredVerifier (ℓ + 1)) (lam mu sigma : ℕ)

/-- **The output tailored verifier of the answer reduction**: the answer-reduced sampler, the
answer-length calculator and the linear-constraints processor. -/
def output : TailoredVerifier (max (ℓ + 1) 3 + 2) where
  sampler := R.toLd.arSampler lam mu sigma V.sampler
  len := R.lenD lam mu sigma
  lp := R.lpD ℓ V.progs lam mu sigma

/-- **The output verifier meets the presented answer-reduced game** at every index, along the
numbering of the detyped questions. -/
theorem arMeets_output (n B : ℕ) :
    ArMeets (R.d lam mu sigma n) ((R.fam lam mu sigma).dvd n) ((R.fam lam mu sigma).sel n)
      (R.L lam mu sigma n) (R.hLM lam mu sigma n) V n (R.circ lam mu sigma n V)
      (R.circ_wires lam mu sigma n V) (fun _ u => arCl ((R.fam lam mu sigma).sel n) n V u) B
      (R.output V lam mu sigma) (R.toLd.qe lam mu sigma V.sampler n) where
  dist_eq x y := dist_arPresented R.toLd lam mu sigma x y
  lenR_eq x := (R.lenD_presented lam mu sigma x).1
  lenL_eq x := (R.lenD_presented lam mu sigma x).2
  cons_eq x y aR bR := R.lpD_lpIs lam mu sigma n V x y aR bR _ B

/-- **Completeness of the output verifier**, under the honest PCPs' hypotheses, for a degree
`d ≥ 17` and an answer bound at least the types' lengths. -/
theorem hasPerfectZPC_output (n B : ℕ) {prm : PolyTimeFun ℕ (Unary × Unary)} {Tt : ℕ}
    (H : HonestHyp (R.L lam mu sigma n) V n prm (R.circ lam mu sigma n V) Tt)
    (hd : 17 ≤ R.d lam mu sigma n)
    (hB : ∀ u, len ((R.fam lam mu sigma).t n) ((R.fam lam mu sigma).j n) (R.d lam mu sigma n)
      (R.L lam mu sigma n) u ≤ B) (hV : V.HasPerfectZPC n) :
    (R.output V lam mu sigma).HasPerfectZPC n :=
  hasPerfectZPC_of_arMeets (R.arMeets_output V lam mu sigma n B) H hd
    (arSampler_arCl ((R.fam lam mu sigma).sel n) n V) (by omega) hB hV

/-- **Soundness of the output verifier**: if its `n`-th game has `val* > 1 - ε`, then
`val*(𝒱_n) ≥ 1 - 24 √(errAR (16⁹ ε))`, once the field is large enough. -/
theorem valStar_sound_output (n B : ℕ) {prm : PolyTimeFun ℕ (Unary × Unary)} {Tt : ℕ}
    (H : HonestHyp (R.L lam mu sigma n) V n prm (R.circ lam mu sigma n V) Tt)
    (hd : 1 ≤ R.d lam mu sigma n)
    (hB : ∀ u, len ((R.fam lam mu sigma).t n) ((R.fam lam mu sigma).j n) (R.d lam mu sigma n)
      (R.L lam mu sigma n) u ≤ B)
    (hq : 2 * ((2 ^ (R.fam lam mu sigma).j n + 1) * R.d lam mu sigma n) ≤
      Fintype.card (Fq ((R.fam lam mu sigma).t n) ((R.fam lam mu sigma).ht n)))
    (hτ : 2 * ((R.L lam mu sigma n).m * chkDeg 5 (R.d lam mu sigma n)) ≤
      Fintype.card (Fq ((R.fam lam mu sigma).t n) ((R.fam lam mu sigma).ht n)))
    {ε : ℝ} (hε : 0 < ε) (hv : 1 - ε < (R.output V lam mu sigma).valStar n) :
    1 - 24 * √(errAR ((R.fam lam mu sigma).t n) ((R.fam lam mu sigma).ht n)
      ((R.fam lam mu sigma).j n) (R.d lam mu sigma n) (R.L lam mu sigma n) (16 ^ 9 * ε)) ≤
      V.valStar n :=
  valStar_sound_of_arMeets (R.arMeets_output V lam mu sigma n B) H hd
    (arSampler_arCl ((R.fam lam mu sigma).sel n) n V) (by omega) hB hq hτ hε hv

end Output

end ArRoutine

end MIPRE.Tailored.AnsRed.Typed

end
end

/- MIPRE.Background.Tailored.AnswerReduction.ArCost -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# The running times of the answer-reduced sampler and calculator

Slice P4h of `planning/aldous-lyons-track.md`, for the complexity clause of
`TailoredAnswerReduction`. The output verifier's programs run the routine's parameter program as a
stage; everything else they run is a polynomial-time function or, in the processor, the input
sampler. So one hypothesis on the routine suffices, `ArRoutine.ParTime`: its parameter program
runs within `(c (W + 1)^m X^e)^{μ + 1}` (`MIPRE.Pipeline.PRuns`) for every `W` above
`(λn + 1)^μ + σ + λ + n` (`AnswerReduction.arg`), as the MIP* answer reduction's does
(`MIPRE.AnswerReduction.parProg_time`). Under it:

* `params_pdom`: the parameters' encoding is dominated, and with it every parameter
  (`le_size_arParams`);
* `arSampler_time`: the sampler, the product of the oracularized input sampler and the low-degree
  half, detyped (`CL.ProductSampler.prog_time`, `CL.Detyping.sampler_time`);
* `arSampler_dim_pdom`: its dimension;
* `lenD_time` and `lenD_len_pdom`: the calculator, and the lengths it outputs;
* `lenD_total`: the calculator halts on every input — the contract's `len_total`, which needs no
  hypothesis.
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Cost Cost.PolyTimeFun MIPRE.CL MIPRE.CL.Detyping MIPRE.SAT MIPRE.Pipeline

/-- The four bounds `W ≥ (λn + 1)^μ + σ + λ + n` gives. -/
theorem le_of_arg_le {lam mu sigma n W : ℕ} (h : AnswerReduction.arg lam mu sigma n ≤ W) :
    (lam * n + 1) ^ mu ≤ W ∧ sigma ≤ W ∧ lam ≤ W ∧ n ≤ W := by
  simp only [AnswerReduction.arg] at h
  omega

/-- **Every parameter is below the size of the parameters' encoding.** -/
theorem le_size_arParams (t j d : ℕ) (L : PcpDims) (e : Data) :
    t + j + d + L.ℓ + L.dm + L.r + L.s ≤ (encode (arParams t j d L e) : Data).size ∧
      2 ^ j ≤ (encode (arParams t j d L e) : Data).size := by
  have h : ∀ k, (encode (unary k) : Data).size = 2 * k + 1 := esize_unary
  simp only [arParams, encode_prod, Data.size_cons, h]
  generalize 2 ^ j = M
  omega

/-- `(λ, μ, σ)`, at `K = μ`. -/
theorem lms_pdom : ∃ c m e, ∀ {W X : ℕ} (lam mu sigma : ℕ), 1 ≤ X → lam ≤ W → sigma ≤ W →
    PDom W X mu c m e (encode ((lam, mu, sigma) : ℕ × ℕ × ℕ) : Data).size :=
  ⟨_, _, _, fun {W X} lam mu sigma hX hl hs => by
    have el := esize_nat_le_four lam
    have em := esize_nat_le_four mu
    have es := esize_nat_le_four sigma
    refine (AnswerReduction.pdLin hX (by omega : (4 * lam + 1) + (4 * mu + 1) + (4 * sigma + 1) +
      2 ≤ 40 * W + 40 * (mu + 1) + 40)).of_le ?_
    simp only [encode_prod, Data.size_cons]
    change esize lam + (esize mu + esize sigma + 1) + 1 ≤ _
    omega⟩

namespace ArRoutine

variable (R : ArRoutine)

/-- **The parameter program runs in polynomial time**: for every `W` above
`(λn + 1)^μ + σ + λ + n`, within `(c (W + 1)^m X^e)^{μ + 1}`. The one cost hypothesis on a
routine; the routine P4i fixes satisfies it. -/
def ParTime : Prop :=
  ∃ c m e, ∀ {W X : ℕ} (lam mu sigma n : ℕ), 1 ≤ X → AnswerReduction.arg lam mu sigma n ≤ W →
    PRuns W X mu c m e R.parCore (encode (((lam, mu, sigma), n) : (ℕ × ℕ × ℕ) × ℕ))
      (encode (R.params lam mu sigma n))

variable {R}

/-- **The parameters' encoding is dominated.** -/
theorem params_pdom (hR : R.ParTime) : ∃ c m e, ∀ {W X : ℕ} (lam mu sigma n : ℕ), 1 ≤ X →
    AnswerReduction.arg lam mu sigma n ≤ W →
    PDom W X mu c m e (encode (R.params lam mu sigma n) : Data).size :=
  let ⟨c, m, e, h⟩ := hR
  ⟨c, m, e, fun lam mu sigma n hX hW => (h lam mu sigma n hX hW).size_le⟩

/-! ## The sampler -/

/-- The parameter program projected to the low-degree half's parameters. -/
theorem ldCore_time (hR : R.ParTime) : ∃ c m e, ∀ {W X : ℕ} (lam mu sigma n : ℕ), 1 ≤ X →
    AnswerReduction.arg lam mu sigma n ≤ W →
    PRuns W X mu c m e R.ldCore (encode (((lam, mu, sigma), n) : (ℕ × ℕ × ℕ) × ℕ))
      ((R.fam lam mu sigma).pd n) := by
  obtain ⟨c, m, e, h⟩ := hR
  obtain ⟨cf, mf, ef, hf⟩ := PRuns.ptf (ldPdF.comp readParams) c m e
  exact ⟨_, _, _, fun {W X} lam mu sigma n hX hW => by
    have P1 := h lam mu sigma n hX hW
    have P2 := hf (W := W) (K := mu) (encode (R.params lam mu sigma n) : Data) hX
      (by simpa only [esize_data] using P1.size_le)
    rw [encode_data, encode_data, comp_apply, readParams_encode, params, ldPdF_arParams] at P2
    exact PRuns.seq hX (PolyTimeFun.closed _) P1 P2⟩

/-- **The low-degree half's parameter program**, `(λ, μ, σ)` hardcoded. -/
theorem ldPar_time (hR : R.ParTime) : ∃ c m e, ∀ {W X : ℕ} (lam mu sigma n : ℕ), 1 ≤ X →
    AnswerReduction.arg lam mu sigma n ≤ W →
    PRuns W X mu c m e (R.toLd.parPF (lam, mu, sigma)) (encode n) ((R.fam lam mu sigma).pd n) := by
  obtain ⟨c, m, e, h⟩ := ldCore_time hR
  obtain ⟨cl, ml, el, hl⟩ := lms_pdom
  exact ⟨_, _, _, fun {W X} lam mu sigma n hX hW => by
    obtain ⟨-, hs, hlam, hn⟩ := le_of_arg_le hW
    have en := esize_nat_le_four n
    have P := h lam mu sigma n hX hW
    rw [encode_prod] at P
    exact PRuns.hardcode hX R.ldCore_closed P (hl lam mu sigma hX hlam hs)
      (PDom.ofAffine (a := 4) (b := 1) (by change esize n ≤ 4 * W + 1; omega))⟩

/-- The sizes of the two programs the product hardcodes are dominated. -/
theorem arProgs_size_pdom : ∃ c m e, ∀ {W X : ℕ} (sp : Prog) (lam mu sigma : ℕ), 1 ≤ X →
    esize sp ≤ W → lam ≤ W → sigma ≤ W →
    PDom W X mu c m e (esize (OracleSampler.prog sp) + esize (R.toLd.parPF (lam, mu, sigma))) := by
  obtain ⟨cl, ml, el, hl⟩ := lms_pdom
  exact ⟨_, _, _, fun {W X} sp lam mu sigma hX hsp hlam hs => by
    have h1 : esize (OracleSampler.prog sp) = esize OracleSampler.core + esize sp + 35 :=
      esize_hardcode _ _
    have h2 : esize (R.toLd.parPF (lam, mu, sigma)) =
        esize R.ldCore + (encode ((lam, mu, sigma) : ℕ × ℕ × ℕ) : Data).size + 35 :=
      esize_hardcode _ _
    rw [h1, h2]
    have hp := hl lam mu sigma hX hlam hs
    refine ((((PDom.const (esize OracleSampler.core + esize R.ldCore + 70)).add hX
      (PDom.ofLeW hsp)).add hX hp)).of_le ?_
    omega⟩

/-- **The running time of the typed answer-reduced sampler**: the product's accounting with the
oracularized sampler's and the low-degree half's parameter program's. -/
theorem arTyped_time (hR : R.ParTime) (ℓ : ℕ) : ∃ C M E, ∀ {W : ℕ} (S : Sampler (ℓ + 1))
    (lam mu sigma n : ℕ), AnswerReduction.arg lam mu sigma n ≤ W → esize S.prog ≤ W →
    S.TimeBoundAt n ((lam * n + 1) ^ mu) mu →
    (R.toLd.arTyped lam mu sigma S).TimeBoundAt n ((C * (W + 1) ^ M) ^ (mu + 1))
      (E * (mu + 1)) := by
  obtain ⟨cp, mp, ep, hpp⟩ := ldPar_time hR
  obtain ⟨cs, ms, es, hsz⟩ := arProgs_size_pdom (R := R)
  obtain ⟨cO, mO, eO, hO⟩ := OracleSampler.oracleSampler_timeBound
  obtain ⟨C, M, E, hP⟩ := ProductSampler.prog_time ldAnswerProg ldDimProg (ℓ + 1) cp mp ep cs ms es
    cO mO eO
  exact ⟨C, M, E, fun {W} S lam mu sigma n hW hSz hS d => by
    obtain ⟨hQ, hs, hl, hn⟩ := le_of_arg_le hW
    obtain ⟨r, t, hPD, hrun⟩ := hP (W := W) (K := mu) (OracleSampler.prog S.prog)
      (R.toLd.parPF (lam, mu, sigma)) n ((R.fam lam mu sigma).pd n) (cO * (W + 1) ^ mO) hn
      (fun hX => hpp lam mu sigma n hX hW) (fun hX => hsz S.prog lam mu sigma hX hSz hl hs) le_rfl
      (hO S n ((lam * n + 1) ^ mu) mu W hQ hSz hn hS) d
    exact ⟨r, t, hPD.le_final, hrun⟩⟩

/-- **The running time of the answer-reduced sampler**, detyped. -/
theorem arSampler_time (hR : R.ParTime) (ℓ : ℕ) : ∃ C M E, ∀ {W : ℕ} (S : Sampler (ℓ + 1))
    (lam mu sigma n : ℕ), AnswerReduction.arg lam mu sigma n ≤ W → esize S.prog ≤ W →
    S.TimeBoundAt n ((lam * n + 1) ^ mu) mu →
    (R.toLd.arSampler lam mu sigma S).TimeBoundAt n ((C * (W + 1) ^ M) ^ (mu + 1))
      (E * (mu + 1)) := by
  obtain ⟨cT, mT, eT, hT⟩ := arTyped_time hR ℓ
  obtain ⟨c, m, e, hD⟩ := CL.Detyping.sampler_time arGraph cT mT eT
  exact ⟨c, m, e, fun {W} S lam mu sigma n hW hSz hS =>
    hD (W := W) (K := mu) (R.toLd.arTyped lam mu sigma S) (by omega) n (le_of_arg_le hW).2.2.2
      (hT S lam mu sigma n hW hSz hS)⟩

/-- **The dimension of the answer-reduced sampler is dominated**: the graph view's bits, the input
sampler's dimension and `(2M + 1) t` bits of the low-degree half. -/
theorem arSampler_dim_pdom (hR : R.ParTime) (ℓ : ℕ) : ∃ c m e, ∀ {W X : ℕ} (S : Sampler (ℓ + 1))
    (lam mu sigma n : ℕ), 1 ≤ X → AnswerReduction.arg lam mu sigma n ≤ W → S.dim n ≤ W →
    PDom W X mu c m e ((R.toLd.arSampler lam mu sigma S).dim n) := by
  obtain ⟨c, m, e, h⟩ := params_pdom hR
  exact ⟨_, _, _, fun {W X} S lam mu sigma n hX hW hd => by
    have P := h lam mu sigma n hX hW
    obtain ⟨hle, hM⟩ := le_size_arParams ((R.fam lam mu sigma).t n) ((R.fam lam mu sigma).j n)
      (R.d lam mu sigma n) (R.L lam mu sigma n) (R.extra lam mu sigma n)
    set p := (encode (R.params lam mu sigma n) : Data).size
    have hp : (encode (arParams ((R.fam lam mu sigma).t n) ((R.fam lam mu sigma).j n)
        (R.d lam mu sigma n) (R.L lam mu sigma n) (R.extra lam mu sigma n)) : Data).size = p := rfl
    rw [hp] at hle hM
    refine ((PDom.const (graphDim (Role × LIDT.CL.Ty))).add hX ((PDom.ofLeW hd).add hX
      ((((PDom.const 2).mul P).add hX (PDom.const 1)).mul P))).of_le ?_
    change graphDim (Role × LIDT.CL.Ty) + (S.dim n + (2 * 2 ^ (R.fam lam mu sigma).j n + 1) *
      (R.fam lam mu sigma).t n) ≤ _
    have h1 : 2 * 2 ^ (R.fam lam mu sigma).j n + 1 ≤ 3 * p + 1 := by omega
    have h2 : (R.fam lam mu sigma).t n ≤ p := by omega
    have := Nat.mul_le_mul h1 h2
    nlinarith⟩

/-! ## The calculator -/

/-- **The running time of the answer-length calculator**, on every input: the parameter stage,
then the polynomial-time function `lenF`. -/
theorem lenD_time (hR : R.ParTime) : ∃ C M E, ∀ {W X : ℕ} (lam mu sigma n : ℕ) (d : Data),
    1 ≤ X → AnswerReduction.arg lam mu sigma n ≤ W → d.size + 1 ≤ X →
    ∃ r t, PDom W X mu C M E t ∧ (R.lenD lam mu sigma).prog.Runs (.cons (encode n) d) r t := by
  obtain ⟨cl, ml, el, hl⟩ := lms_pdom
  obtain ⟨cI, mI, eI, hI⟩ := PDom.indexInput
  obtain ⟨c0, m0, e0, h0⟩ := AnswerReduction.next_pdom cI mI eI cl ml el
  obtain ⟨cp, mp, ep, hp⟩ := hR
  obtain ⟨c1, m1, e1, h1⟩ := PRuns.stage (ap₂ treePair parArg (PolyTimeFun.id Data))
    AnswerReduction.ParRoutine.postKeep c0 m0 e0 cp mp ep
  obtain ⟨x1c, x1m, x1e, hx1⟩ := AnswerReduction.next_pdom c0 m0 e0 cp mp ep
  obtain ⟨cf, mf, ef, hf⟩ := PRuns.ptf (lenF.comp lenRead) x1c x1m x1e
  exact ⟨_, _, _, fun {W X} lam mu sigma n d hX hW hd => by
    obtain ⟨-, hs, hlam, hn⟩ := le_of_arg_le hW
    set H : Data := encode ((lam, mu, sigma) : ℕ × ℕ × ℕ)
    have pH : PDom W X mu cl ml el H.size := hl lam mu sigma hX hlam hs
    have pI : PDom W X mu cI mI eI (Data.cons (encode n) d).size := hI n d hX hn hd
    set X0 : Data := .cons H (.cons (encode n) d)
    have pX0 : PDom W X mu c0 m0 e0 X0.size := h0 _ _ hX pI pH
    have P1 := hp lam mu sigma n hX hW
    have hpre : (ap₂ treePair parArg (PolyTimeFun.id Data)) X0 =
        .cons (encode (((lam, mu, sigma), n) : (ℕ × ℕ × ℕ) × ℕ)) X0 := by
      simp [parArg, X0, H, encode_prod]
    have S1 := h1 R.closed X0 _ X0 _ hX hpre pX0 P1
    simp only [AnswerReduction.ParRoutine.postKeep, ap₂_apply, treePair_apply, fst_apply,
      snd_apply] at S1
    set X1 : Data := .cons (encode (R.params lam mu sigma n)) X0
    have pX1 : PDom W X mu x1c x1m x1e X1.size := hx1 _ _ hX pX0 P1.size_le
    have P2 := hf (W := W) (K := mu) X1 hX (by simpa only [esize_data] using pX1)
    rw [encode_data] at P2
    have Pc := PRuns.seq hX (PolyTimeFun.closed _) S1 P2
    obtain ⟨t, ht, hr⟩ := PRuns.hardcode hX R.lenCore_closed (show PRuns _ _ _ _ _ _ R.lenCore
      (.cons H (.cons (encode n) d)) _ from Pc) pH pI
    exact ⟨_, t, ht, hr⟩⟩

/-- **The lengths the calculator outputs are dominated**: products of a codeword count, a number
of coefficients and the field width, each below a power of the parameters' size. -/
theorem lenD_len_pdom (hR : R.ParTime) : ∃ c m e, ∀ {W X : ℕ} (lam mu sigma n : ℕ), 1 ≤ X →
    AnswerReduction.arg lam mu sigma n ≤ W →
    ∀ x κ k, LenIs (R.lenD lam mu sigma) n x κ k → PDom W X mu c m e k := by
  obtain ⟨c, m, e, h⟩ := params_pdom hR
  exact ⟨_, _, _, fun {W X} lam mu sigma n hX hW x κ k hk => by
    have P := h lam mu sigma n hX hW
    obtain ⟨hle, hM⟩ := le_size_arParams ((R.fam lam mu sigma).t n) ((R.fam lam mu sigma).j n)
      (R.d lam mu sigma n) (R.L lam mu sigma n) (R.extra lam mu sigma n)
    set p := (encode (R.params lam mu sigma n) : Data).size
    have hp : (encode (arParams ((R.fam lam mu sigma).t n) ((R.fam lam mu sigma).j n)
        (R.d lam mu sigma n) (R.L lam mu sigma n) (R.extra lam mu sigma n)) : Data).size = p := rfl
    rw [hp] at hle hM
    rw [hk.unique (R.lenD_lenIs lam mu sigma n x κ)]
    set L := R.L lam mu sigma n
    set t := (R.fam lam mu sigma).t n
    set j := (R.fam lam mu sigma).j n
    set dd := R.d lam mu sigma n
    have P1 : PDom W X mu _ _ _ (p + 1) := P.add hX (PDom.const 1)
    refine ((PDom.const (100 * 3)).mul (P1.pow 4)).of_le ?_
    obtain ⟨i, i'⟩ := idxAt (graphOfBits x) κ
    have hA : [(rOf L .oracle).length, (lOf L .oracle).length, 1].getD i 0 ≤ 100 * (p + 1) := by
      have hr : (rOf L .oracle).length ≤ 100 * (p + 1) := by
        simp only [rOf, length_rSlots, PcpDims.m, PcpDims.nIn, PcpDims.oW]
        omega
      have hl : (lOf L .oracle).length ≤ 100 * (p + 1) := by
        simp only [lOf, length_lSlots, PcpDims.oW]
        omega
      rcases i with _ | _ | _ | i <;> simp <;> omega
    have hj : 2 ^ j * dd ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
    have hB : [1, dd + 1, 2 ^ j * dd + 1].getD i' 0 ≤ 3 * (p + 1) * (p + 1) := by
      rcases i' with _ | _ | _ | i' <;> simp <;> nlinarith
    have ht : t ≤ p + 1 := by omega
    simp only [lenOfIdx, lenPar, length_unary]
    calc [(rOf L .oracle).length, (lOf L .oracle).length, 1].getD i 0 *
          [1, dd + 1, 2 ^ j * dd + 1].getD i' 0 * t
        ≤ (100 * (p + 1)) * (3 * (p + 1) * (p + 1)) * (p + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul hA hB) ht
      _ = 100 * 3 * (p + 1) ^ 4 := by ring⟩

/-- **The calculator halts on every input** (`TailoredAnswerReduction.len_total`). -/
theorem lenD_total (R : ArRoutine) (lam mu sigma n s : ℕ) : LenTotal (R.lenD lam mu sigma) n s :=
  fun x _ κ => ⟨_, R.lenD_lenIs lam mu sigma n x κ⟩

end ArRoutine

end MIPRE.Tailored.AnsRed.Typed

end
end

/- MIPRE.Background.Tailored.AnswerReduction.ArLpCost -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The running time of the answer-reduced linear-constraints processor

Slice P4h of `planning/aldous-lyons-track.md`, for the complexity clause of
`TailoredAnswerReduction`. The processor's nine stages (`ArRoutine.lpCore`) are, in cost: the
parameter program (`ArRoutine.ParTime`); four calls to the input sampler through the universal
machine, each on a marginal query of a constant-size header and a question's seed bits, at most
linear in the input (`AnswerReduction.size_margQuery_le`), so that one call costs
`(λn + 1)^μ (c W X)^μ` (`margCallX_pdom`); two runs of the circuit function and two of the proof
check, polynomial-time functions run on encodings (`argCircL_eq`, `argPrfL_eq`: the stages'
arguments are encodings on every input, the input sampler's questions and the readable answers
read as bit strings); and the last stage, a polynomial-time function of the context. So the
processor's time on `(n, d)` is dominated by `(C (W + 1)^M X^E)^{μ + 1}` with `X = |d| + 1`
(`lpD_time`), for every `W` above `(λn + 1)^μ + σ + λ + n`, when `|𝒱| ≤ σ` and the input sampler
runs within `(λn + 1)^μ (|d| + 1)^μ`. Neither the input's calculator nor its processor is ever run:
they enter the circuit function's input as data.
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Cost Cost.PolyTimeFun MIPRE.CL MIPRE.CL.Detyping MIPRE.SAT MIPRE.Pipeline

/-! ## The stages' arguments are encodings -/

/-- **A circuit stage's argument is the encoding of the circuit function's input**, as soon as the
hardcoded data, the index and the parameters are encodings. -/
theorem argCircL_eq (k rA rB : ℕ) (X : Data) (P : Prog × Prog × Prog) (lms : ℕ × ℕ × ℕ) (n : ℕ)
    (prm : ArParams) (hP : progsL k X = encode P) (hl : lmsL k X = encode lms)
    (hn : nL k X = encode n) (hp : AnswerReduction.res (k - 1) X = encode prm) :
    argCircL k rA rB X = encode ((P, lms, n, prm, Program.readBits (AnswerReduction.res rA X),
      Program.readBits (AnswerReduction.res rB X)) : CircIn) := by
  simp only [argCircL, ap₂_apply, treePair_apply, comp_apply, Program.encoded_apply, hP, hl, hn,
    hp, encode_prod]

/-- **A proof stage's argument is the encoding of the proof check's input**, as soon as the
parameters and the circuit are encodings. -/
theorem argPrfL_eq (k rC : ℕ) (o : PolyTimeFun LpIn Unary) (q : PolyTimeFun LpIn BitStr)
    (a : ℕ → PolyTimeFun Data Data) (X : Data) (prm : ArParams) (C : Circuit)
    (hp : AnswerReduction.res (k - 1) X = encode prm) (hC : AnswerReduction.res rC X = encode C) :
    argPrfL k rC o q a X = encode ((prm, o (preL k X), nF (preL k X), ptsF q (preL k X),
      Program.readBits (a k X), C.gates) : PrfIn) := by
  have hg : treeTail (encode C) = encode C.gates := by
    change treeTail (encode (C.inputs, C.gates)) = _
    rw [encode_prod, treeTail_cons]
  simp only [argPrfL, ap₂_apply, treePair_apply, comp_apply, Program.encoded_apply, hp, hC, hg,
    encode_prod]

/-! ## Sizes -/

/-- A question's seed bits are no longer than its field. -/
theorem length_seedL_le (k : ℕ) (q : ℕ → PolyTimeFun Data Data) (X : Data) :
    (seedL k q X).length ≤ (q k X).size := by
  simp only [seedL, comp_apply, pair_apply, ap₂_apply, const_apply, drop_apply,
    AnswerReduction.leftBP_apply, List.length_take, List.length_drop]
  have := ProductSampler.length_readBits_le (q k X)
  omega

/-- The hardcoded data `(V.progs, λ, μ, σ)`, at `K = μ`. -/
theorem lpHdat_pdom : ∃ c m e, ∀ {W X : ℕ} (P : Prog × Prog × Prog) (lam mu sigma : ℕ), 1 ≤ X →
    esize P.1 ≤ W → esize P.2.1 ≤ W → esize P.2.2 ≤ W → lam ≤ W → sigma ≤ W →
    PDom W X mu c m e (encode (P, lam, mu, sigma) : Data).size :=
  ⟨_, _, _, fun {W X} P lam mu sigma hX h1 h2 h3 hl hs => by
    have el := esize_nat_le_four lam
    have em := esize_nat_le_four mu
    have es := esize_nat_le_four sigma
    refine (AnswerReduction.pdLin hX (by omega : esize P.1 + esize P.2.1 + esize P.2.2 +
      (4 * lam + 1) + (4 * mu + 1) + (4 * sigma + 1) + 5 ≤ 40 * W + 40 * (mu + 1) + 40)).of_le ?_
    obtain ⟨p1, p2, p3⟩ := P
    simp only [encode_prod, Data.size_cons]
    change esize p1 + (esize p2 + esize p3 + 1) + 1 + (esize lam + (esize mu + esize sigma + 1) +
      1) + 1 ≤ _
    omega⟩

/-- **One marginal call through the universal machine**, before the machine's overhead: the input
sampler's program, the query, and the input sampler's time on it, for a query linear in `X`. -/
theorem margCallX_pdom (ℓ : ℕ) : ∃ c m e, ∀ {W X K : ℕ} (sp : Prog) (n Q : ℕ) (q : Data)
    (t : ℕ), 1 ≤ X → esize sp ≤ W → n ≤ W → Q ≤ W → q.size + 1 ≤ (4 * ℓ + 44) * (W + 1) * X →
    t ≤ Q * (q.size + 1) ^ K →
    PDom W X K c m e (esize sp + (Data.cons (encode n) q).size + t) := by
  exact ⟨_, _, _, fun {W X K} sp n Q q t hX hsp hn hQ hq ht => by
    have en := esize_nat_le_four n
    have hq' : q.size + 1 ≤ (4 * ℓ + 44) * (W + 1) ^ 1 * X ^ 1 := by
      simpa only [pow_one] using hq
    have hcall := PDom.ofCall hQ hq' ht
    have hlin : PDom W X K _ _ _ (esize sp + esize n + 1) :=
      PDom.ofAffine (a := 5) (b := 2) (by omega)
    have hqs : PDom W X K _ _ _ q.size := PDom.ofMono (c := 4 * ℓ + 44) (m := 1) (e := 1)
      (by simp only [pow_one]; omega)
    refine ((hlin.add hX hqs).add hX hcall).of_le ?_
    simp only [Data.size_cons]
    change esize sp + (esize n + q.size + 1) + t ≤ _
    omega⟩

namespace ArRoutine

variable {R : ArRoutine}

/-- **The running time of the linear-constraints processor**, on every input `(n, d)`: dominated
by `(C (W + 1)^M X^E)^{μ + 1}` for `X > |d|` and `W ≥ (λn + 1)^μ + σ + λ + n`, when `|𝒱| ≤ σ`
and the input sampler runs within `(λn + 1)^μ (|d| + 1)^μ`. -/
theorem lpD_time (ℓ : ℕ) (hR : R.ParTime) : ∃ C M E, ∀ {W X : ℕ} (V : TailoredVerifier (ℓ + 1))
    (lam mu sigma n : ℕ) (d : Data), 1 ≤ X → AnswerReduction.arg lam mu sigma n ≤ W →
    V.size ≤ sigma → V.sampler.TimeBoundAt n ((lam * n + 1) ^ mu) mu → d.size + 1 ≤ X →
    ∃ r t, PDom W X mu C M E t ∧
      (R.lpD ℓ V.progs lam mu sigma).prog.Runs (.cons (encode n) d) r t := by
  obtain ⟨cH, mH, eH, hH⟩ := lpHdat_pdom
  obtain ⟨cI, mI, eI, hI⟩ := PDom.indexInput
  obtain ⟨c0, m0, e0, h0⟩ := AnswerReduction.next_pdom cI mI eI cH mH eH
  obtain ⟨cp, mp, ep, hp⟩ := hR
  obtain ⟨c1, m1, e1, h1⟩ := PRuns.stage (ap₂ treePair argParL (PolyTimeFun.id Data))
    AnswerReduction.ParRoutine.postKeep c0 m0 e0 cp mp ep
  obtain ⟨x1c, x1m, x1e, hx1⟩ := AnswerReduction.next_pdom c0 m0 e0 cp mp ep
  obtain ⟨cm, mm, em, hm⟩ := margCallX_pdom ℓ
  obtain ⟨cu, mu', eu, hu⟩ := PRuns.univ cm mm em
  obtain ⟨c2, m2, e2, h2⟩ := PRuns.stage (ap₂ treePair (argMgL ℓ 1 xL .alice)
    (PolyTimeFun.id Data)) AnswerReduction.ParRoutine.postKeep x1c x1m x1e cu mu' eu
  obtain ⟨x2c, x2m, x2e, hx2⟩ := AnswerReduction.next_pdom x1c x1m x1e cu mu' eu
  obtain ⟨c3, m3, e3, h3⟩ := PRuns.stage (ap₂ treePair (argMgL ℓ 2 xL .bob)
    (PolyTimeFun.id Data)) AnswerReduction.ParRoutine.postKeep x2c x2m x2e cu mu' eu
  obtain ⟨x3c, x3m, x3e, hx3⟩ := AnswerReduction.next_pdom x2c x2m x2e cu mu' eu
  obtain ⟨c4, m4, e4, h4⟩ := PRuns.stage (ap₂ treePair (argMgL ℓ 3 yL .alice)
    (PolyTimeFun.id Data)) AnswerReduction.ParRoutine.postKeep x3c x3m x3e cu mu' eu
  obtain ⟨x4c, x4m, x4e, hx4⟩ := AnswerReduction.next_pdom x3c x3m x3e cu mu' eu
  obtain ⟨c5, m5, e5, h5⟩ := PRuns.stage (ap₂ treePair (argMgL ℓ 4 yL .bob)
    (PolyTimeFun.id Data)) AnswerReduction.ParRoutine.postKeep x4c x4m x4e cu mu' eu
  obtain ⟨x5c, x5m, x5e, hx5⟩ := AnswerReduction.next_pdom x4c x4m x4e cu mu' eu
  obtain ⟨a6c, a6m, a6e, ha6⟩ := PRuns.ptf_size (argCircL 5 3 2) x5c x5m x5e
  obtain ⟨v6c, v6m, v6e, hv6⟩ := PRuns.ptf R.circF a6c a6m a6e
  obtain ⟨c6, m6, e6, h6⟩ := PRuns.stage (ap₂ treePair (argCircL 5 3 2) (PolyTimeFun.id Data))
    AnswerReduction.ParRoutine.postKeep x5c x5m x5e v6c v6m v6e
  obtain ⟨x6c, x6m, x6e, hx6⟩ := AnswerReduction.next_pdom x5c x5m x5e v6c v6m v6e
  obtain ⟨a7c, a7m, a7e, ha7⟩ := PRuns.ptf_size (argCircL 6 2 1) x6c x6m x6e
  obtain ⟨v7c, v7m, v7e, hv7⟩ := PRuns.ptf R.circF a7c a7m a7e
  obtain ⟨c7, m7, e7, h7⟩ := PRuns.stage (ap₂ treePair (argCircL 6 2 1) (PolyTimeFun.id Data))
    AnswerReduction.ParRoutine.postKeep x6c x6m x6e v7c v7m v7e
  obtain ⟨x7c, x7m, x7e, hx7⟩ := AnswerReduction.next_pdom x6c x6m x6e v7c v7m v7e
  obtain ⟨a8c, a8m, a8e, ha8⟩ := PRuns.ptf_size (argPrfL 7 1 (const (unary 0)) lX aL) x7c x7m x7e
  obtain ⟨v8c, v8m, v8e, hv8⟩ := PRuns.ptf proofConsF a8c a8m a8e
  obtain ⟨c8, m8, e8, h8⟩ := PRuns.stage (ap₂ treePair (argPrfL 7 1 (const (unary 0)) lX aL)
    (PolyTimeFun.id Data)) AnswerReduction.ParRoutine.postKeep x7c x7m x7e v8c v8m v8e
  obtain ⟨x8c, x8m, x8e, hx8⟩ := AnswerReduction.next_pdom x7c x7m x7e v8c v8m v8e
  obtain ⟨a9c, a9m, a9e, ha9⟩ := PRuns.ptf_size (argPrfL 8 1 nAF lY bL) x8c x8m x8e
  obtain ⟨v9c, v9m, v9e, hv9⟩ := PRuns.ptf proofConsF a9c a9m a9e
  obtain ⟨c9, m9, e9, h9⟩ := PRuns.stage (ap₂ treePair (argPrfL 8 1 nAF lY bL)
    (PolyTimeFun.id Data)) AnswerReduction.ParRoutine.postKeep x8c x8m x8e v9c v9m v9e
  obtain ⟨x9c, x9m, x9e, hx9⟩ := AnswerReduction.next_pdom x8c x8m x8e v9c v9m v9e
  obtain ⟨cf, mf, ef, hf⟩ := PRuns.ptf (lpFinal.comp finRead) x9c x9m x9e
  exact ⟨_, _, _, fun {W X} V lam mu sigma n d hX hW hsz hS hd => by
    obtain ⟨hQ, hs, hl, hn⟩ := le_of_arg_le hW
    have hS1 : esize V.sampler.prog ≤ W :=
      ((le_max_left _ _).trans hsz).trans hs
    have hS2 : esize V.len.prog ≤ W :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans hsz).trans hs
    have hS3 : esize V.lp.prog ≤ W :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans hsz).trans hs
    have hu' := selfUniversal.closed
    have hc' := R.circF.closed
    have hpf := proofConsF.closed
    set H : Data := encode (V.progs, lam, mu, sigma) with hHdef
    have pH : PDom W X mu cH mH eH H.size := hH V.progs lam mu sigma hX hS1 hS2 hS3 hl hs
    have pI : PDom W X mu cI mI eI (Data.cons (encode n) d).size := hI n d hX hn hd
    set X0 : Data := .cons H (.cons (encode n) d) with hX0def
    have pX0 : PDom W X mu c0 m0 e0 X0.size := h0 _ _ hX pI pH
    -- stage 1: the parameters
    have hpre1 : (ap₂ treePair argParL (PolyTimeFun.id Data)) X0 =
        .cons (encode (((lam, mu, sigma), n) : (ℕ × ℕ × ℕ) × ℕ)) X0 := by
      simp [argParL, lmsL, nL, hdL, inL, X0, H, encode_prod]
    have P1 := hp lam mu sigma n hX hW
    have S1 := h1 R.closed X0 _ X0 _ hX hpre1 pX0 P1
    simp only [AnswerReduction.ParRoutine.postKeep, ap₂_apply, treePair_apply, fst_apply,
      snd_apply] at S1
    set prm := R.params lam mu sigma n with hprm
    set X1 : Data := .cons (encode prm) X0 with hX1def
    have pX1 : PDom W X mu x1c x1m x1e X1.size := hx1 _ _ hX pX0 P1.size_le
    -- stages 2 to 5: the marginal calls
    have marg : ∀ (k : ℕ) (q : ℕ → PolyTimeFun Data Data) (w : Player) (Xk : Data),
        treeHead (progsL k Xk) = encode V.sampler.prog → nL k Xk = encode n →
        (q k Xk).size ≤ d.size →
        ∃ r, PRuns W X mu cu mu' eu selfUniversal.univ (argMgL ℓ k q w Xk) r := by
      intro k q w Xk hsp hnk hqk
      set z := seedL k q Xk
      set qd : Data := encode ((1 : ℕ), w, ℓ + 1, z, ([] : BitStr)) with hqd
      have harg : argMgL ℓ k q w Xk = .cons (encode V.sampler.prog) (.cons (encode n) qd) := by
        simp only [argMgL, ap₂_apply, treePair_apply, comp_apply, pair_apply, const_apply,
          Program.encoded_apply, hsp, hnk, hqd, z]
      have hz : z.length ≤ d.size := (length_seedL_le k q Xk).trans hqk
      have hqs : qd.size ≤ 4 * d.size + 4 * ℓ + 40 := AnswerReduction.size_margQuery_le ℓ w z d hz
      have hq' : qd.size + 1 ≤ (4 * ℓ + 44) * (W + 1) * X := by
        have h1 : 4 * d.size + 4 * ℓ + 41 ≤ (4 * ℓ + 44) * X := by nlinarith
        have h2 : (4 * ℓ + 44) * X ≤ (4 * ℓ + 44) * (W + 1) * X :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
        omega
      obtain ⟨r, t, ht, hr⟩ := hS qd
      rw [harg]
      exact ⟨r, hu V.sampler.prog (.cons (encode n) qd) r t hX hr
        (hm V.sampler.prog n ((lam * n + 1) ^ mu) qd t hX hS1 hn hQ hq' ht)⟩
    have hxd : (treeHead d).size ≤ d.size := ProductSampler.size_treeHead_le d
    have hyd : (treeHead (treeTail d)).size ≤ d.size :=
      (ProductSampler.size_treeHead_le _).trans (ProductSampler.size_treeTail_le d)
    obtain ⟨rAx, P2⟩ := marg 1 xL .alice X1
      (by simp [progsL, hdL, X1, X0, H, encode_prod]; rfl) (by simp [nL, inL, X1, X0])
      (by simpa [xL, inL, X1, X0] using hxd)
    have S2 := h2 hu' X1 _ X1 _ hX (by simp) pX1 P2
    simp only [AnswerReduction.ParRoutine.postKeep, ap₂_apply, treePair_apply, fst_apply,
      snd_apply] at S2
    set X2 : Data := .cons rAx X1 with hX2def
    have pX2 : PDom W X mu x2c x2m x2e X2.size := hx2 _ _ hX pX1 P2.size_le
    obtain ⟨rBx, P3⟩ := marg 2 xL .bob X2
      (by simp [progsL, hdL, X2, X1, X0, H, encode_prod]; rfl) (by simp [nL, inL, X2, X1, X0])
      (by simpa [xL, inL, X2, X1, X0] using hxd)
    have S3 := h3 hu' X2 _ X2 _ hX (by simp) pX2 P3
    simp only [AnswerReduction.ParRoutine.postKeep, ap₂_apply, treePair_apply, fst_apply,
      snd_apply] at S3
    set X3 : Data := .cons rBx X2 with hX3def
    have pX3 : PDom W X mu x3c x3m x3e X3.size := hx3 _ _ hX pX2 P3.size_le
    obtain ⟨rAy, P4⟩ := marg 3 yL .alice X3
      (by simp [progsL, hdL, X3, X2, X1, X0, H, encode_prod]; rfl)
      (by simp [nL, inL, X3, X2, X1, X0]) (by simpa [yL, inL, X3, X2, X1, X0] using hyd)
    have S4 := h4 hu' X3 _ X3 _ hX (by simp) pX3 P4
    simp only [AnswerReduction.ParRoutine.postKeep, ap₂_apply, treePair_apply, fst_apply,
      snd_apply] at S4
    set X4 : Data := .cons rAy X3 with hX4def
    have pX4 : PDom W X mu x4c x4m x4e X4.size := hx4 _ _ hX pX3 P4.size_le
    obtain ⟨rBy, P5⟩ := marg 4 yL .bob X4
      (by simp [progsL, hdL, X4, X3, X2, X1, X0, H, encode_prod]; rfl)
      (by simp [nL, inL, X4, X3, X2, X1, X0]) (by simpa [yL, inL, X4, X3, X2, X1, X0] using hyd)
    have S5 := h5 hu' X4 _ X4 _ hX (by simp) pX4 P5
    simp only [AnswerReduction.ParRoutine.postKeep, ap₂_apply, treePair_apply, fst_apply,
      snd_apply] at S5
    set X5 : Data := .cons rBy X4 with hX5def
    have pX5 : PDom W X mu x5c x5m x5e X5.size := hx5 _ _ hX pX4 P5.size_le
    -- stages 6 and 7: the circuits
    have e6 := argCircL_eq 5 3 2 X5 V.progs (lam, mu, sigma) n prm
      (by simp [progsL, hdL, X5, X4, X3, X2, X1, X0, H, encode_prod])
      (by simp [lmsL, hdL, X5, X4, X3, X2, X1, X0, H, encode_prod])
      (by simp [nL, inL, X5, X4, X3, X2, X1, X0])
      (by simp [AnswerReduction.res, X5, X4, X3, X2, X1])
    set c6 : CircIn := (V.progs, (lam, mu, sigma), n, prm,
      Program.readBits (AnswerReduction.res 3 X5), Program.readBits (AnswerReduction.res 2 X5))
    have pa6 : PDom W X mu a6c a6m a6e (esize c6) := by
      have := ha6 (W := W) (K := mu) X5 hX (by simpa only [esize_data] using pX5)
      rw [esize_data, e6] at this
      exact this
    have P6 := hv6 (W := W) (X := X) (K := mu) c6 hX pa6
    rw [← e6] at P6
    have S6 := h6 hc' X5 _ X5 _ hX (by simp) pX5 P6
    simp only [AnswerReduction.ParRoutine.postKeep, ap₂_apply, treePair_apply, fst_apply,
      snd_apply] at S6
    set X6 : Data := .cons (encode (R.circF c6)) X5 with hX6def
    have pX6 : PDom W X mu x6c x6m x6e X6.size := hx6 _ _ hX pX5 P6.size_le
    have e7 := argCircL_eq 6 2 1 X6 V.progs (lam, mu, sigma) n prm
      (by simp [progsL, hdL, X6, X5, X4, X3, X2, X1, X0, H, encode_prod])
      (by simp [lmsL, hdL, X6, X5, X4, X3, X2, X1, X0, H, encode_prod])
      (by simp [nL, inL, X6, X5, X4, X3, X2, X1, X0])
      (by simp [AnswerReduction.res, X6, X5, X4, X3, X2, X1])
    set c7 : CircIn := (V.progs, (lam, mu, sigma), n, prm,
      Program.readBits (AnswerReduction.res 2 X6), Program.readBits (AnswerReduction.res 1 X6))
    have pa7 : PDom W X mu a7c a7m a7e (esize c7) := by
      have := ha7 (W := W) (K := mu) X6 hX (by simpa only [esize_data] using pX6)
      rw [esize_data, e7] at this
      exact this
    have P7 := hv7 (W := W) (X := X) (K := mu) c7 hX pa7
    rw [← e7] at P7
    have S7 := h7 hc' X6 _ X6 _ hX (by simp) pX6 P7
    simp only [AnswerReduction.ParRoutine.postKeep, ap₂_apply, treePair_apply, fst_apply,
      snd_apply] at S7
    set X7 : Data := .cons (encode (R.circF c7)) X6 with hX7def
    have pX7 : PDom W X mu x7c x7m x7e X7.size := hx7 _ _ hX pX6 P7.size_le
    -- stages 8 and 9: the proof checks
    have e8 := argPrfL_eq 7 1 (const (unary 0)) lX aL X7 prm (R.circF c6)
      (by simp [AnswerReduction.res, X7, X6, X5, X4, X3, X2, X1])
      (by simp [AnswerReduction.res, X7, X6])
    set c8 : PrfIn := (prm, (const (unary 0)) (preL 7 X7), nF (preL 7 X7), ptsF lX (preL 7 X7),
      Program.readBits (aL 7 X7), (R.circF c6).gates)
    have pa8 : PDom W X mu a8c a8m a8e (esize c8) := by
      have := ha8 (W := W) (K := mu) X7 hX (by simpa only [esize_data] using pX7)
      rw [esize_data, e8] at this
      exact this
    have P8 := hv8 (W := W) (X := X) (K := mu) c8 hX pa8
    rw [← e8] at P8
    have S8 := h8 hpf X7 _ X7 _ hX (by simp) pX7 P8
    simp only [AnswerReduction.ParRoutine.postKeep, ap₂_apply, treePair_apply, fst_apply,
      snd_apply] at S8
    set X8 : Data := .cons (encode (proofConsF c8)) X7 with hX8def
    have pX8 : PDom W X mu x8c x8m x8e X8.size := hx8 _ _ hX pX7 P8.size_le
    have e9 := argPrfL_eq 8 1 nAF lY bL X8 prm (R.circF c7)
      (by simp [AnswerReduction.res, X8, X7, X6, X5, X4, X3, X2, X1])
      (by simp [AnswerReduction.res, X8, X7])
    set c9 : PrfIn := (prm, nAF (preL 8 X8), nF (preL 8 X8), ptsF lY (preL 8 X8),
      Program.readBits (bL 8 X8), (R.circF c7).gates)
    have pa9 : PDom W X mu a9c a9m a9e (esize c9) := by
      have := ha9 (W := W) (K := mu) X8 hX (by simpa only [esize_data] using pX8)
      rw [esize_data, e9] at this
      exact this
    have P9 := hv9 (W := W) (X := X) (K := mu) c9 hX pa9
    rw [← e9] at P9
    have S9 := h9 hpf X8 _ X8 _ hX (by simp) pX8 P9
    simp only [AnswerReduction.ParRoutine.postKeep, ap₂_apply, treePair_apply, fst_apply,
      snd_apply] at S9
    set X9 : Data := .cons (encode (proofConsF c9)) X8 with hX9def
    have pX9 : PDom W X mu x9c x9m x9e X9.size := hx9 _ _ hX pX8 P9.size_le
    -- the last stage
    have P10 := hf (W := W) (X := X) (K := mu) X9 hX (by simpa only [esize_data] using pX9)
    rw [encode_data] at P10
    have hc := PolyTimeFun.closed (lpFinal.comp finRead)
    have Pcore := PRuns.seq hX (seqProg_closed (AnswerReduction.stg_closed _ hu') <|
        seqProg_closed (AnswerReduction.stg_closed _ hu') <|
        seqProg_closed (AnswerReduction.stg_closed _ hu') <|
        seqProg_closed (AnswerReduction.stg_closed _ hu') <|
        seqProg_closed (AnswerReduction.stg_closed _ hc') <|
        seqProg_closed (AnswerReduction.stg_closed _ hc') <|
        seqProg_closed (AnswerReduction.stg_closed _ hpf) <|
        seqProg_closed (AnswerReduction.stg_closed _ hpf) hc) S1 <|
      PRuns.seq hX (seqProg_closed (AnswerReduction.stg_closed _ hu') <|
        seqProg_closed (AnswerReduction.stg_closed _ hu') <|
        seqProg_closed (AnswerReduction.stg_closed _ hu') <|
        seqProg_closed (AnswerReduction.stg_closed _ hc') <|
        seqProg_closed (AnswerReduction.stg_closed _ hc') <|
        seqProg_closed (AnswerReduction.stg_closed _ hpf) <|
        seqProg_closed (AnswerReduction.stg_closed _ hpf) hc) S2 <|
      PRuns.seq hX (seqProg_closed (AnswerReduction.stg_closed _ hu') <|
        seqProg_closed (AnswerReduction.stg_closed _ hu') <|
        seqProg_closed (AnswerReduction.stg_closed _ hc') <|
        seqProg_closed (AnswerReduction.stg_closed _ hc') <|
        seqProg_closed (AnswerReduction.stg_closed _ hpf) <|
        seqProg_closed (AnswerReduction.stg_closed _ hpf) hc) S3 <|
      PRuns.seq hX (seqProg_closed (AnswerReduction.stg_closed _ hu') <|
        seqProg_closed (AnswerReduction.stg_closed _ hc') <|
        seqProg_closed (AnswerReduction.stg_closed _ hc') <|
        seqProg_closed (AnswerReduction.stg_closed _ hpf) <|
        seqProg_closed (AnswerReduction.stg_closed _ hpf) hc) S4 <|
      PRuns.seq hX (seqProg_closed (AnswerReduction.stg_closed _ hc') <|
        seqProg_closed (AnswerReduction.stg_closed _ hc') <|
        seqProg_closed (AnswerReduction.stg_closed _ hpf) <|
        seqProg_closed (AnswerReduction.stg_closed _ hpf) hc) S5 <|
      PRuns.seq hX (seqProg_closed (AnswerReduction.stg_closed _ hc') <|
        seqProg_closed (AnswerReduction.stg_closed _ hpf) <|
        seqProg_closed (AnswerReduction.stg_closed _ hpf) hc) S6 <|
      PRuns.seq hX (seqProg_closed (AnswerReduction.stg_closed _ hpf) <|
        seqProg_closed (AnswerReduction.stg_closed _ hpf) hc) S7 <|
      PRuns.seq hX (seqProg_closed (AnswerReduction.stg_closed _ hpf) hc) S8 <|
      PRuns.seq hX hc S9 P10
    obtain ⟨t, ht, hr⟩ := PRuns.hardcode hX (R.lpCore_closed ℓ)
      (show PRuns _ _ _ _ _ _ (R.lpCore ℓ) (.cons H (.cons (encode n) d)) _ from Pcore) pH pI
    exact ⟨_, t, ht, hr⟩⟩

end ArRoutine

end MIPRE.Tailored.AnsRed.Typed

end
end


