-- Prove2me | Definitions.hex_1d.hex_56.Def_NCTBatch165
-- name    : NCTBatch165
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:38:47.307074+00:00
-- url     : https://prove2.me/theorems/1d5695ec-9682-5d45-a435-80ab906d1f3a
-- title:
--   Programs for a succinct formula description
-- statement:
--   A program evaluates the formula for each clause family at a specified index. The correctness equations identify its output with the intended literals of the formula describing a computation.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/TM/CookLevin/Assemble.lean
--   Companion modules in the same revision include MIPRE.TM.CookLevin.FamilyProg, MIPRE.TM.CookLevin.Sat, MIPRE.TM.CookLevin.DescProg.

import Definitions.hex_58.hex_9c.Def_NCTBatch151
import Definitions.hex_05.hex_99.Def_NCTBatch056
import Definitions.hex_5d.hex_22.Def_NCTBatch057
import Definitions.hex_7b.hex_65.Def_NCTBatch086
import Definitions.hex_d5.hex_51.Def_NCTSof14

/- MIPRE.TM.CookLevin.FamilyProg -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The family formulas as programs

Every formula of `FamilyFml.lean` as a program reading a shared input: a candidate of
readers (`CandR`), the width `e` in unary, and the data the explicit families need. The
statement of each is `progR … i = familyF (eu i).length Gc … (C.ev i)`, and its proof is
`simp` over the constants of the layout — the shape of the formula matches definitionally,
because `CandR.ev` is a structure literal of the programs' own values.

The constants are the only content: `Sof e = 2 ^ e` and `2 * Sof e + k = 2 ^ (e + 1) + k`
come from `pow2P` and `incN`, and `numR` turns a number and a width into the bit string of
the field constant (`planning/succinct-cook-levin.md`, S3).
-/

namespace MIPRE.TM.CookLevin.Desc

open Interp SAT Cost Cost.PolyTimeFun

variable {ι : Type*} [SizedEncoding ι]

/-! ## Conjunctions and disjunctions of readers -/

/-- `andList` of readers. -/
noncomputable def andR (fs : List (PolyTimeFun ι Fml)) : PolyTimeFun ι Fml :=
  ap₁ andListP (listOf fs)

@[simp] theorem andR_apply (fs : List (PolyTimeFun ι Fml)) (i : ι) :
    andR fs i = Fml.andList (fs.map fun f => f i) := by
  rw [andR, ap₁_apply, listOf_apply, andListP_apply]

/-- `orList` of readers. -/
noncomputable def orR (fs : List (PolyTimeFun ι Fml)) : PolyTimeFun ι Fml :=
  ap₁ orListP (listOf fs)

@[simp] theorem orR_apply (fs : List (PolyTimeFun ι Fml)) (i : ι) :
    orR fs i = Fml.orList (fs.map fun f => f i) := by
  rw [orR, ap₁_apply, listOf_apply, orListP_apply]

/-- `and` of two readers. -/
noncomputable def andTwo (f g : PolyTimeFun ι Fml) : PolyTimeFun ι Fml := ap₂ Fml.andF f g

@[simp] theorem andTwo_apply (f g : PolyTimeFun ι Fml) (i : ι) :
    andTwo f g i = Fml.and (f i) (g i) := rfl

/-- `or` of two readers. -/
noncomputable def orTwo (f g : PolyTimeFun ι Fml) : PolyTimeFun ι Fml := ap₂ Fml.orF f g

@[simp] theorem orTwo_apply (f g : PolyTimeFun ι Fml) (i : ι) :
    orTwo f g i = Fml.or (f i) (g i) := rfl

/-- `not` of a reader. -/
noncomputable def notR (f : PolyTimeFun ι Fml) : PolyTimeFun ι Fml := ap₁ Fml.notF f

@[simp] theorem notR_apply (f : PolyTimeFun ι Fml) (i : ι) : notR f i = Fml.not (f i) := rfl

/-- `xnor` of two readers. -/
noncomputable def xnorR (f g : PolyTimeFun ι Fml) : PolyTimeFun ι Fml := ap₂ xnorP f g

@[simp] theorem xnorR_apply (f g : PolyTimeFun ι Fml) (i : ι) :
    xnorR f g i = Fml.xnor (f i) (g i) := rfl

/-- `mux` of three readers. -/
noncomputable def muxR (s f g : PolyTimeFun ι Fml) : PolyTimeFun ι Fml := ap₃ muxP s f g

@[simp] theorem muxR_apply (s f g : PolyTimeFun ι Fml) (i : ι) :
    muxR s f g i = Fml.mux (s i) (f i) (g i) := rfl

/-- `eqConst`. -/
noncomputable def eqC (fs : PolyTimeFun ι (List Fml)) (c : PolyTimeFun ι BitStr) :
    PolyTimeFun ι Fml := ap₂ eqConstP fs c

@[simp] theorem eqC_apply (fs : PolyTimeFun ι (List Fml)) (c : PolyTimeFun ι BitStr) (i : ι) :
    eqC fs c i = Fml.eqConst (fs i) (c i) := rfl

/-- `ltConst`. -/
noncomputable def ltC (fs : PolyTimeFun ι (List Fml)) (c : PolyTimeFun ι BitStr) :
    PolyTimeFun ι Fml := ap₂ ltConstP fs c

@[simp] theorem ltC_apply (fs : PolyTimeFun ι (List Fml)) (c : PolyTimeFun ι BitStr) (i : ι) :
    ltC fs c i = Fml.ltConst (fs i) (c i) := rfl

/-- `eqFields`. -/
noncomputable def eqF (fs gs : PolyTimeFun ι (List Fml)) : PolyTimeFun ι Fml :=
  ap₂ eqFieldsP fs gs

@[simp] theorem eqF_apply (fs gs : PolyTimeFun ι (List Fml)) (i : ι) :
    eqF fs gs i = Fml.eqFields (fs i) (gs i) := rfl

/-- `ltFields`. -/
noncomputable def ltF (fs gs : PolyTimeFun ι (List Fml)) : PolyTimeFun ι Fml :=
  ap₂ ltFieldsP fs gs

@[simp] theorem ltF_apply (fs gs : PolyTimeFun ι (List Fml)) (i : ι) :
    ltF fs gs i = Fml.ltFields (fs i) (gs i) := rfl

/-- `addConstRel`. -/
noncomputable def addRelR (fs gs : PolyTimeFun ι (List Fml)) (c : PolyTimeFun ι BitStr) :
    PolyTimeFun ι Fml := addConstRelP.comp ((fs.pair gs).pair c)

@[simp] theorem addRelR_apply (fs gs : PolyTimeFun ι (List Fml)) (c : PolyTimeFun ι BitStr)
    (i : ι) : addRelR fs gs c i = Fml.addConstRel (fs i) (gs i) (c i) := rfl

/-! ## The constants of the layout -/

/-- A field constant, from a width in unary and the number. -/
noncomputable def numR (w : PolyTimeFun ι Unary) (kR : PolyTimeFun ι ℕ) :
    PolyTimeFun ι BitStr := nbitsR w (ap₁ natBits kR)

@[simp] theorem numR_apply (w : PolyTimeFun ι Unary) (kR : PolyTimeFun ι ℕ) (i : ι) :
    numR w kR i = nbits (w i).length (kR i) := nbitsR_num w kR i

/-- A field constant with a fixed value. -/
noncomputable def numC (w : PolyTimeFun ι Unary) (k : ℕ) : PolyTimeFun ι BitStr :=
  nbitsR w (bitsR k)

@[simp] theorem numC_apply (w : PolyTimeFun ι Unary) (k : ℕ) (i : ι) :
    numC w k i = nbits (w i).length k := nbitsR_const w k i

section Consts

variable (eu : PolyTimeFun ι Unary)

/-- `Sof e`. -/
noncomputable def SofR : PolyTimeFun ι ℕ := ap₁ pow2P eu

@[simp] theorem SofR_apply (i : ι) : SofR eu i = Sof (eu i).length := rfl

/-- `2 * Sof e`, as `Sof (e + 1)`. -/
noncomputable def twoSR : PolyTimeFun ι ℕ := ap₁ pow2P (ap₂ addU eu (const (unary 1)))

@[simp] theorem twoSR_apply (i : ι) : twoSR eu i = 2 * Sof (eu i).length := by
  rw [twoSR, ap₁_apply, pow2P_apply, ap₂_apply, length_addU, const_apply, length_unary, Sof,
    pow_succ, mul_comm]

/-- `Sof e + k`. -/
noncomputable def SofAddR (k : ℕ) : PolyTimeFun ι ℕ := ap₁ (incN k) (SofR eu)

@[simp] theorem SofAddR_apply (k : ℕ) (i : ι) : SofAddR eu k i = Sof (eu i).length + k := by
  rw [SofAddR, ap₁_apply, incN_apply, SofR_apply]

/-- `2 * Sof e + k`. -/
noncomputable def twoSAddR (k : ℕ) : PolyTimeFun ι ℕ := ap₁ (incN k) (twoSR eu)

@[simp] theorem twoSAddR_apply (k : ℕ) (i : ι) :
    twoSAddR eu k i = 2 * Sof (eu i).length + k := by
  rw [twoSAddR, ap₁_apply, incN_apply, twoSR_apply]

end Consts

/-! ## The kind predicates -/

section Kinds

variable (eu : PolyTimeFun ι Unary) (A B : FieldsR ι)

/-- `numEqF`. -/
noncomputable def numEqR : PolyTimeFun ι Fml :=
  andR ([eqF A.tag B.tag, eqF A.t B.t, eqF A.d B.d, eqF A.p B.p, eqF A.v B.v, eqF A.q B.q,
    eqF A.g B.g] ++ List.ofFn fun k : Fin 13 => eqF (A.js k) (B.js k))

@[simp] theorem numEqR_apply (i : ι) : numEqR A B i = numEqF (A.ev i) (B.ev i) := by
  simp [numEqR, numEqF, FieldsR.ev]

/-- `isCellF`. -/
noncomputable def isCellR : PolyTimeFun ι Fml :=
  orTwo
    (andR [A.flag, eqC A.tag (numC threeU 0), ltC A.t (numR (WU eu) (SofAddR eu 1)),
      ltC A.d (numC fourU 13), ltC A.p (numR (WU eu) (twoSAddR eu 7)), ltC A.v (numC threeU 7)])
    (andR [notR A.flag, A.ansOk, eqC A.tag (numC threeU 0), eqC A.t (numC (WU eu) 0),
      ltC A.d (numC fourU 7), ltC A.p (numR (WU eu) (twoSAddR eu 7)), ltC A.v (numC threeU 7)])

@[simp] theorem isCellR_apply (i : ι) : isCellR eu A i = isCellF (eu i).length (A.ev i) := by
  simp [isCellR, isCellF, FieldsR.ev, numCells]

/-- `isHeadF`. -/
noncomputable def isHeadR : PolyTimeFun ι Fml :=
  andR [A.flag, eqC A.tag (numC threeU 1), ltC A.t (numR (WU eu) (SofAddR eu 1)),
    ltC A.d (numC fourU 13), ltC A.p (numR (WU eu) (twoSAddR eu 7))]

@[simp] theorem isHeadR_apply (i : ι) : isHeadR eu A i = isHeadF (eu i).length (A.ev i) := by
  simp [isHeadR, isHeadF, FieldsR.ev, numCells]

/-- `isStateF`. -/
noncomputable def isStateR : PolyTimeFun ι Fml :=
  andR [A.flag, eqC A.tag (numC threeU 2), ltC A.t (numR (WU eu) (SofAddR eu 1)),
    ltC A.q (numC QbU QC)]

@[simp] theorem isStateR_apply (i : ι) : isStateR eu A i = isStateF (eu i).length (A.ev i) := by
  simp [isStateR, isStateF, FieldsR.ev]

/-- `isEmitOneF`. -/
noncomputable def isEmitOneR : PolyTimeFun ι Fml :=
  andR [A.flag, eqC A.tag (numC threeU 3), ltC A.t (numR (WU eu) (SofR eu))]

@[simp] theorem isEmitOneR_apply (i : ι) :
    isEmitOneR eu A i = isEmitOneF (eu i).length (A.ev i) := by
  simp [isEmitOneR, isEmitOneF, FieldsR.ev]

/-- `isEmitBadF`. -/
noncomputable def isEmitBadR : PolyTimeFun ι Fml :=
  andR [A.flag, eqC A.tag (numC threeU 4), ltC A.t (numR (WU eu) (SofR eu))]

@[simp] theorem isEmitBadR_apply (i : ι) :
    isEmitBadR eu A i = isEmitBadF (eu i).length (A.ev i) := by
  simp [isEmitBadR, isEmitBadF, FieldsR.ev]

/-- `isEmittedF`. -/
noncomputable def isEmittedR : PolyTimeFun ι Fml :=
  andR [A.flag, eqC A.tag (numC threeU 5), ltC A.t (numR (WU eu) (SofAddR eu 1))]

@[simp] theorem isEmittedR_apply (i : ι) :
    isEmittedR eu A i = isEmittedF (eu i).length (A.ev i) := by
  simp [isEmittedR, isEmittedF, FieldsR.ev]

/-- `isAuxF`. -/
noncomputable def isAuxR : PolyTimeFun ι Fml :=
  andR ([A.flag, eqC A.tag (numC threeU 6), ltC A.t (numR (WU eu) (SofR eu)),
    ltC A.g (numC GbU Gc)] ++
    List.ofFn fun k : Fin 13 => ltC (A.js k) (numR (WU eu) (twoSAddR eu 3)))

@[simp] theorem isAuxR_apply (i : ι) : isAuxR eu A i = isAuxF (eu i).length Gc (A.ev i) := by
  simp [isAuxR, isAuxF, FieldsR.ev]

/-! ## The same-variable formulas -/

/-- `cellEqF`. -/
noncomputable def cellEqR : PolyTimeFun ι Fml :=
  andR [eqF A.t B.t, eqF A.d B.d, eqF A.p B.p, eqF A.v B.v]

@[simp] theorem cellEqR_apply (i : ι) : cellEqR A B i = cellEqF (A.ev i) (B.ev i) := by
  simp [cellEqR, cellEqF, FieldsR.ev]

/-- `headEqF`. -/
noncomputable def headEqR : PolyTimeFun ι Fml := andR [eqF A.t B.t, eqF A.d B.d, eqF A.p B.p]

@[simp] theorem headEqR_apply (i : ι) : headEqR A B i = headEqF (A.ev i) (B.ev i) := by
  simp [headEqR, headEqF, FieldsR.ev]

/-- `stateEqF`. -/
noncomputable def stateEqR : PolyTimeFun ι Fml := andR [eqF A.t B.t, eqF A.q B.q]

@[simp] theorem stateEqR_apply (i : ι) : stateEqR A B i = stateEqF (A.ev i) (B.ev i) := by
  simp [stateEqR, stateEqF, FieldsR.ev]

/-- `auxEqF`. -/
noncomputable def auxEqR : PolyTimeFun ι Fml :=
  andR ([eqF A.t B.t, eqF A.g B.g] ++ List.ofFn fun k : Fin 13 => eqF (A.js k) (B.js k))

@[simp] theorem auxEqR_apply (i : ι) : auxEqR A B i = auxEqF (A.ev i) (B.ev i) := by
  simp [auxEqR, auxEqF, FieldsR.ev]

/-- `samePosF`. -/
noncomputable def samePosR : PolyTimeFun ι Fml := andR [eqF A.t B.t, eqF A.d B.d, eqF A.p B.p]

@[simp] theorem samePosR_apply (i : ι) : samePosR A B i = samePosF (A.ev i) (B.ev i) := by
  simp [samePosR, samePosF, FieldsR.ev]

end Kinds

/-! ## Mapping over a list read off the input -/

/-- Mapping a reader of pairs over a list read off the input. -/
noncomputable def mapR {α γ : Type*} [SizedEncoding α] [SizedEncoding γ]
    (F : PolyTimeFun (α × ι) γ) (l : PolyTimeFun ι (List α)) : PolyTimeFun ι (List γ) :=
  (mapWith F).comp (l.pair (PolyTimeFun.id _))

@[simp] theorem mapR_apply {α γ : Type*} [SizedEncoding α] [SizedEncoding γ]
    (F : PolyTimeFun (α × ι) γ) (l : PolyTimeFun ι (List α)) (i : ι) :
    mapR F l i = (l i).map fun a => F (a, i) := rfl

/-! ## Unit clauses and signs -/

section Unit

variable (eu : PolyTimeFun ι Unary) (C : CandR ι)

/-- `unitCellF`. -/
noncomputable def unitCellR : PolyTimeFun ι Fml :=
  andR [isCellR eu C.A₁, isCellR eu C.A₂, isCellR eu C.A₃, cellEqR C.A₁ C.A₂, cellEqR C.A₁ C.A₃]

@[simp] theorem unitCellR_apply (i : ι) :
    unitCellR eu C i = unitCellF (eu i).length (C.ev i) := by
  simp [unitCellR, unitCellF, CandR.ev]

/-- `unitHeadF`. -/
noncomputable def unitHeadR : PolyTimeFun ι Fml :=
  andR [isHeadR eu C.A₁, isHeadR eu C.A₂, isHeadR eu C.A₃, headEqR C.A₁ C.A₂, headEqR C.A₁ C.A₃]

@[simp] theorem unitHeadR_apply (i : ι) :
    unitHeadR eu C i = unitHeadF (eu i).length (C.ev i) := by
  simp [unitHeadR, unitHeadF, CandR.ev]

/-- `unitStateF`. -/
noncomputable def unitStateR : PolyTimeFun ι Fml :=
  andR [isStateR eu C.A₁, isStateR eu C.A₂, isStateR eu C.A₃, stateEqR C.A₁ C.A₂,
    stateEqR C.A₁ C.A₃]

@[simp] theorem unitStateR_apply (i : ι) :
    unitStateR eu C i = unitStateF (eu i).length (C.ev i) := by
  simp [unitStateR, unitStateF, CandR.ev]

/-- `unitEmitBadF`. -/
noncomputable def unitEmitBadR : PolyTimeFun ι Fml :=
  andR [isEmitBadR eu C.A₁, isEmitBadR eu C.A₂, isEmitBadR eu C.A₃, eqF C.A₁.t C.A₂.t,
    eqF C.A₁.t C.A₃.t]

@[simp] theorem unitEmitBadR_apply (i : ι) :
    unitEmitBadR eu C i = unitEmitBadF (eu i).length (C.ev i) := by
  simp [unitEmitBadR, unitEmitBadF, CandR.ev, FieldsR.ev]

/-- `unitEmittedF`. -/
noncomputable def unitEmittedR : PolyTimeFun ι Fml :=
  andR [isEmittedR eu C.A₁, isEmittedR eu C.A₂, isEmittedR eu C.A₃, eqF C.A₁.t C.A₂.t,
    eqF C.A₁.t C.A₃.t]

@[simp] theorem unitEmittedR_apply (i : ι) :
    unitEmittedR eu C i = unitEmittedF (eu i).length (C.ev i) := by
  simp [unitEmittedR, unitEmittedF, CandR.ev, FieldsR.ev]

/-- `unitAuxF`. -/
noncomputable def unitAuxR : PolyTimeFun ι Fml :=
  andR [isAuxR eu C.A₁, isAuxR eu C.A₂, isAuxR eu C.A₃, auxEqR C.A₁ C.A₂, auxEqR C.A₁ C.A₃]

@[simp] theorem unitAuxR_apply (i : ι) :
    unitAuxR eu C i = unitAuxF (eu i).length Gc (C.ev i) := by
  simp [unitAuxR, unitAuxF, CandR.ev]

/-- `sameSignsF`. -/
noncomputable def sameSignsR : PolyTimeFun ι Fml :=
  andTwo (xnorR C.σ₂ C.σ₁) (xnorR C.σ₃ C.σ₁)

@[simp] theorem sameSignsR_apply (i : ι) : sameSignsR C i = sameSignsF (C.ev i) := by
  simp [sameSignsR, sameSignsF, CandR.ev]

end Unit

/-! ## Positions and values -/

section Values

variable (eu : PolyTimeFun ι Unary) (A : FieldsR ι)

/-- `bdryF`. -/
noncomputable def bdryR : PolyTimeFun ι Fml :=
  orTwo (ltC A.p (numC (WU eu) 2)) (notR (ltC A.p (numR (WU eu) (twoSAddR eu 5))))

@[simp] theorem bdryR_apply (i : ι) : bdryR eu A i = bdryF (eu i).length (A.ev i) := by
  simp [bdryR, bdryF, FieldsR.ev]

/-- `startCellF`. -/
noncomputable def startCellR : PolyTimeFun ι Fml :=
  muxR (ltC A.d (numC fourU 7)) (eqC A.p (numC (WU eu) 3))
    (eqC A.p (numR (WU eu) (SofAddR eu 3)))

@[simp] theorem startCellR_apply (i : ι) :
    startCellR eu A i = startCellF (eu i).length (A.ev i) := by
  simp [startCellR, startCellF, FieldsR.ev]

/-- `workValF`. -/
noncomputable def workValR : PolyTimeFun ι Fml :=
  muxR (bdryR eu A) (eqC A.v (numC threeU 6)) (eqC A.v (numC threeU 5))

@[simp] theorem workValR_apply (i : ι) :
    workValR eu A i = workValF (eu i).length (A.ev i) := by
  simp [workValR, workValF, FieldsR.ev]

/-- The lookup table, written as a map over the codes paired with their positions. -/
theorem lookupList_eq (e : ℕ) (A : FieldsF) : ∀ (k : ℕ) (cs : List ℕ),
    lookupList e A k cs = (cs.zip (List.range' k cs.length)).map
      fun p => Fml.and (Fml.eqConst A.p (nbits (W e) p.2)) (Fml.eqConst A.v (nbits 3 p.1))
  | _, [] => rfl
  | k, c :: cs => by
    rw [lookupList, List.length_cons, List.range'_succ, List.zip_cons_cons, List.map_cons,
      lookupList_eq e A (k + 1) cs]

/-- `lookupList`, from cell `3`. -/
noncomputable def lookupR (codes : PolyTimeFun ι (List ℕ)) : PolyTimeFun ι (List Fml) :=
  mapR (andTwo (eqC (ap₁ A.p snd) (numR (ap₁ (WU eu) snd) (ap₁ snd fst)))
      (eqC (ap₁ A.v snd) (numR threeU (ap₁ fst fst))))
    (ap₂ zip codes (ap₂ range'P (const 3) (ap₁ length codes)))

@[simp] theorem lookupR_apply (codes : PolyTimeFun ι (List ℕ)) (i : ι) :
    lookupR eu A codes i = lookupList (eu i).length (A.ev i) 3 (codes i) := by
  rw [lookupList_eq]
  simp [lookupR, FieldsR.ev]

/-- `cellValF`. -/
noncomputable def cellValR (codes : PolyTimeFun ι (List ℕ)) : PolyTimeFun ι Fml :=
  muxR (bdryR eu A) (eqC A.v (numC threeU 6))
    (muxR (andTwo (notR (ltC A.p (numC (WU eu) 3)))
        (ltC A.p (numR (WU eu) (ap₁ (incN 3) (ap₁ unaryToBin (ap₁ length codes))))))
      (ap₁ orListP (lookupR eu A codes)) (eqC A.v (numC threeU 5)))

@[simp] theorem cellValR_apply (codes : PolyTimeFun ι (List ℕ)) (i : ι) :
    cellValR eu A codes i = cellValF (eu i).length (A.ev i) (codes i) := by
  simp [cellValR, cellValF, FieldsR.ev]

/-- `unaryValF`. -/
noncomputable def unaryValR (TR : PolyTimeFun ι ℕ) : PolyTimeFun ι Fml :=
  muxR (bdryR eu A) (eqC A.v (numC threeU 6))
    (muxR (andTwo (notR (ltC A.p (numC (WU eu) 3)))
        (ltC A.p (numR (WU eu) (ap₁ (incN 3) TR))))
      (eqC A.v (numC threeU 1)) (eqC A.v (numC threeU 5)))

@[simp] theorem unaryValR_apply (TR : PolyTimeFun ι ℕ) (i : ι) :
    unaryValR eu A TR i = unaryValF (eu i).length (TR i) (A.ev i) := by
  simp [unaryValR, unaryValF, FieldsR.ev]

/-- `freeTapeF`. -/
noncomputable def freeTapeR (frees : PolyTimeFun ι (List ℕ)) : PolyTimeFun ι Fml :=
  ap₁ orListP (mapR (eqC (ap₁ A.d snd) (numR fourU fst)) frees)

@[simp] theorem freeTapeR_apply (frees : PolyTimeFun ι (List ℕ)) (i : ι) :
    freeTapeR A frees i = freeTapeF (frees i) (A.ev i) := by
  simp [freeTapeR, freeTapeF, FieldsR.ev]

/-- `tZeroF`. -/
noncomputable def tZeroR : PolyTimeFun ι Fml := eqC A.t (numC (WU eu) 0)

@[simp] theorem tZeroR_apply (i : ι) : tZeroR eu A i = tZeroF (eu i).length (A.ev i) := by
  simp [tZeroR, tZeroF, FieldsR.ev]

end Values

/-! ## The start family -/

section Start

variable (eu : PolyTimeFun ι Unary) (C : CandR ι) (tabs : PolyTimeFun ι (List (ℕ × Fml)))

/-- `startHeadF`. -/
noncomputable def startHeadR : PolyTimeFun ι Fml :=
  andR [unitHeadR eu C, sameSignsR C, tZeroR eu C.A₁, xnorR C.σ₁ (startCellR eu C.A₁)]

@[simp] theorem startHeadR_apply (i : ι) :
    startHeadR eu C i = startHeadF (eu i).length (C.ev i) := by
  simp [startHeadR, startHeadF, CandR.ev]

/-- `startStateF`. -/
noncomputable def startStateR : PolyTimeFun ι Fml :=
  andR [unitStateR eu C, sameSignsR C, tZeroR eu C.A₁,
    xnorR C.σ₁ (eqC C.A₁.q (numC QbU (qCode (some U.q₀))))]

@[simp] theorem startStateR_apply (i : ι) :
    startStateR eu C i = startStateF (eu i).length (C.ev i) := by
  simp [startStateR, startStateF, CandR.ev, FieldsR.ev]

/-- `startFixedF`. -/
noncomputable def startFixedR : PolyTimeFun ι Fml :=
  andR [unitCellR eu C, sameSignsR C, tZeroR eu C.A₁,
    ap₁ orListP (mapR (andTwo (eqC (ap₁ C.A₁.d snd) (numR fourU (ap₁ fst fst)))
      (xnorR (ap₁ C.σ₁ snd) (ap₁ snd fst))) tabs)]

@[simp] theorem startFixedR_apply (i : ι) :
    startFixedR eu C tabs i = startFixedF (eu i).length (tabs i) (C.ev i) := by
  simp [startFixedR, startFixedF, CandR.ev, FieldsR.ev]

/-- `startWorkF`. -/
noncomputable def startWorkR : PolyTimeFun ι Fml :=
  andR [unitCellR eu C, sameSignsR C, tZeroR eu C.A₁,
    notR (ltC C.A₁.d (numC fourU 7)), xnorR C.σ₁ (workValR eu C.A₁)]

@[simp] theorem startWorkR_apply (i : ι) :
    startWorkR eu C i = startWorkF (eu i).length (C.ev i) := by
  simp [startWorkR, startWorkF, CandR.ev, FieldsR.ev]

/-- `startF`. -/
noncomputable def startR : PolyTimeFun ι Fml :=
  orR [startHeadR eu C, startStateR eu C, startFixedR eu C tabs, startWorkR eu C]

@[simp] theorem startR_apply (i : ι) :
    startR eu C tabs i = startF (eu i).length (tabs i) (C.ev i) := by
  simp [startR, startF]

end Start

/-! ## The free family -/

section Free

variable (eu : PolyTimeFun ι Unary) (C : CandR ι) (frees : PolyTimeFun ι (List ℕ))

/-- `freeBdryF`. -/
noncomputable def freeBdryR : PolyTimeFun ι Fml :=
  andR [unitCellR eu C, sameSignsR C, tZeroR eu C.A₁, freeTapeR C.A₁ frees, bdryR eu C.A₁,
    xnorR C.σ₁ (eqC C.A₁.v (numC threeU 6))]

@[simp] theorem freeBdryR_apply (i : ι) :
    freeBdryR eu C frees i = freeBdryF (eu i).length (frees i) (C.ev i) := by
  simp [freeBdryR, freeBdryF, CandR.ev, FieldsR.ev]

/-- `freeOtherF`. -/
noncomputable def freeOtherR : PolyTimeFun ι Fml :=
  andR [unitCellR eu C, sameSignsR C, tZeroR eu C.A₁, freeTapeR C.A₁ frees,
    notR (bdryR eu C.A₁), notR (eqC C.A₁.v (numC threeU 0)),
    notR (eqC C.A₁.v (numC threeU 1)), notR (eqC C.A₁.v (numC threeU 5)), notR C.σ₁]

@[simp] theorem freeOtherR_apply (i : ι) :
    freeOtherR eu C frees i = freeOtherF (eu i).length (frees i) (C.ev i) := by
  simp [freeOtherR, freeOtherF, CandR.ev, FieldsR.ev]

/-- `freeTwoF`. -/
noncomputable def freeTwoR : PolyTimeFun ι Fml :=
  andR [unitCellR eu C, sameSignsR C, tZeroR eu C.A₁, freeTapeR C.A₁ frees,
    eqC C.A₁.p (numC (WU eu) 2), xnorR C.σ₁ (eqC C.A₁.v (numC threeU 5))]

@[simp] theorem freeTwoR_apply (i : ι) :
    freeTwoR eu C frees i = freeTwoF (eu i).length (frees i) (C.ev i) := by
  simp [freeTwoR, freeTwoF, CandR.ev, FieldsR.ev]

/-- `freeOneOfF`. -/
noncomputable def freeOneOfR : PolyTimeFun ι Fml :=
  andR [isCellR eu C.A₁, isCellR eu C.A₂, isCellR eu C.A₃, samePosR C.A₁ C.A₂,
    samePosR C.A₁ C.A₃, tZeroR eu C.A₁, freeTapeR C.A₁ frees, notR (bdryR eu C.A₁),
    eqC C.A₁.v (numC threeU 0), eqC C.A₂.v (numC threeU 1), eqC C.A₃.v (numC threeU 5),
    C.σ₁, C.σ₂, C.σ₃]

@[simp] theorem freeOneOfR_apply (i : ι) :
    freeOneOfR eu C frees i = freeOneOfF (eu i).length (frees i) (C.ev i) := by
  simp [freeOneOfR, freeOneOfF, CandR.ev, FieldsR.ev]

/-- `freeNandF`. -/
noncomputable def freeNandR : PolyTimeFun ι Fml :=
  andR [isCellR eu C.A₁, isCellR eu C.A₂, isCellR eu C.A₃, samePosR C.A₁ C.A₂,
    cellEqR C.A₂ C.A₃, tZeroR eu C.A₁, freeTapeR C.A₁ frees, notR (bdryR eu C.A₁),
    notR (eqF C.A₁.v C.A₂.v), notR C.σ₁, notR C.σ₂, notR C.σ₃]

@[simp] theorem freeNandR_apply (i : ι) :
    freeNandR eu C frees i = freeNandF (eu i).length (frees i) (C.ev i) := by
  simp [freeNandR, freeNandF, CandR.ev, FieldsR.ev]

/-- `freeBlankF`. -/
noncomputable def freeBlankR : PolyTimeFun ι Fml :=
  andR [isCellR eu C.A₁, isCellR eu C.A₂, isCellR eu C.A₃, cellEqR C.A₂ C.A₃,
    tZeroR eu C.A₁, freeTapeR C.A₁ frees, eqF C.A₂.t C.A₁.t, eqF C.A₂.d C.A₁.d,
    notR (ltC C.A₁.p (numC (WU eu) 3)), notR (bdryR eu C.A₂), ltF C.A₁.p C.A₂.p,
    eqC C.A₁.v (numC threeU 5), eqC C.A₂.v (numC threeU 5), notR C.σ₁, C.σ₂, C.σ₃]

@[simp] theorem freeBlankR_apply (i : ι) :
    freeBlankR eu C frees i = freeBlankF (eu i).length (frees i) (C.ev i) := by
  simp [freeBlankR, freeBlankF, CandR.ev, FieldsR.ev]

/-- `freeF`. -/
noncomputable def freeR : PolyTimeFun ι Fml :=
  orR [freeBdryR eu C frees, freeOtherR eu C frees, freeTwoR eu C frees, freeOneOfR eu C frees,
    freeNandR eu C frees, freeBlankR eu C frees]

@[simp] theorem freeR_apply (i : ι) :
    freeR eu C frees i = freeF (eu i).length (frees i) (C.ev i) := by
  simp [freeR, freeF]

end Free

/-! ## The boundary, emission and final families -/

section BEF

variable (eu : PolyTimeFun ι Unary) (C : CandR ι)

/-- `bdryCellF`. -/
noncomputable def bdryCellR : PolyTimeFun ι Fml :=
  andR [unitCellR eu C, sameSignsR C, bdryR eu C.A₁,
    xnorR C.σ₁ (eqC C.A₁.v (numC threeU 6))]

@[simp] theorem bdryCellR_apply (i : ι) :
    bdryCellR eu C i = bdryCellF (eu i).length (C.ev i) := by
  simp [bdryCellR, bdryCellF, CandR.ev, FieldsR.ev]

/-- `bdryHeadF`. -/
noncomputable def bdryHeadR : PolyTimeFun ι Fml :=
  andR [unitHeadR eu C, sameSignsR C, bdryR eu C.A₁, notR C.σ₁]

@[simp] theorem bdryHeadR_apply (i : ι) :
    bdryHeadR eu C i = bdryHeadF (eu i).length (C.ev i) := by
  simp [bdryHeadR, bdryHeadF, CandR.ev]

/-- `bdryPredF`. -/
noncomputable def bdryPredR : PolyTimeFun ι Fml := orTwo (bdryCellR eu C) (bdryHeadR eu C)

@[simp] theorem bdryPredR_apply (i : ι) :
    bdryPredR eu C i = bdryPredF (eu i).length (C.ev i) := by
  simp [bdryPredR, bdryPredF]

/-- `emitZeroF`. -/
noncomputable def emitZeroR : PolyTimeFun ι Fml :=
  andR [unitEmittedR eu C, sameSignsR C, tZeroR eu C.A₁, notR C.σ₁]

@[simp] theorem emitZeroR_apply (i : ι) :
    emitZeroR eu C i = emitZeroF (eu i).length (C.ev i) := by
  simp [emitZeroR, emitZeroF, CandR.ev]

/-- `emitStepF`. -/
noncomputable def emitStepR : PolyTimeFun ι Fml :=
  andR [isEmittedR eu C.A₁, isEmittedR eu C.A₂, isEmitOneR eu C.A₃,
    addRelR C.A₃.t C.A₁.t (numC (WU eu) 1), eqF C.A₂.t C.A₃.t, notR C.σ₁, C.σ₂, C.σ₃]

@[simp] theorem emitStepR_apply (i : ι) :
    emitStepR eu C i = emitStepF (eu i).length (C.ev i) := by
  simp [emitStepR, emitStepF, CandR.ev, FieldsR.ev]

/-- `emitMonoF`. -/
noncomputable def emitMonoR : PolyTimeFun ι Fml :=
  andR [isEmittedR eu C.A₁, isEmittedR eu C.A₂, isEmittedR eu C.A₃,
    ltC C.A₁.t (numR (WU eu) (SofR eu)), addRelR C.A₁.t C.A₂.t (numC (WU eu) 1),
    eqF C.A₃.t C.A₂.t, notR C.σ₁, C.σ₂, C.σ₃]

@[simp] theorem emitMonoR_apply (i : ι) :
    emitMonoR eu C i = emitMonoF (eu i).length (C.ev i) := by
  simp [emitMonoR, emitMonoF, CandR.ev, FieldsR.ev]

/-- `emitOneF`. -/
noncomputable def emitOneR : PolyTimeFun ι Fml :=
  andR [isEmitOneR eu C.A₁, isEmittedR eu C.A₂, isEmittedR eu C.A₃,
    addRelR C.A₁.t C.A₂.t (numC (WU eu) 1), eqF C.A₃.t C.A₂.t, notR C.σ₁, C.σ₂, C.σ₃]

@[simp] theorem emitOneR_apply (i : ι) :
    emitOneR eu C i = emitOneF (eu i).length (C.ev i) := by
  simp [emitOneR, emitOneF, CandR.ev, FieldsR.ev]

/-- `emitOnceF`. -/
noncomputable def emitOnceR : PolyTimeFun ι Fml :=
  andR [isEmitOneR eu C.A₁, isEmittedR eu C.A₂, isEmittedR eu C.A₃, eqF C.A₂.t C.A₁.t,
    eqF C.A₃.t C.A₂.t, notR C.σ₁, notR C.σ₂, notR C.σ₃]

@[simp] theorem emitOnceR_apply (i : ι) :
    emitOnceR eu C i = emitOnceF (eu i).length (C.ev i) := by
  simp [emitOnceR, emitOnceF, CandR.ev, FieldsR.ev]

/-- `emitBadF`. -/
noncomputable def emitBadR : PolyTimeFun ι Fml :=
  andR [unitEmitBadR eu C, sameSignsR C, notR C.σ₁]

@[simp] theorem emitBadR_apply (i : ι) :
    emitBadR eu C i = emitBadF (eu i).length (C.ev i) := by
  simp [emitBadR, emitBadF, CandR.ev]

/-- `emitPredF`. -/
noncomputable def emitPredR : PolyTimeFun ι Fml :=
  orR [emitZeroR eu C, emitStepR eu C, emitMonoR eu C, emitOneR eu C, emitOnceR eu C,
    emitBadR eu C]

@[simp] theorem emitPredR_apply (i : ι) :
    emitPredR eu C i = emitPredF (eu i).length (C.ev i) := by
  simp [emitPredR, emitPredF]

/-- `finalStateF`. -/
noncomputable def finalStateR : PolyTimeFun ι Fml :=
  andR [unitStateR eu C, sameSignsR C, eqC C.A₁.t (numR (WU eu) (SofR eu)),
    eqC C.A₁.q (numC QbU (qCode none)), C.σ₁]

@[simp] theorem finalStateR_apply (i : ι) :
    finalStateR eu C i = finalStateF (eu i).length (C.ev i) := by
  simp [finalStateR, finalStateF, CandR.ev, FieldsR.ev]

/-- `finalEmittedF`. -/
noncomputable def finalEmittedR : PolyTimeFun ι Fml :=
  andR [unitEmittedR eu C, sameSignsR C, eqC C.A₁.t (numR (WU eu) (SofR eu)), C.σ₁]

@[simp] theorem finalEmittedR_apply (i : ι) :
    finalEmittedR eu C i = finalEmittedF (eu i).length (C.ev i) := by
  simp [finalEmittedR, finalEmittedF, CandR.ev, FieldsR.ev]

/-- `finalPredF`. -/
noncomputable def finalPredR : PolyTimeFun ι Fml :=
  orTwo (finalStateR eu C) (finalEmittedR eu C)

@[simp] theorem finalPredR_apply (i : ι) :
    finalPredR eu C i = finalPredF (eu i).length (C.ev i) := by
  simp [finalPredR, finalPredF]

end BEF

/-! ## The five explicit families -/

/-- `mainF`. -/
noncomputable def mainR (eu : PolyTimeFun ι Unary) (C : CandR ι)
    (tabs : PolyTimeFun ι (List (ℕ × Fml))) (frees : PolyTimeFun ι (List ℕ)) :
    PolyTimeFun ι Fml :=
  orR [startR eu C tabs, freeR eu C frees, bdryPredR eu C, emitPredR eu C, finalPredR eu C]

@[simp] theorem mainR_apply (eu : PolyTimeFun ι Unary) (C : CandR ι)
    (tabs : PolyTimeFun ι (List (ℕ × Fml))) (frees : PolyTimeFun ι (List ℕ)) (i : ι) :
    mainR eu C tabs frees i = mainF (eu i).length (tabs i) (frees i) (C.ev i) := by
  simp [mainR, mainF]

/-! ## The window family

The templates of the check circuit are a *constant* of the describer — `Gc` is fixed — so
the program maps over `tplsOf Gc chk` at the Lean level and the descriptors never have to be
encoded: each becomes a `const` reader. -/

/-- `selectF`, written as a map over the pairs. -/
theorem selectF_zipWith : ∀ (hot : List Bool) (fs : List Fml),
    List.zipWith (fun b f => Fml.and (Fml.const b) f) hot fs =
      (hot.zip fs).map fun p => Fml.and (Fml.const p.1) p.2
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: hot, _ :: fs => by
    rw [List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, selectF_zipWith hot fs]

theorem selectF_eq (hot : List Bool) (fs : List Fml) :
    selectF hot fs = Fml.orList ((hot.zip fs).map fun p => Fml.and (Fml.const p.1) p.2) :=
  congrArg Fml.orList (selectF_zipWith hot fs)

/-- `selectF`. -/
noncomputable def selectR (hot : PolyTimeFun ι (List Bool)) (fs : PolyTimeFun ι (List Fml)) :
    PolyTimeFun ι Fml :=
  ap₁ orListP (mapR (andTwo (ap₁ Fml.constF (ap₁ fst fst)) (ap₁ snd fst)) (ap₂ zip hot fs))

@[simp] theorem selectR_apply (hot : PolyTimeFun ι (List Bool)) (fs : PolyTimeFun ι (List Fml))
    (i : ι) : selectR hot fs i = selectF (hot i) (fs i) := by
  rw [selectF_eq]
  simp [selectR]

section Window

variable (eu : PolyTimeFun ι Unary) (Fa A : FieldsR ι)

/-- `posF`. -/
noncomputable def posR (dHot : List Bool) (δ : BitStr) : PolyTimeFun ι Fml :=
  selectR (const dHot)
    (listOf (List.ofFn fun k : Fin 13 =>
      addRelR (Fa.js k) A.p (ap₂ padP (WU eu) (const δ))))

@[simp] theorem posR_apply (dHot : List Bool) (δ : BitStr) (i : ι) :
    posR eu Fa A dHot δ i = posF (eu i).length (Fa.ev i) (A.ev i) dHot δ := by
  simp [posR, posF, FieldsR.ev]

/-- `winMatchN`. -/
noncomputable def winMatchR (w : WDesc) : PolyTimeFun ι Fml :=
  selectR (const w.kind) (listOf [
    andR [isCellR eu A, eqF A.t Fa.t, eqC A.d (const w.d), posR eu Fa A w.dHot w.δ,
      eqC A.v (const w.v)],
    andR [isHeadR eu A, eqF A.t Fa.t, eqC A.d (const w.d), posR eu Fa A w.dHot w.δ],
    andR [isCellR eu A, addRelR Fa.t A.t (numC (WU eu) 1), eqC A.d (const w.d),
      posR eu Fa A w.dHot w.δ, eqC A.v (const w.v)],
    andR [isHeadR eu A, addRelR Fa.t A.t (numC (WU eu) 1), eqC A.d (const w.d),
      posR eu Fa A w.dHot w.δ],
    andR [isStateR eu A, eqF A.t Fa.t, eqC A.q (const w.q)],
    andR [isStateR eu A, addRelR Fa.t A.t (numC (WU eu) 1), eqC A.q (const w.q)],
    andR [isEmitOneR eu A, eqF A.t Fa.t],
    andR [isEmitBadR eu A, eqF A.t Fa.t]])

@[simp] theorem winMatchR_apply (w : WDesc) (i : ι) :
    winMatchR eu Fa A w i = winMatchN (eu i).length (Fa.ev i) (A.ev i) w := by
  simp [winMatchR, winMatchN, FieldsR.ev]

/-- `auxMatchN`. -/
noncomputable def auxMatchR (u : BitStr) : PolyTimeFun ι Fml :=
  andR ([isAuxR eu A, eqF A.t Fa.t, eqC A.g (const u)] ++
    List.ofFn fun k : Fin 13 => eqF (A.js k) (Fa.js k))

@[simp] theorem auxMatchR_apply (u : BitStr) (i : ι) :
    auxMatchR eu Fa A u i = auxMatchN (eu i).length Gc (Fa.ev i) (A.ev i) u := by
  simp [auxMatchR, auxMatchN, FieldsR.ev]

/-- `specMatchN`. -/
noncomputable def specMatchR (l : LDesc) : PolyTimeFun ι Fml :=
  muxR (const (Fml.const l.isAux)) (auxMatchR eu Fa A l.u) (winMatchR eu Fa A l.w)

@[simp] theorem specMatchR_apply (l : LDesc) (i : ι) :
    specMatchR eu Fa A l i = specMatchN (eu i).length Gc (Fa.ev i) (A.ev i) l := by
  simp [specMatchR, specMatchN]

end Window

section WindowPred

variable (eu : PolyTimeFun ι Unary) (C : CandR ι)

/-- `tplN`. -/
noncomputable def tplR (tp : NTpl) : PolyTimeFun ι Fml :=
  andR [specMatchR eu C.A₃ C.A₁ tp.1.1, xnorR C.σ₁ (const (Fml.const tp.1.2)),
    specMatchR eu C.A₃ C.A₂ tp.2.1.1, xnorR C.σ₂ (const (Fml.const tp.2.1.2)),
    specMatchR eu C.A₃ C.A₃ tp.2.2.1, xnorR C.σ₃ (const (Fml.const tp.2.2.2))]

@[simp] theorem tplR_apply (tp : NTpl) (i : ι) :
    tplR eu C tp i = tplN (eu i).length Gc tp (C.ev i) := by
  simp [tplR, tplN, CandR.ev]

/-- `windowGatesN`, on the templates of the check circuit. -/
noncomputable def windowGatesR : PolyTimeFun ι Fml :=
  orR ((tplsOf Gc chk).map fun l => orR (l.map fun tp => tplR eu C tp))

@[simp] theorem windowGatesR_apply (i : ι) :
    windowGatesR eu C i = windowGatesN (eu i).length Gc (tplsOf Gc chk) (C.ev i) := by
  simp [windowGatesR, windowGatesN, List.map_map, Function.comp_def]

/-- `windowOutF`. -/
noncomputable def windowOutR : PolyTimeFun ι Fml :=
  andR [unitAuxR eu C, sameSignsR C, eqC C.A₁.g (numC GbU (Gc - 1)), C.σ₁]

@[simp] theorem windowOutR_apply (i : ι) :
    windowOutR eu C i = windowOutF (eu i).length Gc (C.ev i) := by
  simp [windowOutR, windowOutF, CandR.ev, FieldsR.ev]

/-- `windowN`. -/
noncomputable def windowR : PolyTimeFun ι Fml :=
  orTwo (windowGatesR eu C) (windowOutR eu C)

@[simp] theorem windowR_apply (i : ι) :
    windowR eu C i = windowN (eu i).length Gc (tplsOf Gc chk) (C.ev i) := by
  simp [windowR, windowN]

end WindowPred

/-! ## The whole tableau -/

/-- `tableauF`. -/
noncomputable def tableauR (eu : PolyTimeFun ι Unary) (C : CandR ι)
    (tabs : PolyTimeFun ι (List (ℕ × Fml))) (frees : PolyTimeFun ι (List ℕ)) :
    PolyTimeFun ι Fml :=
  orTwo (mainR eu C tabs frees) (windowR eu C)

@[simp] theorem tableauR_apply (eu : PolyTimeFun ι Unary) (C : CandR ι)
    (tabs : PolyTimeFun ι (List (ℕ × Fml))) (frees : PolyTimeFun ι (List ℕ)) (i : ι) :
    tableauR eu C tabs frees i =
      tableauF (eu i).length Gc (tabs i) (frees i) (tplsOf Gc chk) (C.ev i) := by
  simp [tableauR, tableauF]

/-! ## The answer-end clauses -/

/-- `ansEndF`. -/
noncomputable def ansEndR (eu : PolyTimeFun ι Unary) (TR : PolyTimeFun ι ℕ) (C : CandR ι) :
    PolyTimeFun ι Fml :=
  andR [unitCellR eu C, sameSignsR C, tZeroR eu C.A₁,
    orTwo (eqC C.A₁.d (numC fourU 5)) (eqC C.A₁.d (numC fourU 6)),
    eqC C.A₁.p (numR (WU eu) (ap₁ (incN 3) TR)), eqC C.A₁.v (numC threeU 5), C.σ₁]

@[simp] theorem ansEndR_apply (eu : PolyTimeFun ι Unary) (TR : PolyTimeFun ι ℕ) (C : CandR ι)
    (i : ι) : ansEndR eu TR C i = ansEndF (eu i).length (TR i) (C.ev i) := by
  simp [ansEndR, ansEndF, CandR.ev, FieldsR.ev]

/-- `tableauPlusF`. -/
noncomputable def tableauPlusR (eu : PolyTimeFun ι Unary) (TR : PolyTimeFun ι ℕ) (C : CandR ι)
    (tabs : PolyTimeFun ι (List (ℕ × Fml))) (frees : PolyTimeFun ι (List ℕ)) :
    PolyTimeFun ι Fml :=
  orTwo (tableauR eu C tabs frees) (ansEndR eu TR C)

@[simp] theorem tableauPlusR_apply (eu : PolyTimeFun ι Unary) (TR : PolyTimeFun ι ℕ)
    (C : CandR ι) (tabs : PolyTimeFun ι (List (ℕ × Fml))) (frees : PolyTimeFun ι (List ℕ))
    (i : ι) : tableauPlusR eu TR C tabs frees i =
      tableauPlusF (eu i).length Gc (TR i) (tabs i) (frees i) (tplsOf Gc chk) (C.ev i) := by
  simp [tableauPlusR, tableauPlusF]

end MIPRE.TM.CookLevin.Desc

end

/- MIPRE.TM.CookLevin.Sat -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The described formula and the answers

The two halves of item 1 of `thm:succinct-sat` for the describer: a satisfying assignment of
the described formula extending the two answer blocks exists iff the blocks are the two-bit
tape encodings (`tapeBits`) of strings of length at most `T` that the decider accepts within
`T` (`planning/succinct-cook-levin.md`, S3).

The bridge in both directions is the decoding: an assignment of the formula gives the tableau
assignment `w ∘ idxOf` (`sat_tableau_of_sat_formula3`), and an assignment of the tableau gives
the formula assignment `decodeVar · |>.elim false` (`sat_formula3_of_sat_tableau`). The answer
blocks match because the canonical index of an answer cell is its answer index (`idxOf_ans`)
and because a time-`0` row of a free tape reads exactly the tape encoding of the string it
holds (`decide_val_inputCellVal`).
-/

namespace MIPRE.TM.CookLevin.Desc

open Interp SAT Cost Fml

/-! ## The two-bit tape encoding on a time-`0` row -/

@[simp] theorem length_bits (l : BitStr) : (bits l).length = l.length := List.length_map _

theorem getElem_bits (l : BitStr) (k : ℕ) (h : k < (bits l).length) :
    (bits l)[k] = if l[k]'(by simpa using h) then Sym.one else Sym.zero :=
  List.getElem_map _

/-- The bit string of a list of symbols over `{0, 1}`. -/
def boolsOf (s : List Sym) : BitStr := s.map fun c => decide (c = Sym.one)

@[simp] theorem length_boolsOf (s : List Sym) : (boolsOf s).length = s.length := List.length_map _

theorem bits_boolsOf (s : List Sym) (h : ∀ c ∈ s, c = Sym.zero ∨ c = Sym.one) :
    bits (boolsOf s) = s := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    rw [boolsOf, List.map_cons, bits_cons, ← boolsOf,
      ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))]
    rcases h c (List.mem_cons_self ..) with rfl | rfl <;> simp

/-- **The time-`0` row of a free tape reads the tape encoding of the string it holds**: the
cell at position `k / 2 + 3` holds the blank for `k` even and `1` for `k` odd exactly when the
`k`-th bit of the encoding is set. -/
theorem decide_val_inputCellVal (e : ℕ) (ap : BitStr) (k : ℕ) {p : Pos (Sof e)}
    (hp : (p : ℕ) = k / 2 + 3) (hk : k < 2 * Sof e) :
    decide ((if k % 2 = 1 then CellVal.sym Sym.one else CellVal.blank) =
      inputCellVal (bits ap) p) = tapeBits ap k := by
  obtain ⟨pv, hpv⟩ := p
  subst hp
  have hnb : ¬ Pos.IsBdry (⟨k / 2 + 3, hpv⟩ : Pos (Sof e)) := by
    rw [isBdry_iff]
    simp only [Fin.val_mk]
    omega
  have hval : inputCellVal (bits ap) (⟨k / 2 + 3, hpv⟩ : Pos (Sof e)) =
      (ap[k / 2]?).elim CellVal.blank fun c => CellVal.sym (if c then Sym.one else Sym.zero) := by
    rw [inputCellVal, if_neg hnb]
    simp only [Fin.val_mk, Nat.add_sub_cancel]
    by_cases hin : k / 2 < ap.length
    · rw [dif_pos (show 3 ≤ k / 2 + 3 ∧ k / 2 < (bits ap).length from
        ⟨by omega, by simpa using hin⟩), List.getElem?_eq_getElem hin, getElem_bits]
      rfl
    · rw [dif_neg (show ¬ (3 ≤ k / 2 + 3 ∧ k / 2 < (bits ap).length) by
        rw [length_bits]; omega), List.getElem?_eq_none (by omega)]
      rfl
  rw [hval, tapeBits]
  by_cases hodd : k % 2 = 1
  · rw [if_pos hodd, if_neg (by omega : ¬ k % 2 = 0)]
    rcases hh : ap[k / 2]? with _ | c
    · simp [cellBits]
    · cases c <;> simp [cellBits]
  · rw [if_neg hodd, if_pos (by omega : k % 2 = 0)]
    rcases hh : ap[k / 2]? with _ | c
    · simp [cellBits]
    · cases c <;> simp [cellBits]

/-! ## The two bridges -/

section Bridge

variable (e T : ℕ) (D : Prog) (n : ℕ) (x y : BitStr)

/-- The assignment of the described formula read off a tableau assignment through the
decoding. -/
noncomputable def wOf (A : TabVar 7 6 Sym Ctl (Sof e) Gc → Bool) (i : Fin (2 ^ mOf e Gc)) : Bool :=
  (decodeVar e Gc (fieldsOf e Gc T (bitsOfNat (mOf e Gc) (i : ℕ)))).elim false A

theorem wOf_of_decode {A : TabVar 7 6 Sym Ctl (Sof e) Gc → Bool} {i : Fin (2 ^ mOf e Gc)}
    {v : TabVar 7 6 Sym Ctl (Sof e) Gc}
    (h : decodeVar e Gc (fieldsOf e Gc T (bitsOfNat (mOf e Gc) (i : ℕ))) = some v) :
    wOf e T A i = A v := by
  rw [wOf, h]
  rfl

/-- **From a tableau assignment to an assignment of the described formula.** -/
theorem sat_formula3_of_sat_tableau (hT : T ≤ Sof e) (hlen : FixedLen e D n T x y)
    (hTm : T + 3 < 2 ^ W e) (A : TabVar 7 6 Sym Ctl (Sof e) Gc → Bool)
    (hA : (tableauPlus e T (fixedOf D n T x y) chk).Sat A) :
    ((descCirc e T D n x y).formula3 (mOf e Gc)).Sat (wOf e T A) := by
  intro c hc
  obtain ⟨cl, hcl, hdec⟩ := (mem_formula3_iff e T c D n x y hT hlen hTm).mp hc
  simp only [candOfClause, Cand.Dec, LitDec] at hdec
  obtain ⟨⟨hd1, hs1⟩, ⟨hd2, hs2⟩, ⟨hd3, hs3⟩⟩ := hdec
  have key : Clause3.eval (wOf e T A) c = Clause3.eval A cl := by
    simp only [Clause3.eval, Lit.eval, wOf_of_decode e T hd1, wOf_of_decode e T hd2,
      wOf_of_decode e T hd3, hs1, hs2, hs3]
  rw [key]
  exact hA cl hcl

/-- **From an assignment of the described formula to a tableau assignment.** -/
theorem sat_tableau_of_sat_formula3 (hT : T ≤ Sof e) (hlen : FixedLen e D n T x y)
    (hTm : T + 3 < 2 ^ W e) (w : Fin (2 ^ mOf e Gc) → Bool)
    (hw : ((descCirc e T D n x y).formula3 (mOf e Gc)).Sat w) :
    (tableauPlus e T (fixedOf D n T x y) chk).Sat
      fun v => w ⟨idxOf e Gc T v, idxOf_lt e Gc T hT v⟩ := by
  intro cl hcl
  refine
    let c : Clause3 (Fin (2 ^ mOf e Gc)) :=
      ⟨⟨⟨idxOf e Gc T cl.l₁.var, idxOf_lt e Gc T hT _⟩, cl.l₁.pos⟩,
        ⟨⟨idxOf e Gc T cl.l₂.var, idxOf_lt e Gc T hT _⟩, cl.l₂.pos⟩,
        ⟨⟨idxOf e Gc T cl.l₃.var, idxOf_lt e Gc T hT _⟩, cl.l₃.pos⟩⟩
    ?_
  have hc : c ∈ (descCirc e T D n x y).formula3 (mOf e Gc) := by
    refine (mem_formula3_iff e T c D n x y hT hlen hTm).mpr ⟨cl, hcl, ?_, ?_, ?_⟩
    · exact ⟨decodeVar_fieldsOf_idxOf e Gc T hT _, rfl⟩
    · exact ⟨decodeVar_fieldsOf_idxOf e Gc T hT _, rfl⟩
    · exact ⟨decodeVar_fieldsOf_idxOf e Gc T hT _, rfl⟩
  have key : Clause3.eval w c =
      Clause3.eval (fun v => w ⟨idxOf e Gc T v, idxOf_lt e Gc T hT v⟩) cl := by
    simp only [Clause3.eval, Lit.eval, c]
  have hres := hw c hc
  rw [key] at hres
  exact hres

end Bridge

/-! ## The input tapes of the machine -/

theorem mem_bits' {s : Sym} {l : BitStr} (h : s ∈ bits l) : s = Sym.zero ∨ s = Sym.one := by
  rw [bits, List.mem_map] at h
  obtain ⟨c, -, rfl⟩ := h
  cases c <;> simp

theorem hfix_uInput (D : Prog) (n T : ℕ) (x y ap bp : BitStr) :
    ∀ (j : Fin 7) (s : List Sym), fixedOf D n T x y j = some s →
      uInput D n T x y ap bp j = s := by
  intro j s hj
  fin_cases j <;> simp_all [fixedOf, uInput]

theorem hfree_uInput (D : Prog) (n T : ℕ) (x y ap bp : BitStr) :
    ∀ j : Fin 7, fixedOf D n T x y j = none →
      ∀ s ∈ uInput D n T x y ap bp j, s = Sym.zero ∨ s = Sym.one := by
  intro j hj s hs
  fin_cases j
  · simp [fixedOf] at hj
  · simp [fixedOf] at hj
  · simp [fixedOf] at hj
  · simp [fixedOf] at hj
  · simp [fixedOf] at hj
  · exact mem_bits' (by simpa [uInput] using hs)
  · exact mem_bits' (by simpa [uInput] using hs)

theorem decide_inputCellVal_val (e : ℕ) (ap : BitStr) (k : ℕ) {p : Pos (Sof e)}
    (hp : (p : ℕ) = k / 2 + 3) (hk : k < 2 * Sof e) :
    decide (inputCellVal (bits ap) p =
      (if k % 2 = 1 then CellVal.sym Sym.one else CellVal.blank)) = tapeBits ap k := by
  rw [← decide_val_inputCellVal e ap k hp hk]
  exact decide_eq_decide.mpr eq_comm

/-! ## Item 1 of the theorem -/

section Main

variable (𝒟 : Decider) (n T : ℕ) (x y : BitStr) (e : ℕ)

/-- **Completeness**: if the answers encode strings the decider accepts within `T`, the
described formula has a satisfying assignment extending them. -/
theorem extendsAnswers_of_encodesAccepted (hT : T ≤ Sof e)
    (hlen : FixedLen e 𝒟.prog n T x y) (hTm : T + 3 < 2 ^ W e)
    (hrb : ∀ ap bp : BitStr, ap.length ≤ T → bp.length ≤ T →
      runBound 𝒟.prog n x y ap bp T ≤ Sof e)
    (h4T : 4 * T ≤ 2 ^ mOf e Gc) (a b : Fin (2 * T) → Bool)
    (h : EncodesAccepted 𝒟 n x y T a b) :
    ExtendsAnswers h4T ((descCirc e T 𝒟.prog n x y).formula3 (mOf e Gc)) a b := by
  obtain ⟨ap, bp, hap, hbp, ha, hb, hacc⟩ := h
  obtain ⟨m₀, hm₀, hfrom⟩ := accepts_of_acceptsWithin 𝒟 n x y ap bp T hap hbp hacc
  have hacc' : AcceptsIn U Sym.one (uInput 𝒟.prog n T x y ap bp) (Sof e) :=
    hfrom.acceptsIn (le_trans hm₀ (hrb ap bp hap hbp))
  set A := runAssign U Sym.one (input := uInput 𝒟.prog n T x y ap bp) chk with hAdef
  -- the tableau and the two answer-end clauses
  have hsatT : (tableauPlus e T (fixedOf 𝒟.prog n T x y) chk).Sat A := by
    rintro cl (hcl | hcl)
    · exact tableau_sat_of_acceptsIn U Sym.one chk Sym.zero Sym.one (fixedOf 𝒟.prog n T x y)
        chk_isCheckCircuit chk_refsLt (hfix_uInput 𝒟.prog n T x y ap bp)
        (hfree_uInput 𝒟.prog n T x y ap bp) hacc' cl hcl
    · obtain ⟨jt, p, hjt, hp, rfl⟩ := hcl
      rw [unit_eval, hAdef, runAssign_cell]
      have hcell : inputCellVal (uInput 𝒟.prog n T x y ap bp jt) p = CellVal.blank := by
        rcases hjt with hjt | hjt
        · have h5 : jt = Interp.A := Fin.ext (by rw [hjt]; rfl)
          rw [h5, uInput_A, inputCellVal, if_neg (by rw [isBdry_iff]; omega),
            dif_neg (by rw [length_bits]; omega)]
        · have h6 : jt = Interp.B := Fin.ext (by rw [hjt]; rfl)
          rw [h6, uInput_B, inputCellVal, if_neg (by rw [isBdry_iff]; omega),
            dif_neg (by rw [length_bits]; omega)]
      simp only [baseAssign, cellValAt_inl, hcell, decide_eq_true_eq]
  refine ⟨wOf e T A, ?_, ?_, sat_formula3_of_sat_tableau e T 𝒟.prog n x y hT hlen hTm A hsatT⟩
  · intro j
    obtain ⟨jt, p, hjt, hp, hdec⟩ := decodeVar_ans e Gc T hT (show (j : ℕ) < 4 * T by omega)
    have hrj : rOf T (j : ℕ) = (j : ℕ) := by unfold rOf; rw [if_pos (by omega)]
    have h5 : jt = Interp.A := Fin.ext (by rw [hjt]; unfold tapeIdx; rw [if_pos (by omega)]; rfl)
    rw [show wOf e T A ⟨(j : ℕ), by omega⟩ = A (.cell 0 (.inl jt) p (valOf T (j : ℕ))) from
      wOf_of_decode e T hdec, ha j, hAdef, runAssign_cell]
    simp only [baseAssign, cellValAt_inl, h5, uInput_A, valOf, hrj]
    exact decide_inputCellVal_val e ap (j : ℕ) (by rw [hp, hrj]) (by omega)
  · intro j
    obtain ⟨jt, p, hjt, hp, hdec⟩ :=
      decodeVar_ans e Gc T hT (show 2 * T + (j : ℕ) < 4 * T by omega)
    have hrj : rOf T (2 * T + (j : ℕ)) = (j : ℕ) := by
      unfold rOf
      rw [if_neg (by omega)]
      omega
    have h6 : jt = Interp.B := Fin.ext (by rw [hjt]; unfold tapeIdx; rw [if_neg (by omega)]; rfl)
    rw [show wOf e T A ⟨2 * T + (j : ℕ), by omega⟩ =
      A (.cell 0 (.inl jt) p (valOf T (2 * T + (j : ℕ)))) from wOf_of_decode e T hdec, hb j,
      hAdef, runAssign_cell]
    simp only [baseAssign, cellValAt_inl, h6, uInput_B, valOf, hrj]
    exact decide_inputCellVal_val e bp (j : ℕ) (by rw [hp, hrj]) (by omega)

/-- A blank at an interior cell bounds the string on the tape. -/
theorem length_le_of_inputCellVal_blank {S : ℕ} (s : List Sym) (p : Pos S) (hnb : ¬ Pos.IsBdry p)
    (h3 : 3 ≤ (p : ℕ)) (h : inputCellVal s p = CellVal.blank) : s.length ≤ (p : ℕ) - 3 := by
  rw [inputCellVal, if_neg hnb] at h
  by_contra hlt
  rw [dif_pos ⟨h3, by omega⟩] at h
  exact absurd h (by simp)

/-- **Soundness**: a satisfying assignment of the described formula extending the answers gives
strings of length at most `T`, encoded by the answers, that the decider accepts within `T`. -/
theorem encodesAccepted_of_extendsAnswers (hT : T ≤ Sof e)
    (hlen : FixedLen e 𝒟.prog n T x y) (hTm : T + 3 < 2 ^ W e)
    (h4T : 4 * T ≤ 2 ^ mOf e Gc) (a b : Fin (2 * T) → Bool)
    (h : ExtendsAnswers h4T ((descCirc e T 𝒟.prog n x y).formula3 (mOf e Gc)) a b) :
    EncodesAccepted 𝒟 n x y T a b := by
  obtain ⟨w, hwa, hwb, hsat⟩ := h
  have hAsat := sat_tableau_of_sat_formula3 e T 𝒟.prog n x y hT hlen hTm w hsat
  set A : TabVar 7 6 Sym Ctl (Sof e) chk.gates.length → Bool :=
    fun v => w ⟨idxOf e Gc T v, idxOf_lt e Gc T hT v⟩ with hAdef
  have hAeq : ∀ v, A v = w ⟨idxOf e Gc T v, idxOf_lt e Gc T hT v⟩ := fun v => by rw [hAdef]
  obtain ⟨h1, h2, h3, h4⟩ := acceptsIn_of_tableau_sat U Sym.one Sym.zero Sym.one
    (fixedOf 𝒟.prog n T x y) chk A (fun cl hcl => hAsat cl (Or.inl hcl)) chk_isCheckCircuit
    chk_refsLt chk_inputsLt chk_gates_ne
  set inp := inputOf Sym.zero Sym.one (fixedOf 𝒟.prog n T x y) chk A with hinp
  -- the two free tapes hold strings over `{0, 1}`
  have hbits : ∀ jt : Fin 7, fixedOf 𝒟.prog n T x y jt = none →
      bits (boolsOf (inp jt)) = inp jt := fun jt hjt => bits_boolsOf _ (h2 jt hjt)
  have hbits5 : bits (boolsOf (inp 5)) = inp 5 := hbits 5 (by simp [fixedOf])
  have hbits6 : bits (boolsOf (inp 6)) = inp 6 := hbits 6 (by simp [fixedOf])
  -- the strings are short, by the answer-end clauses
  have hshort : ∀ jt : Fin 7, ((jt : ℕ) = 5 ∨ (jt : ℕ) = 6) → (inp jt).length ≤ T := by
    intro jt hjt
    have hpos : T + 3 < numCells (Sof e) := by unfold numCells; omega
    have hclmem : unit (.cell 0 (.inl jt) ⟨T + 3, hpos⟩ CellVal.blank) true ∈
        tableauPlus e T (fixedOf 𝒟.prog n T x y) chk :=
      Or.inr ⟨jt, ⟨T + 3, hpos⟩, hjt, rfl, rfl⟩
    have hval := (unit_eval A _ true).mp (hAsat _ hclmem)
    rw [h3 jt ⟨T + 3, hpos⟩ CellVal.blank] at hval
    have hbl := (of_decide_eq_true hval).symm
    have hle := length_le_of_inputCellVal_blank (inp jt) (⟨T + 3, hpos⟩ : Pos (Sof e))
      (by rw [isBdry_iff]; simp only [Fin.val_mk]; omega) (by simp) hbl
    simpa using hle
  -- the answer blocks are the tape encodings of the strings
  have hans : ∀ (jt : Fin 7) (k : ℕ) (hk : k < 4 * T), (jt : ℕ) = tapeIdx T k →
      bits (boolsOf (inp jt)) = inp jt →
      w ⟨k, by omega⟩ = tapeBits (boolsOf (inp jt)) (rOf T k) := by
    intro jt k hk hjt hbj
    obtain ⟨jt', p, hjt', hp, hdec⟩ := decodeVar_ans e Gc T hT hk
    have hjj : jt' = jt := Fin.ext (by rw [hjt', hjt])
    have hidx : idxOf e Gc T (.cell 0 (.inl jt') p (valOf T k)) = k :=
      idxOf_ans e Gc T hT hk hjt' hp
    have hAv : A (.cell 0 (.inl jt') p (valOf T k)) = w ⟨k, by omega⟩ := by
      rw [hAeq]
      congr 1
      simp only [Fin.mk.injEq]
      exact hidx
    have hk2 : rOf T k < 2 * Sof e := by have := rOf_lt T k hk; omega
    have hcell : inputCellVal (inp jt) p = inputCellVal (bits (boolsOf (inp jt))) p := by
      rw [hbj]
    rw [← hAv, h3 jt' p (valOf T k), hjj, hcell, valOf]
    exact decide_val_inputCellVal e _ (rOf T k) (by rw [hp]) hk2
  -- the machine's inputs are the strings read off the time-`0` rows
  have huinp : uInput 𝒟.prog n T x y (boolsOf (inp 5)) (boolsOf (inp 6)) = inp := by
    funext j
    fin_cases j
    · exact (h1 0 (S 𝒟.prog.toData) (by simp [fixedOf])).symm
    · exact (h1 1 (S (encode n)) (by simp [fixedOf])).symm
    · exact (h1 2 (List.replicate T Sym.one) (by simp [fixedOf])).symm
    · exact (h1 3 (S (encode x)) (by simp [fixedOf])).symm
    · exact (h1 4 (S (encode y)) (by simp [fixedOf])).symm
    · exact hbits5
    · exact hbits6
  refine ⟨boolsOf (inp 5), boolsOf (inp 6), by simpa using hshort 5 (Or.inl rfl),
    by simpa using hshort 6 (Or.inr rfl), ?_, ?_, ?_⟩
  · intro j
    have hrj : rOf T (j : ℕ) = (j : ℕ) := by unfold rOf; rw [if_pos (by omega)]
    have h5 : ((5 : Fin 7) : ℕ) = tapeIdx T (j : ℕ) := by
      unfold tapeIdx; rw [if_pos (by omega)]; rfl
    rw [← hwa j, hans 5 (j : ℕ) (by omega) h5 hbits5, hrj]
  · intro j
    have hrj : rOf T (2 * T + (j : ℕ)) = (j : ℕ) := by
      unfold rOf
      rw [if_neg (by omega)]
      omega
    have h6 : ((6 : Fin 7) : ℕ) = tapeIdx T (2 * T + (j : ℕ)) := by
      unfold tapeIdx; rw [if_neg (by omega)]; rfl
    rw [← hwb j, hans 6 (2 * T + (j : ℕ)) (by omega) h6 hbits6, hrj]
  · refine acceptsWithin_of_accepts 𝒟 n x y _ _ T (by simpa using hshort 5 (Or.inl rfl))
      (by simpa using hshort 6 (Or.inr rfl)) (Sof e) ?_
    rw [huinp]
    exact h4

/-- **Item 1 of `thm:succinct-sat` for the describer.** -/
theorem extendsAnswers_iff (hT : T ≤ Sof e) (hlen : FixedLen e 𝒟.prog n T x y)
    (hTm : T + 3 < 2 ^ W e)
    (hrb : ∀ ap bp : BitStr, ap.length ≤ T → bp.length ≤ T →
      runBound 𝒟.prog n x y ap bp T ≤ Sof e)
    (h4T : 4 * T ≤ 2 ^ mOf e Gc) (a b : Fin (2 * T) → Bool) :
    ExtendsAnswers h4T ((descCirc e T 𝒟.prog n x y).formula3 (mOf e Gc)) a b ↔
      EncodesAccepted 𝒟 n x y T a b :=
  ⟨encodesAccepted_of_extendsAnswers 𝒟 n T x y e hT hlen hTm h4T a b,
    extendsAnswers_of_encodesAccepted 𝒟 n T x y e hT hlen hTm hrb h4T a b⟩

end Main

end MIPRE.TM.CookLevin.Desc

end

/- MIPRE.TM.CookLevin.DescProg -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The describer as a program

`descCircP` is the describer circuit as a polynomial-time function of
`((e in unary, T), (𝒟, n), (x, y))`, and `descCircP_apply` says it is `descCirc`. This is
item 4 of `thm:succinct-sat`; item 3, the gate bound, follows from it, because
`PolyTimeFun.esize_apply_le` bounds the size of the output of a program by its time bound
(`planning/succinct-cook-levin.md`, S3).
-/

namespace MIPRE.TM.CookLevin.Desc

open Interp SAT Cost Cost.PolyTimeFun

/-! ## The candidate of the describer -/

variable {ι : Type*} [SizedEncoding ι]

/-- The sign at the offset `3 m + k`. -/
noncomputable def signR (eu : PolyTimeFun ι Unary) (k : ℕ) : PolyTimeFun ι Fml :=
  ap₁ Fml.inpF (ap₁ (incN k) (ap₁ unaryToBin (ap₁ (nsmulU 3) (mU eu))))

theorem signR_apply (eu : PolyTimeFun ι Unary) (k : ℕ) (i : ι) :
    signR eu k i = Fml.inp (3 * mOf (eu i).length Gc + k) := by
  rw [signR, ap₁_apply, Fml.inpF_apply, ap₁_apply, incN_apply, ap₁_apply, unaryToBin_apply,
    ap₁_apply, length_nsmulU, length_mU]

/-- `candOf`: the three field records at the bases `0`, `m` and `2 m`, and the three signs. -/
noncomputable def candR (eu : PolyTimeFun ι Unary) (TR : PolyTimeFun ι ℕ) : CandR ι where
  A₁ := litFieldsR eu TR (const [])
  σ₁ := signR eu 0
  A₂ := litFieldsR eu TR (mU eu)
  σ₂ := signR eu 1
  A₃ := litFieldsR eu TR (ap₁ (nsmulU 2) (mU eu))
  σ₃ := signR eu 2

theorem candR_ev (eu : PolyTimeFun ι Unary) (TR : PolyTimeFun ι ℕ) (i : ι) :
    (candR eu TR).ev i = candOf (eu i).length Gc (TR i) := by
  have h1 : ((const [] : PolyTimeFun ι Unary) i).length = 0 := rfl
  have h2 : (mU eu i).length = mOf (eu i).length Gc := length_mU eu i
  have h3 : (ap₁ (nsmulU 2) (mU eu) i).length = 2 * mOf (eu i).length Gc := by
    rw [ap₁_apply, length_nsmulU, length_mU]
  simp only [CandR.ev, candR, candOf, CandF.mk.injEq]
  refine ⟨?_, signR_apply eu 0 i, ?_, signR_apply eu 1 i, ?_, signR_apply eu 2 i⟩
  · rw [litFieldsR_ev, h1]
  · rw [litFieldsR_ev, h2]
  · rw [litFieldsR_ev, h3]

/-! ## The fixed tapes -/

/-- The symbol codes of the serialization of a value. -/
noncomputable def codesP : PolyTimeFun Data (List ℕ) :=
  (map (PolyTimeFun.ite (PolyTimeFun.id Bool) (const (symCode (.sym Sym.one)))
    (const (symCode (.sym Sym.zero))))).comp PolyTimeFun.toBits

theorem codesOf_S (d : Data) : codesOf (S d) =
    d.toBits.map fun b => if b then symCode (.sym Sym.one) else symCode (.sym Sym.zero) := by
  rw [codesOf, S, bits, List.map_map]
  congr 1
  funext b
  cases b <;> rfl

@[simp] theorem codesP_apply (d : Data) : codesP d = codesOf (S d) := by
  rw [codesOf_S, codesP, comp_apply, map_apply, PolyTimeFun.toBits_apply]
  congr 1

/-- A bit string as its encoding. -/
noncomputable def bitsData : PolyTimeFun BitStr Data :=
  PolyTimeFun.ofEncodeEq (fun l => encode l) fun _ => rfl

@[simp] theorem bitsData_apply (l : BitStr) : bitsData l = encode l := rfl

/-- `tabsOf`: the value formulas of the five fixed tapes. -/
noncomputable def tabsR (eu : PolyTimeFun ι Unary) (TR : PolyTimeFun ι ℕ)
    (b : PolyTimeFun ι Unary) (DR : PolyTimeFun ι Prog) (nR : PolyTimeFun ι ℕ)
    (xR yR : PolyTimeFun ι BitStr) : PolyTimeFun ι (List (ℕ × Fml)) :=
  let A := litFieldsR eu TR b
  listOf [
    (const 0).pair (cellValR eu A (ap₁ codesP (ap₁ PolyTimeFun.progData DR))),
    (const 1).pair (cellValR eu A (ap₁ codesP (ap₁ PolyTimeFun.natData nR))),
    (const 2).pair (unaryValR eu A TR),
    (const 3).pair (cellValR eu A (ap₁ codesP (ap₁ bitsData xR))),
    (const 4).pair (cellValR eu A (ap₁ codesP (ap₁ bitsData yR)))]

theorem tabsR_apply (eu : PolyTimeFun ι Unary) (TR : PolyTimeFun ι ℕ)
    (b : PolyTimeFun ι Unary) (DR : PolyTimeFun ι Prog) (nR : PolyTimeFun ι ℕ)
    (xR yR : PolyTimeFun ι BitStr) (i : ι) :
    tabsR eu TR b DR nR xR yR i =
      tabsOf (eu i).length (TR i) (DR i) (nR i) (xR i) (yR i)
        (litFields (eu i).length Gc (TR i) (b i).length) := by
  have hA : (litFieldsR eu TR b : FieldsR ι).ev i =
      litFields (eu i).length Gc (TR i) (b i).length := litFieldsR_ev eu TR b i
  simp only [tabsR, listOf_apply, List.map_cons, List.map_nil, pair_apply, const_apply,
    ap₁_apply, cellValR_apply, unaryValR_apply, codesP_apply, bitsData_apply, hA, tabsOf]
  rfl

/-! ## The describer -/

/-- The input of the describer: `e` in unary and the time bound, the decider and the index,
the two questions. -/
abbrev DInp := (Unary × ℕ) × (Prog × ℕ) × (BitStr × BitStr)

noncomputable def euI : PolyTimeFun DInp Unary := ap₁ fst fst
noncomputable def TI : PolyTimeFun DInp ℕ := ap₁ snd fst
noncomputable def DI : PolyTimeFun DInp Prog := ap₁ fst (ap₁ fst snd)
noncomputable def nI : PolyTimeFun DInp ℕ := ap₁ snd (ap₁ fst snd)
noncomputable def xI : PolyTimeFun DInp BitStr := ap₁ fst (ap₁ snd snd)
noncomputable def yI : PolyTimeFun DInp BitStr := ap₁ snd (ap₁ snd snd)

@[simp] theorem euI_apply (p : DInp) : euI p = p.1.1 := rfl
@[simp] theorem TI_apply (p : DInp) : TI p = p.1.2 := rfl
@[simp] theorem DI_apply (p : DInp) : DI p = p.2.1.1 := rfl
@[simp] theorem nI_apply (p : DInp) : nI p = p.2.1.2 := rfl
@[simp] theorem xI_apply (p : DInp) : xI p = p.2.2.1 := rfl
@[simp] theorem yI_apply (p : DInp) : yI p = p.2.2.2 := rfl

/-- `descFml`, as a program. -/
noncomputable def descFmlP : PolyTimeFun DInp Fml :=
  tableauPlusR euI TI (candR euI TI) (tabsR euI TI (const []) DI nI xI yI) (const [5, 6])

theorem descFmlP_apply (p : DInp) :
    descFmlP p = descFml p.1.1.length p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2 := by
  rw [descFmlP, tableauPlusR_apply, candR_ev, tabsR_apply, descFml]
  rfl

/-- **The describer circuit, as a program** (item 4 of `thm:succinct-sat`): the flattening of
`descFml` on `3 m + 3` inputs. -/
noncomputable def descCircP : PolyTimeFun DInp Circuit :=
  ap₂ Fml.toCircuitF
    (ap₁ unaryToBin (ap₂ addU (ap₁ (nsmulU 3) (mU euI)) (const (unary 3)))) descFmlP

theorem descCircP_apply (p : DInp) :
    descCircP p = descCirc p.1.1.length p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2 := by
  rw [descCircP, ap₂_apply, Fml.toCircuitF_apply, descFmlP_apply, ap₁_apply, unaryToBin_apply,
    ap₂_apply, length_addU, ap₁_apply, length_nsmulU, length_mU, const_apply, length_unary,
    descCirc, euI_apply]

/-! ## The gate bound (item 3)

Item 3 needs no separate induction over the builders: a program's output is no larger than
its running time (`PolyTimeFun.esize_apply_le`), and a circuit's gate count is at most the
size of its encoding, so the gate bound of the describer *is* the time bound of the program
that writes it, which is an explicit polynomial. -/

theorem size_le_esize (C : Circuit) : C.size ≤ esize C := by
  have h1 : C.size ≤ esize C.gates := length_le_esize_list _
  have h2 : esize C = esize (C.inputs, C.gates) := rfl
  rw [h2, esize_prod]
  omega

/-! ## The width `e` and the index width (item 5) -/

/-- `Nat.size`, in unary: one unit per bit. -/
noncomputable def sizeU : PolyTimeFun ℕ Unary :=
  (map (const ())).comp PolyTimeFun.natBits

@[simp] theorem length_sizeU (k : ℕ) : (sizeU k).length = Nat.size k := by
  rw [sizeU, comp_apply, map_apply, PolyTimeFun.natBits_apply, List.length_map,
    Nat.size_eq_bits_len]

/-- `eOf`, in unary: it is affine in `Nat.size T` and `Nat.size σ`. -/
noncomputable def eP : PolyTimeFun (ℕ × ℕ) Unary :=
  ap₂ addU (ap₂ addU (ap₁ (nsmulU 5) (ap₁ sizeU fst)) (ap₁ (nsmulU 5) (ap₁ sizeU snd)))
    (const (unary 24))

@[simp] theorem length_eP (p : ℕ × ℕ) : (eP p).length = eOf p.1 p.2 := by
  rw [eP, ap₂_apply, length_addU, ap₂_apply, length_addU, ap₁_apply, length_nsmulU, ap₁_apply,
    length_sizeU, ap₁_apply, length_nsmulU, ap₁_apply, length_sizeU, const_apply, length_unary,
    fst_apply, snd_apply, eOf]

/-- The index width `m`, as a program: it is affine in `e`, so it is an `append` in unary. -/
noncomputable def mP : PolyTimeFun Unary ℕ := ap₁ unaryToBin (mU (PolyTimeFun.id _))

@[simp] theorem mP_apply (u : Unary) : mP u = mOf u.length Gc := by
  rw [mP, ap₁_apply, unaryToBin_apply, length_mU, PolyTimeFun.id_apply]

/-! ## The describer in the theorem's own parameters -/

/-- The input of the theorem's algorithm: the time bound and the size bound, the decider and
the index, the two questions. `e` is computed from `T` and `σ`. -/
abbrev PInp := (ℕ × ℕ) × (Prog × ℕ) × (BitStr × BitStr)

/-- **The describer, in the theorem's own parameters.** -/
noncomputable def describeP : PolyTimeFun PInp Circuit :=
  descCircP.comp (((ap₁ eP fst).pair (ap₁ fst fst)).pair snd)

theorem describeP_apply (p : PInp) :
    describeP p = descCirc (eOf p.1.1 p.1.2) p.1.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2 := by
  rw [describeP, comp_apply, descCircP_apply]
  simp

/-- The gate-count bound of the describer, in the theorem's own parameters. -/
noncomputable def describeSize : Polynomial ℕ := describeP.timeBound

theorem describe_size_le (p : PInp) : (describeP p).size ≤ describeSize.eval (esize p) :=
  (size_le_esize _).trans (describeP.esize_apply_le p)

/-- The index width, in the theorem's own parameters. -/
noncomputable def describeM : PolyTimeFun (ℕ × ℕ) ℕ := mP.comp eP

@[simp] theorem describeM_apply (p : ℕ × ℕ) : describeM p = mOf (eOf p.1 p.2) Gc := by
  rw [describeM, comp_apply, mP_apply, length_eP]

end MIPRE.TM.CookLevin.Desc

end

/- MIPRE.TM.CookLevin.Assemble -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Assembling the succinct Cook–Levin theorem

`MIPRE.SAT.succinctCookLevin` inhabits `SuccinctCookLevin`, which is blueprint
`thm:succinct-sat`. Everything mathematical is already proved; what is left is to discharge,
from the validity hypotheses, the side conditions the describer's theorems carry at
`e = eOf T σ`, and to name the two parameter functions.

* `T ≤ Sof (eOf T σ)`, `T + 3 < 2 ^ W (eOf T σ)` and `FixedLen`: the five fixed tapes are
  shorter than the tableau, since `|𝒟| ≤ σ < 2 ^ ⌈log σ⌉` and `2 ⌈log n⌉ ≤ T`, `|x|, |y| ≤ Q
  ≤ T`, and `eOf` has `5 ⌈log T⌉ + 5 ⌈log σ⌉ + 24` in the exponent.
* `4 T ≤ 2 ^ m`: an answer index is below `2 ^ flagOff`, and `flagOff < m`.
* The gate bound: the time bound of the program, evaluated at a linear majorant of the size of
  its input. To make it *computable from the parameters in time polynomial in their bit
  lengths* (item 5) it is rounded up to a power of two, `s = 2 ^ (k · r + c)` with
  `r = ⌈log ⌈log n⌉⌉ + ⌈log ⌈log T⌉⌉ + ⌈log Q⌉ + ⌈log σ⌉`: that needs no arithmetic on
  numbers, only `pow2P` on a unary exponent, and it is squeezed between the true gate count
  and a polynomial in `⌈log n⌉ + ⌈log T⌉ + Q + σ` (`planning/succinct-cook-levin.md`, S4).
-/

namespace MIPRE.TM.CookLevin.Desc

open Interp SAT Cost Cost.PolyTimeFun

/-! ## Sizes of encodings -/

theorem size_le_self (k : ℕ) : Nat.size k ≤ k := Nat.size_le.2 Nat.lt_two_pow_self

/-! ## The tableau is long enough -/

theorem two_pow_le_Sof (T σ k : ℕ) (h : k ≤ eOf T σ) : 2 ^ k ≤ Sof (eOf T σ) :=
  Nat.pow_le_pow_right (by omega) h

theorem T_le_Sof (T σ : ℕ) : T ≤ Sof (eOf T σ) := by
  have h1 := Nat.lt_size_self T
  have h2 := two_pow_le_Sof T σ (Nat.size T) (by unfold eOf; omega)
  omega

theorem four_T_add_one_le_Sof (T σ : ℕ) : 4 * T + 1 ≤ Sof (eOf T σ) := by
  have h1 := Nat.lt_size_self T
  have h2 := two_pow_le_Sof T σ (Nat.size T + 2) (by unfold eOf; omega)
  have h3 : (2 : ℕ) ^ (Nat.size T + 2) = 4 * 2 ^ Nat.size T := by rw [pow_add]; ring
  omega

theorem sigma_le_Sof (T σ : ℕ) : σ ≤ Sof (eOf T σ) := by
  have h1 := Nat.lt_size_self σ
  have h2 := two_pow_le_Sof T σ (Nat.size σ) (by unfold eOf; omega)
  omega

theorem T_add_three_lt (T σ : ℕ) : T + 3 < 2 ^ W (eOf T σ) := by
  have hT := T_le_Sof T σ
  have h1 : (2 : ℕ) ^ W (eOf T σ) = 16 * Sof (eOf T σ) := by
    unfold W Sof; rw [pow_add]; ring
  have h2 : 0 < Sof (eOf T σ) := Nat.two_pow_pos _
  omega

/-- The five fixed input tapes are shorter than the tableau. -/
theorem fixedLen_of_valid (D : Prog) (n T Q σ : ℕ) (x y : BitStr)
    (hV : Valid D n T Q σ x y) : FixedLen (eOf T σ) D n T x y := by
  have hT := T_le_Sof T σ
  have h4T := four_T_add_one_le_Sof T σ
  have hσ := sigma_le_Sof T σ
  have hD : esize D ≤ Sof (eOf T σ) := le_trans hV.size_le hσ
  have hn : esize n ≤ Sof (eOf T σ) := by
    have := esize_nat_le n
    have := hV.logn_le
    omega
  have hx : esize x ≤ Sof (eOf T σ) := by
    have := esize_bitStr_le x
    have := hV.x_le
    have := hV.q_le
    omega
  have hy : esize y ≤ Sof (eOf T σ) := by
    have := esize_bitStr_le y
    have := hV.y_le
    have := hV.q_le
    omega
  intro j s hj
  fin_cases j <;> simp [fixedOf] at hj
  all_goals subst hj
  all_goals simp only [length_S, List.length_replicate]
  · exact hD
  · exact hn
  · exact hT
  · exact hx
  · exact hy

/-- An answer index is below `2 ^ m`. -/
theorem four_T_le_m (T σ : ℕ) : 4 * T ≤ 2 ^ mOf (eOf T σ) Gc := by
  refine le_trans (four_T_le_flag (eOf T σ) Gc T (T_le_Sof T σ)) ?_
  exact Nat.pow_le_pow_right (by omega) (flag_lt_m (eOf T σ) Gc).le

/-! ## The describer in the order the structure asks for -/

/-- `((𝒟, n, T, Q, σ), x, y)` reordered to `((T, σ), (𝒟, n), (x, y))`. -/
noncomputable def toPInp : PolyTimeFun DescInput PInp :=
  let pR : PolyTimeFun DescInput (Prog × ℕ × ℕ × ℕ × ℕ) := fst
  let DR : PolyTimeFun DescInput Prog := ap₁ fst pR
  let nR : PolyTimeFun DescInput ℕ := ap₁ fst (ap₁ snd pR)
  let TR : PolyTimeFun DescInput ℕ := ap₁ fst (ap₁ snd (ap₁ snd pR))
  let σR : PolyTimeFun DescInput ℕ := ap₁ snd (ap₁ snd (ap₁ snd (ap₁ snd pR)))
  (TR.pair σR).pair ((DR.pair nR).pair ((ap₁ fst snd).pair (ap₁ snd snd)))

@[simp] theorem toPInp_apply (inp : DescInput) :
    toPInp inp = ((inp.1.2.2.1, inp.1.2.2.2.2), (inp.1.1, inp.1.2.1), inp.2.1, inp.2.2) := rfl

/-- **The describer, in the structure's argument order.** -/
noncomputable def describeCirc : PolyTimeFun DescInput Circuit := describeP.comp toPInp

theorem describeCirc_apply (D : Prog) (n T Q σ : ℕ) (x y : BitStr) :
    describeCirc ((D, n, T, Q, σ), x, y) = descCirc (eOf T σ) T D n x y := by
  rw [describeCirc, comp_apply, describeP_apply, toPInp_apply]

/-! ## The size of the describer's input -/

/-- The parameter the gate bound is a polynomial in. -/
def LOf (n T Q σ : ℕ) : ℕ := Nat.size n + Nat.size T + Q + σ

theorem esize_toPInp_le (D : Prog) (n T Q σ : ℕ) (x y : BitStr) (hV : Valid D n T Q σ x y) :
    esize (toPInp ((D, n, T, Q, σ), x, y)) ≤ 21 * LOf n T Q σ + 10 := by
  have h : esize (toPInp ((D, n, T, Q, σ), x, y)) =
      esize T + esize σ + esize D + esize n + esize x + esize y + 5 := by
    rw [toPInp_apply]
    simp only [esize_prod]
    omega
  have hT := esize_nat_le T
  have hσ := esize_nat_le σ
  have hσ' := size_le_self σ
  have hn := esize_nat_le n
  have hx := esize_bitStr_le x
  have hy := esize_bitStr_le y
  have h1 := hV.size_le
  have h2 := hV.x_le
  have h3 := hV.y_le
  unfold LOf
  omega

/-! ## The two parameter functions -/

/-- The variable-count exponent `m(T, σ)`. -/
noncomputable def mParam (T σ : ℕ) : ℕ := mOf (eOf T σ) Gc

theorem mParam_eq (T σ : ℕ) :
    mParam T σ = 431 + Qb + Gb Gc + 75 * Nat.size T + 75 * Nat.size σ := by
  unfold mParam mOf W eOf
  ring

theorem mParam_le (T σ : ℕ) :
    mParam T σ ≤ (431 + Qb + Gb Gc + 75) * (Nat.size T + Nat.size σ + 1) := by
  rw [mParam_eq]
  have h1 : 75 * Nat.size T ≤ (431 + Qb + Gb Gc + 75) * Nat.size T :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : 75 * Nat.size σ ≤ (431 + Qb + Gb Gc + 75) * Nat.size σ :=
    Nat.mul_le_mul_right _ (by omega)
  have h3 : (431 + Qb + Gb Gc + 75) * (Nat.size T + Nat.size σ + 1) =
      (431 + Qb + Gb Gc + 75) * Nat.size T + (431 + Qb + Gb Gc + 75) * Nat.size σ +
        (431 + Qb + Gb Gc + 75) := by ring
  omega

/-- The bit lengths of the parameters: the exponent of the gate bound is a multiple of this,
which is why the bound is computable without any arithmetic on numbers. -/
def rParam (n T Q σ : ℕ) : ℕ :=
  Nat.size (Nat.size n) + Nat.size (Nat.size T) + Nat.size Q + Nat.size σ

/-! ### Rounding a polynomial bound up to a power of two

Item 5 asks for the gate bound to be computable in time polynomial in the *bit lengths* of
the parameters, while item 3 lets it grow polynomially in `Q` and `σ` themselves. So the
bound is a number of about `log Q + log σ` bits that depends polynomially on `Q`, and
computing it looks as though it needs binary multiplication, which the ambient model does not
have. `roundUp P` is the way out: a power of two whose exponent is a multiple of `rParam`, so
that the exponent is unary and the value is `pow2P` on it. It is squeezed between `P` and a
polynomial, which is `le_roundUp` and `roundUp_le`. -/

/-- The degree of a polynomial bound. -/
noncomputable def roundK (P : Polynomial ℕ) : ℕ := P.natDegree

/-- The coefficient sum of a polynomial bound. -/
noncomputable def roundA (P : Polynomial ℕ) : ℕ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i

/-- The additive constant of the rounded bound. -/
noncomputable def roundC (P : Polynomial ℕ) : ℕ := Nat.size (roundA P * 5 ^ roundK P)

/-- **A polynomial bound, rounded up to a power of two** whose exponent is a multiple of the
bit lengths of the parameters. -/
noncomputable def roundUp (P : Polynomial ℕ) (n T Q σ : ℕ) : ℕ :=
  2 ^ (roundK P * rParam n T Q σ + roundC P)

theorem L_lt (n T Q σ : ℕ) : LOf n T Q σ + 1 ≤ 5 * 2 ^ rParam n T Q σ := by
  have h0 : 0 < (2 : ℕ) ^ rParam n T Q σ := Nat.two_pow_pos _
  have h1 : Nat.size n < 2 ^ rParam n T Q σ :=
    lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by omega) (by unfold rParam; omega))
  have h2 : Nat.size T < 2 ^ rParam n T Q σ :=
    lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by omega) (by unfold rParam; omega))
  have h3 : Q < 2 ^ rParam n T Q σ :=
    lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by omega) (by unfold rParam; omega))
  have h4 : σ < 2 ^ rParam n T Q σ :=
    lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by omega) (by unfold rParam; omega))
  unfold LOf
  omega

/-- **The rounded bound dominates the polynomial.** -/
theorem le_roundUp (P : Polynomial ℕ) (n T Q σ : ℕ) :
    P.eval (LOf n T Q σ) ≤ roundUp P n T Q σ := by
  have h1 : P.eval (LOf n T Q σ) ≤ P.eval (LOf n T Q σ + 1) :=
    polynomial_eval_mono _ (by omega)
  have h2 : P.eval (LOf n T Q σ + 1) ≤ roundA P * (LOf n T Q σ + 1) ^ roundK P :=
    polynomial_eval_le_sum_coeff_mul_pow P (by omega)
  have h3 : (LOf n T Q σ + 1) ^ roundK P ≤ (5 * 2 ^ rParam n T Q σ) ^ roundK P :=
    Nat.pow_le_pow_left (L_lt n T Q σ) _
  have h4 : ((5 * 2 ^ rParam n T Q σ) ^ roundK P : ℕ) =
      5 ^ roundK P * 2 ^ (roundK P * rParam n T Q σ) := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm (roundK P)]
  have h5 : roundA P * 5 ^ roundK P < 2 ^ roundC P := Nat.lt_size_self _
  calc P.eval (LOf n T Q σ) ≤ roundA P * (LOf n T Q σ + 1) ^ roundK P := h1.trans h2
    _ ≤ roundA P * (5 ^ roundK P * 2 ^ (roundK P * rParam n T Q σ)) := by
        rw [← h4]; exact Nat.mul_le_mul_left _ h3
    _ = roundA P * 5 ^ roundK P * 2 ^ (roundK P * rParam n T Q σ) := by ring
    _ ≤ 2 ^ roundC P * 2 ^ (roundK P * rParam n T Q σ) := Nat.mul_le_mul_right _ h5.le
    _ = roundUp P n T Q σ := by rw [roundUp, pow_add, Nat.mul_comm]

theorem two_pow_rParam_le (n T Q σ : ℕ) :
    2 ^ rParam n T Q σ ≤ (2 * LOf n T Q σ + 1) ^ 4 := by
  have e1 : (2 : ℕ) ^ rParam n T Q σ = 2 ^ Nat.size (Nat.size n) * 2 ^ Nat.size (Nat.size T) *
      2 ^ Nat.size Q * 2 ^ Nat.size σ := by
    unfold rParam; rw [pow_add, pow_add, pow_add]
  have b1 : (2 : ℕ) ^ Nat.size (Nat.size n) ≤ 2 * LOf n T Q σ + 1 := by
    refine le_trans (two_pow_size_le _) ?_
    have : Nat.size n ≤ LOf n T Q σ := by unfold LOf; omega
    omega
  have b2 : (2 : ℕ) ^ Nat.size (Nat.size T) ≤ 2 * LOf n T Q σ + 1 := by
    refine le_trans (two_pow_size_le _) ?_
    have : Nat.size T ≤ LOf n T Q σ := by unfold LOf; omega
    omega
  have b3 : (2 : ℕ) ^ Nat.size Q ≤ 2 * LOf n T Q σ + 1 := by
    refine le_trans (two_pow_size_le _) ?_
    have : Q ≤ LOf n T Q σ := by unfold LOf; omega
    omega
  have b4 : (2 : ℕ) ^ Nat.size σ ≤ 2 * LOf n T Q σ + 1 := by
    refine le_trans (two_pow_size_le _) ?_
    have : σ ≤ LOf n T Q σ := by unfold LOf; omega
    omega
  rw [e1, show ((2 * LOf n T Q σ + 1) ^ 4 : ℕ) = (2 * LOf n T Q σ + 1) * (2 * LOf n T Q σ + 1) *
      (2 * LOf n T Q σ + 1) * (2 * LOf n T Q σ + 1) by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b1 b2) b3) b4

/-- The polynomial the rounded bound stays inside. -/
noncomputable def roundPoly (P : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C (2 ^ roundC P) *
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) ^ (4 * roundK P)

/-- **The rounded bound is still polynomial.** -/
theorem roundUp_le (P : Polynomial ℕ) (n T Q σ : ℕ) :
    roundUp P n T Q σ ≤ (roundPoly P).eval (LOf n T Q σ) := by
  have h2 : (2 : ℕ) ^ (roundK P * rParam n T Q σ) = (2 ^ rParam n T Q σ) ^ roundK P := by
    rw [← pow_mul, Nat.mul_comm]
  have h3 : ((2 ^ rParam n T Q σ) ^ roundK P : ℕ) ≤ ((2 * LOf n T Q σ + 1) ^ 4) ^ roundK P :=
    Nat.pow_le_pow_left (two_pow_rParam_le n T Q σ) _
  have h4 : (((2 * LOf n T Q σ + 1) ^ 4) ^ roundK P : ℕ) =
      (2 * LOf n T Q σ + 1) ^ (4 * roundK P) := by rw [← pow_mul]
  have heval : (roundPoly P).eval (LOf n T Q σ) =
      2 ^ roundC P * (2 * LOf n T Q σ + 1) ^ (4 * roundK P) := by
    rw [roundPoly]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X]
  rw [heval, roundUp, pow_add, Nat.mul_comm (2 ^ (roundK P * rParam n T Q σ))]
  exact Nat.mul_le_mul_left _ (by rw [h2, ← h4]; exact h3)

/-! ### The gate bound of the describer -/

/-- The time bound of the describer at a linear majorant of the size of its input. -/
noncomputable def gatePoly : Polynomial ℕ :=
  describeSize.comp (Polynomial.C 21 * Polynomial.X + Polynomial.C 10)

/-- The gate bound `s(n, T, Q, σ)`, rounded up to a power of two. -/
noncomputable def sParam (n T Q σ : ℕ) : ℕ := roundUp gatePoly n T Q σ

theorem sParam_le (n T Q σ : ℕ) :
    sParam n T Q σ ≤ (roundPoly gatePoly).eval (LOf n T Q σ) := roundUp_le gatePoly n T Q σ

/-- **The describer has at most `s` gates** (item 3). -/
theorem describeCirc_size_le (D : Prog) (n T Q σ : ℕ) (x y : BitStr)
    (hV : Valid D n T Q σ x y) :
    (describeCirc ((D, n, T, Q, σ), x, y)).size ≤ sParam n T Q σ := by
  have h1 : (describeCirc ((D, n, T, Q, σ), x, y)).size ≤
      describeSize.eval (esize (toPInp ((D, n, T, Q, σ), x, y))) := by
    rw [describeCirc, comp_apply]
    exact describe_size_le _
  have h2 := polynomial_eval_mono describeSize (esize_toPInp_le D n T Q σ x y hV)
  have h3 : describeSize.eval (21 * LOf n T Q σ + 10) = gatePoly.eval (LOf n T Q σ) := by
    rw [gatePoly, Polynomial.eval_comp]
    simp
  exact ((h1.trans h2).trans (le_of_eq h3)).trans (le_roundUp gatePoly n T Q σ)

/-! ## The parameters as programs (item 5) -/

/-- `Nat.size`. -/
noncomputable def sizeN : PolyTimeFun ℕ ℕ := ap₁ unaryToBin sizeU

@[simp] theorem sizeN_apply (k : ℕ) : sizeN k = Nat.size k := by
  rw [sizeN, ap₁_apply, unaryToBin_apply, length_sizeU]

/-- `rParam`, in unary. -/
noncomputable def rProg : PolyTimeFun (ℕ × ℕ × ℕ × ℕ) Unary :=
  ap₂ addU (ap₂ addU (ap₂ addU (ap₁ sizeU (ap₁ sizeN fst)) (ap₁ sizeU (ap₁ sizeN (ap₁ fst snd))))
    (ap₁ sizeU (ap₁ fst (ap₁ snd snd)))) (ap₁ sizeU (ap₁ snd (ap₁ snd snd)))

@[simp] theorem length_rProg (p : ℕ × ℕ × ℕ × ℕ) :
    (rProg p).length = rParam p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  simp [rProg, rParam]
  omega

/-- **A rounded bound, as a program**: a power of two whose exponent is unary, so no
arithmetic on numbers is needed. -/
noncomputable def roundUpProg (P : Polynomial ℕ) : PolyTimeFun (ℕ × ℕ × ℕ × ℕ) ℕ :=
  ap₁ pow2P (ap₂ addU (ap₁ (nsmulU (roundK P)) rProg) (const (unary (roundC P))))

theorem roundUpProg_apply (P : Polynomial ℕ) (p : ℕ × ℕ × ℕ × ℕ) :
    roundUpProg P p = roundUp P p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  rw [roundUpProg, ap₁_apply, pow2P_apply, ap₂_apply, length_addU, ap₁_apply, length_nsmulU,
    length_rProg, const_apply, length_unary, roundUp]

/-- `sParam`, as a program. -/
noncomputable def sProg : PolyTimeFun (ℕ × ℕ × ℕ × ℕ) ℕ := roundUpProg gatePoly

theorem sProg_apply (p : ℕ × ℕ × ℕ × ℕ) : sProg p = sParam p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  roundUpProg_apply gatePoly p

end MIPRE.TM.CookLevin.Desc

namespace MIPRE.SAT

open Cost TM.CookLevin.Desc

/-- **The succinct Cook–Levin theorem** (blueprint `thm:succinct-sat`; the paper's
`prop:standard-succinct-sat`): the structure is inhabited. -/
noncomputable def succinctCookLevin : SuccinctCookLevin where
  m := mParam
  s := sParam
  describe := describeCirc
  mProg := describeM
  mProg_eq T σ := by rw [describeM_apply]; rfl
  sProg := sProg
  sProg_eq n T Q σ := sProg_apply (n, T, Q, σ)
  m_le := ⟨431 + Qb + Gb Gc + 75, mParam_le⟩
  four_mul_le T σ := four_T_le_m T σ
  s_le := ⟨roundPoly gatePoly, fun n T Q σ => sParam_le n T Q σ⟩
  inputs_eq D n T Q σ x y := by
    rw [describeCirc_apply]
    exact descCirc_inputs _ _ _ _ _ _
  wellFormed inp := by
    obtain ⟨⟨D, n, T, Q, σ⟩, x, y⟩ := inp
    rw [describeCirc_apply]
    exact descCirc_wellFormed _ _ _ _ _ _
  size_le D n T Q σ x y hV := describeCirc_size_le D n T Q σ x y hV
  accepts_iff 𝒟 n T Q σ x y hV a b := by
    rw [describeCirc_apply]
    exact extendsAnswers_iff 𝒟 n T x y (eOf T σ) (T_le_Sof T σ)
      (fixedLen_of_valid 𝒟.prog n T Q σ x y hV) (T_add_three_lt T σ)
      (fun ap bp hap hbp => runBound_le_two_pow 𝒟.prog n T Q σ x y ap bp hV hap hbp)
      (four_T_le_m T σ) a b

end MIPRE.SAT

end


