-- Prove2me | Definitions.hex_fc.hex_38.Def_CoupledMinMaxHardness_RedCodec2
-- name    : CoupledMinMaxHardness_RedCodec2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T03:53:04.191042+00:00
-- url     : https://prove2.me/theorems/fc38bb3f-435c-5de2-93f8-7aa54a47c0cc
-- title:
--   Instance parsers and printers for min-max hardness codes
-- statement:
--   Parsers and printers of the instance codes of *Improved Hardness Results for Min-Max Optimization with Coupled Constraints* (part 2 of the codec library).
--
--   An instance of LocalMinMax or GDAFixedPoint consists of a dimension $d$, two algebraic circuits (computing $f$ and its gradient), two lists of constraint pieces $(B, b_1, b_2, c)$ with $B\in\mathbb{Q}^{d\times d}$, $b_1,b_2\in\mathbb{Q}^d$, $c\in\mathbb{Q}$, and finitely many rational parameters; a QuasiVI instance consists of two dimensions, three circuits and four rational parameters; a LinearVI instance is $(d, D, c)$ with $D\in\mathbb{Q}^{d\times d}$, $c\in\mathbb{Q}^d$. This library describes all of these by plain list-level data (gates as tuples $(\mathrm{tag},q,a,b)$, matrices as lists of rows) and provides:
--
--   1. **Parsers** reading a gate, a circuit, a constraint piece, a list of pieces, the common min-max data, and complete LocalMinMax, GDAFixedPoint and QuasiVI instances from the start of a bit string, with correctness lemmas $\mathrm{parse}(\mathrm{enc}(I)\,\|\,r) = \mathrm{data}(I)$.
--   2. **Printers** writing the code of an instance (and of LinearVI instances and pair answers $(x,y)$) from its list-level data, with the identity $\mathrm{enc}(I) = \mathrm{print}(\mathrm{data}(I))$.
--   3. **Polynomial-time certificates** for all parsers and printers in the multi-tape Turing machine model.
--
--   They serve to build polynomial-time maps between encoded instances and answers in reductions between these search problems.
--
--   **Formalization Note** Polynomial time is complexitylib's `ComputableInPolyTime`; rationals are carried in `Encoding.encRat` of the Background library. This file extends the definition `CoupledMinMaxHardness_RedCodec`.
-- source:
--   Bernasconi, Castiglioni, Celli, Farina, Improved Hardness Results for Min-Max Optimization with Coupled Constraints, arXiv:2411.03248v3, Problems 1-3 (pp. 10-11) and Appendix A (p. 24)

import Definitions.hex_ff.hex_41.Def_CoupledMinMaxHardness_RedCodec

/-!
# Instance parsers and printers for the CoupledMinMaxHardness codes (part 2)

List-level parsers of gates, circuits, constraint pieces and of the LocalMinMax, GDAFixedPoint and
QuasiVI instance codes, with correctness lemmas and polynomial-time certificates, and list-level
printers of the instance codes.
-/

set_option autoImplicit false

namespace CoupledMinMaxHardness.Codec
open Turing.MultiTapeTM

attribute [local irreducible] natV natR intR ratV ratR listC vecP rowsP

/-! ### Generic list parsing up to a map -/

theorem parseN_spec_map {β γ : Type} (val : List Bool → γ) (rest : List Bool → List Bool)
    (enc : β → List Bool) (φ : β → γ)
    (hval : ∀ b r, val (enc b ++ r) = φ b) (hrest : ∀ b r, rest (enc b ++ r) = r)
    (xs : List β) (acc : List γ) (r : List Bool) :
    (LinearChoresCLS.Codec.pstep val rest)^[xs.length] (acc, xs.flatMap enc ++ r) =
      (acc ++ xs.map φ, r) := by
  induction xs generalizing acc with
  | nil => simp
  | cons b xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    simp only [List.flatMap_cons, List.append_assoc, LinearChoresCLS.Codec.pstep, hval, hrest]
    rw [ih]; simp

theorem listC_spec_map {β γ : Type} (val : List Bool → γ) (rest : List Bool → List Bool)
    (enc : β → List Bool) (φ : β → γ) (hne : ∀ b, enc b ≠ [])
    (hval : ∀ b r, val (enc b ++ r) = φ b) (hrest : ∀ b r, rest (enc b ++ r) = r)
    (xs : List β) (r : List Bool) :
    listC val rest (encList enc xs ++ r) = (xs.map φ, r) := by
  unfold listC
  simp only [encList, List.append_assoc, natR_spec, natV_spec]
  have hlen : xs.length ≤ (xs.flatMap enc ++ r).length := by
    rw [List.length_append]; have := length_le_sum enc hne xs; omega
  rw [min_eq_right hlen]
  unfold LinearChoresCLS.Codec.parseN
  rw [parseN_spec_map val rest enc φ hval hrest xs [] r]; simp

/-! ### Gates -/

/-- Parse a gate into its tuple. -/
def gateTV (w : List Bool) : GateT :=
  if natV w = 0 then (0, 0, natV (natR w), 0)
  else if natV w = 1 then (1, ratV (natR w), 0, 0)
  else if natV w = 2 then (2, 0, natV (natR w), natV (natR (natR w)))
  else if natV w = 3 then (3, 0, natV (natR w), natV (natR (natR w)))
  else if natV w = 4 then (4, 0, natV (natR w), natV (natR (natR w)))
  else (5, ratV (natR w), natV (ratR (natR w)), 0)

/-- What follows a gate code. -/
def gateTR (w : List Bool) : List Bool :=
  if natV w = 0 then natR (natR w)
  else if natV w = 1 then ratR (natR w)
  else if natV w = 2 then natR (natR (natR w))
  else if natV w = 3 then natR (natR (natR w))
  else if natV w = 4 then natR (natR (natR w))
  else natR (ratR (natR w))

theorem gateTV_spec (g : Gate) (r : List Bool) : gateTV (encGate g ++ r) = toT g := by
  cases g <;> simp [gateTV, encGate, toT, List.append_assoc, natV_spec, natR_spec, ratV_spec,
    ratR_spec]

theorem gateTR_spec (g : Gate) (r : List Bool) : gateTR (encGate g ++ r) = r := by
  cases g <;> simp [gateTR, encGate, List.append_assoc, natV_spec, natR_spec, ratR_spec]

theorem gateTR_le (w : List Bool) : (gateTR w).length ≤ w.length := by
  have a := natR_le w
  have b := natR_le (natR w)
  have c := natR_le (natR (natR w))
  have e := ratR_le (natR w)
  have f := natR_le (ratR (natR w))
  unfold gateTR
  split_ifs <;> omega

theorem gateTV_tidy : ComputableTidilyInPolyTime gateTV encBits gateE := by
  unfold gateTV gateE
  have hc : ∀ k : ℕ, ComputableTidilyInPolyTime (fun w : List Bool => decide (natV w = k))
      encBits encBool :=
    fun k => ComputableTidilyInPolyTime.decide_eq' natV_tidy (ComputableTidilyInPolyTime.const k)
  have hA : ComputableTidilyInPolyTime (fun w => natV (natR w)) encBits
      Turing.MultiTapeTM.encNat := natV_tidy.comp natR_tidy
  have hB : ComputableTidilyInPolyTime (fun w => natV (natR (natR w))) encBits
      Turing.MultiTapeTM.encNat := natV_tidy.comp (natR_tidy.comp natR_tidy)
  have hQ : ComputableTidilyInPolyTime (fun w => ratV (natR w)) encBits Encoding.encRat :=
    ratV_poly.tidy.comp natR_tidy
  have hS : ComputableTidilyInPolyTime (fun w => natV (ratR (natR w))) encBits
      Turing.MultiTapeTM.encNat := natV_tidy.comp (ratR_tidy.comp natR_tidy)
  have K : ∀ {δ : Type} {e : δ ↪ List Bool} (x : δ),
      ComputableTidilyInPolyTime (fun _ : List Bool => x) encBits e :=
    fun x => ComputableTidilyInPolyTime.const x
  exact ComputableTidilyInPolyTime.ite_decide (hc 0)
    ((K 0).prod ((K 0).prod (hA.prod (K 0))))
    (ComputableTidilyInPolyTime.ite_decide (hc 1)
      ((K 1).prod (hQ.prod ((K 0).prod (K 0))))
      (ComputableTidilyInPolyTime.ite_decide (hc 2)
        ((K 2).prod ((K 0).prod (hA.prod hB)))
        (ComputableTidilyInPolyTime.ite_decide (hc 3)
          ((K 3).prod ((K 0).prod (hA.prod hB)))
          (ComputableTidilyInPolyTime.ite_decide (hc 4)
            ((K 4).prod ((K 0).prod (hA.prod hB)))
            ((K 5).prod (hQ.prod (hS.prod (K 0))))))))

theorem gateTR_tidy : ComputableTidilyInPolyTime gateTR encBits encBits := by
  unfold gateTR
  have hc : ∀ k : ℕ, ComputableTidilyInPolyTime (fun w : List Bool => decide (natV w = k))
      encBits encBool :=
    fun k => ComputableTidilyInPolyTime.decide_eq' natV_tidy (ComputableTidilyInPolyTime.const k)
  have h2 := natR_tidy.comp natR_tidy
  have h3 := natR_tidy.comp (natR_tidy.comp natR_tidy)
  have h1 := ratR_tidy.comp natR_tidy
  have h5 := natR_tidy.comp (ratR_tidy.comp natR_tidy)
  exact ComputableTidilyInPolyTime.ite_decide (hc 0) h2
    (ComputableTidilyInPolyTime.ite_decide (hc 1) h1
      (ComputableTidilyInPolyTime.ite_decide (hc 2) h3
        (ComputableTidilyInPolyTime.ite_decide (hc 3) h3
          (ComputableTidilyInPolyTime.ite_decide (hc 4) h3 h5))))

attribute [local irreducible] gateTV gateTR

/-! ### Circuits -/

/-- Parse a circuit (gate tuples and outputs) and return what follows. -/
def circP (w : List Bool) : CircL × List Bool :=
  (((listC gateTV gateTR w).1, (listC natV natR (listC gateTV gateTR w).2).1),
    (listC natV natR (listC gateTV gateTR w).2).2)

theorem circP_spec (C : ACircuit) (r : List Bool) : circP (encCircuit C ++ r) = (circL C, r) := by
  obtain ⟨g, o⟩ := C
  have h1 := listC_spec_map gateTV gateTR encGate toT encGate_ne gateTV_spec gateTR_spec g
    (encList encNat o ++ r)
  have h2 := listC_spec natV natR encNat encNat_ne natV_spec natR_spec o r
  simp only [circP, encCircuit, List.append_assoc, h1, h2, circL]

theorem circP_le (w : List Bool) : (circP w).2.length ≤ w.length := by
  unfold circP
  exact (listC_le natV natR natR_le _).trans (listC_le gateTV gateTR gateTR_le w)

theorem circP_tidy : ComputableTidilyInPolyTime circP encBits (encPair circE encBits) := by
  unfold circP circE
  have hg := listC_tidy gateTV gateTR gateTV_tidy gateTR_tidy gateTR_le
  have ho := listC_tidy (encB := Turing.MultiTapeTM.encNat) natV natR natV_tidy natR_tidy natR_le
  exact (hg.fst'.prod (ho.fst'.comp hg.snd')).prod (ho.snd'.comp hg.snd')

attribute [local irreducible] circP

/-! ### Pieces -/

/-- Parse a constraint piece and return what follows. -/
def pieceP (w : List Bool) : PieceL × List Bool :=
  (((rowsP w).1, (vecP (rowsP w).2).1, (vecP (vecP (rowsP w).2).2).1,
    ratV (vecP (vecP (rowsP w).2).2).2), ratR (vecP (vecP (rowsP w).2).2).2)

theorem pieceP_spec {d : ℕ} (h : RPiece d) (r : List Bool) :
    pieceP (encPiece h ++ r) = (pieceL h, r) := by
  simp only [pieceP, encPiece_eq, encPieceL, List.append_assoc, rowsP_spec, vecP_spec,
    ratV_spec, ratR_spec]

theorem pieceP_le (w : List Bool) : (pieceP w).2.length ≤ w.length := by
  unfold pieceP
  exact (ratR_le _).trans ((vecP_le _).trans ((vecP_le _).trans (rowsP_le w)))

theorem pieceP_tidy : ComputableTidilyInPolyTime pieceP encBits (encPair pieceE encBits) := by
  unfold pieceP pieceE
  have w1 := rowsP_tidy.snd'
  have w2 := vecP_tidy.snd'.comp w1
  have w3 := vecP_tidy.snd'.comp w2
  exact (rowsP_tidy.fst'.prod ((vecP_tidy.fst'.comp w1).prod ((vecP_tidy.fst'.comp w2).prod
    (ratV_poly.tidy.comp w3)))).prod (ratR_tidy.comp w3)

attribute [local irreducible] pieceP

theorem encPiece_ne {d : ℕ} (h : RPiece d) : encPiece h ≠ [] := by
  simp [encPiece, encMat, encList, encNat]

/-- Parse a list of constraint pieces. -/
def piecesP : List Bool → List PieceL × List Bool :=
  listC (fun w => (pieceP w).1) (fun w => (pieceP w).2)

theorem piecesP_spec {d : ℕ} (l : List (RPiece d)) (r : List Bool) :
    piecesP (encList encPiece l ++ r) = (l.map pieceL, r) :=
  listC_spec_map _ _ encPiece pieceL encPiece_ne (fun h r => by simp [pieceP_spec])
    (fun h r => by simp [pieceP_spec]) l r

theorem piecesP_le (w : List Bool) : (piecesP w).2.length ≤ w.length := listC_le _ _ pieceP_le w

theorem piecesP_tidy :
    ComputableTidilyInPolyTime piecesP encBits (encPair (Turing.MultiTapeTM.encList pieceE) encBits) :=
  listC_tidy _ _ pieceP_tidy.fst' pieceP_tidy.snd' pieceP_le

attribute [local irreducible] piecesP

/-! ### Common min-max data -/

/-- List-level common min-max data: `d`, circuits `f` and `grad`, pieces of `g1` and `g2`. -/
abbrev MMCoreL := ℕ × CircL × CircL × List PieceL × List PieceL

/-- Encoding of list-level common data. -/
def mmcoreE : MMCoreL ↪ List Bool :=
  encPair Turing.MultiTapeTM.encNat (encPair circE (encPair circE
    (encPair (Turing.MultiTapeTM.encList pieceE) (Turing.MultiTapeTM.encList pieceE))))

/-- The list-level form of the common data. -/
def mmcoreL (I : MMCore) : MMCoreL :=
  (I.d, circL I.f, circL I.grad, I.g1.map pieceL, I.g2.map pieceL)

/-- Code of list-level common data. -/
def encMMCoreL (m : MMCoreL) : List Bool :=
  encNat m.1 ++ encCircuitL m.2.1 ++ encCircuitL m.2.2.1 ++ encList encPieceL m.2.2.2.1 ++
    encList encPieceL m.2.2.2.2

theorem mmcore_enc_eq (I : MMCore) : I.enc = encMMCoreL (mmcoreL I) := by
  simp only [MMCore.enc, encMMCoreL, mmcoreL, encCircuit_eq, encList_piece_eq]

theorem encMMCoreL_tidy : ComputableTidilyInPolyTime encMMCoreL mmcoreE encBits := by
  unfold encMMCoreL mmcoreE
  have p1 := ComputableTidilyInPolyTime.snd (β₁ := ℕ) Turing.MultiTapeTM.encNat
    (encPair circE (encPair circE
      (encPair (Turing.MultiTapeTM.encList pieceE) (Turing.MultiTapeTM.encList pieceE))))
  have p2 := (ComputableTidilyInPolyTime.snd _ _).comp p1
  have p3 := (ComputableTidilyInPolyTime.snd _ _).comp p2
  exact ComputableTidilyInPolyTime.bitsAppend (ComputableTidilyInPolyTime.bitsAppend
    (ComputableTidilyInPolyTime.bitsAppend (ComputableTidilyInPolyTime.bitsAppend
      (encNat_tidy.comp (ComputableTidilyInPolyTime.fst _ _))
      (encCircuitL_tidy.comp ((ComputableTidilyInPolyTime.fst _ _).comp p1)))
      (encCircuitL_tidy.comp ((ComputableTidilyInPolyTime.fst _ _).comp p2)))
      ((encList_tidy encPieceL_tidy).comp ((ComputableTidilyInPolyTime.fst _ _).comp p3)))
    ((encList_tidy encPieceL_tidy).comp ((ComputableTidilyInPolyTime.snd _ _).comp p3))

theorem encMMCoreL_poly : ComputableInPolyTime encMMCoreL mmcoreE encBits := .of_tidy encMMCoreL_tidy

/-- Parse common min-max data and return what follows. -/
def mmcoreP (w : List Bool) : MMCoreL × List Bool :=
  ((natV w, (circP (natR w)).1, (circP (circP (natR w)).2).1,
      (piecesP (circP (circP (natR w)).2).2).1,
      (piecesP (piecesP (circP (circP (natR w)).2).2).2).1),
    (piecesP (piecesP (circP (circP (natR w)).2).2).2).2)

theorem mmcoreP_spec (I : MMCore) (r : List Bool) : mmcoreP (I.enc ++ r) = (mmcoreL I, r) := by
  simp only [mmcoreP, MMCore.enc, List.append_assoc, natV_spec, natR_spec, circP_spec,
    piecesP_spec, mmcoreL]

theorem mmcoreP_le (w : List Bool) : (mmcoreP w).2.length ≤ w.length := by
  unfold mmcoreP
  have h1 := natR_le w
  have h2 := circP_le (natR w)
  have h3 := circP_le (circP (natR w)).2
  have h4 := piecesP_le (circP (circP (natR w)).2).2
  have h5 := piecesP_le (piecesP (circP (circP (natR w)).2).2).2
  dsimp only
  omega

theorem mmcoreP_tidy : ComputableTidilyInPolyTime mmcoreP encBits (encPair mmcoreE encBits) := by
  unfold mmcoreP mmcoreE
  have w1 := natR_tidy
  have w2 := circP_tidy.snd'.comp w1
  have w3 := circP_tidy.snd'.comp w2
  have w4 := piecesP_tidy.snd'.comp w3
  exact (natV_tidy.prod ((circP_tidy.fst'.comp w1).prod ((circP_tidy.fst'.comp w2).prod
    ((piecesP_tidy.fst'.comp w3).prod (piecesP_tidy.fst'.comp w4))))).prod
    (piecesP_tidy.snd'.comp w4)

attribute [local irreducible] mmcoreP

/-! ### LocalMinMax and GDAFixedPoint instances -/

/-- List-level GDAFixedPoint instance: common data and `α, L, G, ν`. -/
abbrev GDAL := MMCoreL × ℚ × ℚ × ℚ × ℚ

/-- Encoding of list-level GDA instances. -/
def gdaE : GDAL ↪ List Bool :=
  encPair mmcoreE (encPair Encoding.encRat (encPair Encoding.encRat
    (encPair Encoding.encRat Encoding.encRat)))

/-- The list-level form of a GDA instance. -/
def gdaL (I : GDAInst) : GDAL := (mmcoreL I.toMMCore, I.α, I.L, I.G, I.ν)

/-- Code of a list-level GDA instance. -/
def encGDAL (m : GDAL) : List Bool :=
  encMMCoreL m.1 ++ encRat m.2.1 ++ encRat m.2.2.1 ++ encRat m.2.2.2.1 ++ encRat m.2.2.2.2

theorem gda_enc_eq (I : GDAInst) : I.enc = encGDAL (gdaL I) := by
  simp only [GDAInst.enc, encGDAL, gdaL, mmcore_enc_eq]

theorem encGDAL_tidy : ComputableTidilyInPolyTime encGDAL gdaE encBits := by
  unfold encGDAL gdaE
  have p1 := ComputableTidilyInPolyTime.snd (β₁ := MMCoreL) mmcoreE (encPair Encoding.encRat
    (encPair Encoding.encRat (encPair Encoding.encRat Encoding.encRat)))
  have p2 := (ComputableTidilyInPolyTime.snd _ _).comp p1
  have p3 := (ComputableTidilyInPolyTime.snd _ _).comp p2
  exact ComputableTidilyInPolyTime.bitsAppend (ComputableTidilyInPolyTime.bitsAppend
    (ComputableTidilyInPolyTime.bitsAppend (ComputableTidilyInPolyTime.bitsAppend
      (encMMCoreL_tidy.comp (ComputableTidilyInPolyTime.fst _ _))
      (encRat_tidy.comp ((ComputableTidilyInPolyTime.fst _ _).comp p1)))
      (encRat_tidy.comp ((ComputableTidilyInPolyTime.fst _ _).comp p2)))
      (encRat_tidy.comp ((ComputableTidilyInPolyTime.fst _ _).comp p3)))
    (encRat_tidy.comp ((ComputableTidilyInPolyTime.snd _ _).comp p3))

theorem encGDAL_poly : ComputableInPolyTime encGDAL gdaE encBits := .of_tidy encGDAL_tidy

/-- Parse a GDA instance. -/
def gdaP (w : List Bool) : GDAL :=
  ((mmcoreP w).1, ratV (mmcoreP w).2, ratV (ratR (mmcoreP w).2),
    ratV (ratR (ratR (mmcoreP w).2)), ratV (ratR (ratR (ratR (mmcoreP w).2))))

theorem gdaP_spec (I : GDAInst) (r : List Bool) : gdaP (I.enc ++ r) = gdaL I := by
  simp only [gdaP, GDAInst.enc, List.append_assoc, mmcoreP_spec, ratV_spec, ratR_spec, gdaL]

theorem gdaP_tidy : ComputableTidilyInPolyTime gdaP encBits gdaE := by
  unfold gdaP gdaE
  have w1 := mmcoreP_tidy.snd'
  have w2 := ratR_tidy.comp w1
  have w3 := ratR_tidy.comp w2
  have w4 := ratR_tidy.comp w3
  have hr := ratV_poly.tidy
  exact mmcoreP_tidy.fst'.prod ((hr.comp w1).prod ((hr.comp w2).prod ((hr.comp w3).prod
    (hr.comp w4))))

theorem gdaP_poly : ComputableInPolyTime gdaP encBits gdaE := .of_tidy gdaP_tidy

/-- List-level LocalMinMax instance: common data and `ε, δ, L, G, ν`. -/
abbrev LMML := MMCoreL × ℚ × ℚ × ℚ × ℚ × ℚ

/-- Encoding of list-level LocalMinMax instances. -/
def lmmE : LMML ↪ List Bool :=
  encPair mmcoreE (encPair Encoding.encRat (encPair Encoding.encRat
    (encPair Encoding.encRat (encPair Encoding.encRat Encoding.encRat))))

/-- The list-level form of a LocalMinMax instance. -/
def lmmL (I : LMMInst) : LMML := (mmcoreL I.toMMCore, I.ε, I.δ, I.L, I.G, I.ν)

/-- Code of a list-level LocalMinMax instance. -/
def encLMML (m : LMML) : List Bool :=
  encMMCoreL m.1 ++ encRat m.2.1 ++ encRat m.2.2.1 ++ encRat m.2.2.2.1 ++ encRat m.2.2.2.2.1 ++
    encRat m.2.2.2.2.2

theorem lmm_enc_eq (I : LMMInst) : I.enc = encLMML (lmmL I) := by
  simp only [LMMInst.enc, encLMML, lmmL, mmcore_enc_eq]

theorem encLMML_tidy : ComputableTidilyInPolyTime encLMML lmmE encBits := by
  unfold encLMML lmmE
  have p1 := ComputableTidilyInPolyTime.snd (β₁ := MMCoreL) mmcoreE (encPair Encoding.encRat
    (encPair Encoding.encRat (encPair Encoding.encRat (encPair Encoding.encRat Encoding.encRat))))
  have p2 := (ComputableTidilyInPolyTime.snd _ _).comp p1
  have p3 := (ComputableTidilyInPolyTime.snd _ _).comp p2
  have p4 := (ComputableTidilyInPolyTime.snd _ _).comp p3
  exact ComputableTidilyInPolyTime.bitsAppend (ComputableTidilyInPolyTime.bitsAppend
    (ComputableTidilyInPolyTime.bitsAppend (ComputableTidilyInPolyTime.bitsAppend
      (ComputableTidilyInPolyTime.bitsAppend
      (encMMCoreL_tidy.comp (ComputableTidilyInPolyTime.fst _ _))
      (encRat_tidy.comp ((ComputableTidilyInPolyTime.fst _ _).comp p1)))
      (encRat_tidy.comp ((ComputableTidilyInPolyTime.fst _ _).comp p2)))
      (encRat_tidy.comp ((ComputableTidilyInPolyTime.fst _ _).comp p3)))
      (encRat_tidy.comp ((ComputableTidilyInPolyTime.fst _ _).comp p4)))
    (encRat_tidy.comp ((ComputableTidilyInPolyTime.snd _ _).comp p4))

theorem encLMML_poly : ComputableInPolyTime encLMML lmmE encBits := .of_tidy encLMML_tidy

/-- Parse a LocalMinMax instance. -/
def lmmP (w : List Bool) : LMML :=
  ((mmcoreP w).1, ratV (mmcoreP w).2, ratV (ratR (mmcoreP w).2),
    ratV (ratR (ratR (mmcoreP w).2)), ratV (ratR (ratR (ratR (mmcoreP w).2))),
    ratV (ratR (ratR (ratR (ratR (mmcoreP w).2)))))

theorem lmmP_spec (I : LMMInst) (r : List Bool) : lmmP (I.enc ++ r) = lmmL I := by
  simp only [lmmP, LMMInst.enc, List.append_assoc, mmcoreP_spec, ratV_spec, ratR_spec, lmmL]

theorem lmmP_tidy : ComputableTidilyInPolyTime lmmP encBits lmmE := by
  unfold lmmP lmmE
  have w1 := mmcoreP_tidy.snd'
  have w2 := ratR_tidy.comp w1
  have w3 := ratR_tidy.comp w2
  have w4 := ratR_tidy.comp w3
  have w5 := ratR_tidy.comp w4
  have hr := ratV_poly.tidy
  exact mmcoreP_tidy.fst'.prod ((hr.comp w1).prod ((hr.comp w2).prod ((hr.comp w3).prod
    ((hr.comp w4).prod (hr.comp w5)))))

theorem lmmP_poly : ComputableInPolyTime lmmP encBits lmmE := .of_tidy lmmP_tidy

/-! ### QuasiVI instances -/

/-- List-level QuasiVI instance: `d, n`, circuits `F, A, b`, and `G, L, ε, ν`. -/
abbrev QVIL := ℕ × ℕ × CircL × CircL × CircL × ℚ × ℚ × ℚ × ℚ

/-- Encoding of list-level QuasiVI instances. -/
def qviE : QVIL ↪ List Bool :=
  encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair circE
    (encPair circE (encPair circE (encPair Encoding.encRat (encPair Encoding.encRat
      (encPair Encoding.encRat Encoding.encRat)))))))

/-- The list-level form of a QuasiVI instance. -/
def qviL (I : QVIInst) : QVIL :=
  (I.d, I.n, circL I.F, circL I.A, circL I.b, I.G, I.L, I.ε, I.ν)

/-- Code of a list-level QuasiVI instance. -/
def encQVIL (m : QVIL) : List Bool :=
  encNat m.1 ++ encNat m.2.1 ++ encCircuitL m.2.2.1 ++ encCircuitL m.2.2.2.1 ++
    encCircuitL m.2.2.2.2.1 ++ encRat m.2.2.2.2.2.1 ++ encRat m.2.2.2.2.2.2.1 ++
    encRat m.2.2.2.2.2.2.2.1 ++ encRat m.2.2.2.2.2.2.2.2

theorem qvi_enc_eq (I : QVIInst) : I.enc = encQVIL (qviL I) := by
  simp only [QVIInst.enc, encQVIL, qviL, encCircuit_eq]

theorem encQVIL_tidy : ComputableTidilyInPolyTime encQVIL qviE encBits := by
  unfold encQVIL qviE
  have p1 := ComputableTidilyInPolyTime.snd (β₁ := ℕ) Turing.MultiTapeTM.encNat
    (encPair Turing.MultiTapeTM.encNat (encPair circE
    (encPair circE (encPair circE (encPair Encoding.encRat (encPair Encoding.encRat
      (encPair Encoding.encRat Encoding.encRat)))))))
  have p2 := (ComputableTidilyInPolyTime.snd _ _).comp p1
  have p3 := (ComputableTidilyInPolyTime.snd _ _).comp p2
  have p4 := (ComputableTidilyInPolyTime.snd _ _).comp p3
  have p5 := (ComputableTidilyInPolyTime.snd _ _).comp p4
  have p6 := (ComputableTidilyInPolyTime.snd _ _).comp p5
  have p7 := (ComputableTidilyInPolyTime.snd _ _).comp p6
  exact ComputableTidilyInPolyTime.bitsAppend (ComputableTidilyInPolyTime.bitsAppend
    (ComputableTidilyInPolyTime.bitsAppend (ComputableTidilyInPolyTime.bitsAppend
    (ComputableTidilyInPolyTime.bitsAppend (ComputableTidilyInPolyTime.bitsAppend
    (ComputableTidilyInPolyTime.bitsAppend (ComputableTidilyInPolyTime.bitsAppend
      (encNat_tidy.comp (ComputableTidilyInPolyTime.fst _ _))
      (encNat_tidy.comp ((ComputableTidilyInPolyTime.fst _ _).comp p1)))
      (encCircuitL_tidy.comp ((ComputableTidilyInPolyTime.fst _ _).comp p2)))
      (encCircuitL_tidy.comp ((ComputableTidilyInPolyTime.fst _ _).comp p3)))
      (encCircuitL_tidy.comp ((ComputableTidilyInPolyTime.fst _ _).comp p4)))
      (encRat_tidy.comp ((ComputableTidilyInPolyTime.fst _ _).comp p5)))
      (encRat_tidy.comp ((ComputableTidilyInPolyTime.fst _ _).comp p6)))
      (encRat_tidy.comp ((ComputableTidilyInPolyTime.fst _ _).comp p7)))
    (encRat_tidy.comp ((ComputableTidilyInPolyTime.snd _ _).comp p7))

theorem encQVIL_poly : ComputableInPolyTime encQVIL qviE encBits := .of_tidy encQVIL_tidy

/-- Parse a QuasiVI instance. -/
def qviP (w : List Bool) : QVIL :=
  (natV w, natV (natR w), (circP (natR (natR w))).1, (circP (circP (natR (natR w))).2).1,
    (circP (circP (circP (natR (natR w))).2).2).1,
    ratV (circP (circP (circP (natR (natR w))).2).2).2,
    ratV (ratR (circP (circP (circP (natR (natR w))).2).2).2),
    ratV (ratR (ratR (circP (circP (circP (natR (natR w))).2).2).2)),
    ratV (ratR (ratR (ratR (circP (circP (circP (natR (natR w))).2).2).2))))

theorem qviP_spec (I : QVIInst) (r : List Bool) : qviP (I.enc ++ r) = qviL I := by
  simp only [qviP, QVIInst.enc, List.append_assoc, natV_spec, natR_spec, circP_spec, ratV_spec,
    ratR_spec, qviL]

theorem qviP_tidy : ComputableTidilyInPolyTime qviP encBits qviE := by
  unfold qviP qviE
  have w1 := natR_tidy.comp natR_tidy
  have w2 := circP_tidy.snd'.comp w1
  have w3 := circP_tidy.snd'.comp w2
  have w4 := circP_tidy.snd'.comp w3
  have w5 := ratR_tidy.comp w4
  have w6 := ratR_tidy.comp w5
  have w7 := ratR_tidy.comp w6
  have hr := ratV_poly.tidy
  exact natV_tidy.prod ((natV_tidy.comp natR_tidy).prod ((circP_tidy.fst'.comp w1).prod
    ((circP_tidy.fst'.comp w2).prod ((circP_tidy.fst'.comp w3).prod ((hr.comp w4).prod
      ((hr.comp w5).prod ((hr.comp w6).prod (hr.comp w7))))))))

theorem qviP_poly : ComputableInPolyTime qviP encBits qviE := .of_tidy qviP_tidy

/-! ### LinVI instances and pair answers -/

/-- Code of a list-level LinVI instance `(d, rows of D, c)`. -/
def encLinVIL (m : ℕ × List (List ℚ) × List ℚ) : List Bool :=
  encNat m.1 ++ encMatL m.2.1 ++ encVecL m.2.2

theorem linVI_enc_eq (I : LinVIInst) : I.enc = encLinVIL (I.d, rowsL I.D, List.ofFn I.c) := by
  simp only [LinVIInst.enc, encLinVIL, encMat_eq, encVec_eq]

theorem encLinVIL_tidy : ComputableTidilyInPolyTime encLinVIL
    (encPair Turing.MultiTapeTM.encNat (encPair
      (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Encoding.encRat))
      (Turing.MultiTapeTM.encList Encoding.encRat))) encBits := by
  unfold encLinVIL
  exact ComputableTidilyInPolyTime.bitsAppend (ComputableTidilyInPolyTime.bitsAppend
    (encNat_tidy.comp (ComputableTidilyInPolyTime.fst _ _))
    (encMatL_tidy.comp ((ComputableTidilyInPolyTime.fst _ _).comp
      (ComputableTidilyInPolyTime.snd _ _))))
    (encVecL_tidy.comp ((ComputableTidilyInPolyTime.snd _ _).comp
      (ComputableTidilyInPolyTime.snd _ _)))

theorem encLinVIL_poly : ComputableInPolyTime encLinVIL
    (encPair Turing.MultiTapeTM.encNat (encPair
      (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Encoding.encRat))
      (Turing.MultiTapeTM.encList Encoding.encRat))) encBits := .of_tidy encLinVIL_tidy

/-- The same printer with the dimension in unary (the output encoding of `parseLinVI`). -/
theorem encLinVIL_poly_unary : ComputableInPolyTime encLinVIL linVIE encBits := by
  unfold linVIE
  exact .of_tidy (encLinVIL_tidy.comp (ComputableTidilyInPolyTime.prod
    (ComputableTidilyInPolyTime.unary_to_binary.comp (ComputableTidilyInPolyTime.fst _ _))
    (ComputableTidilyInPolyTime.snd _ _)))

/-- Code of a pair answer given at list level (`encAnsPair (some _)`). -/
def ansPairL (p : List ℚ × List ℚ) : List Bool := true :: (encVecL p.1 ++ encVecL p.2)

theorem encAnsPair_some_eq {d : ℕ} (x y : Fin d → ℚ) :
    encAnsPair (some (x, y)) = ansPairL (List.ofFn x, List.ofFn y) := rfl

theorem ansPairL_poly : ComputableInPolyTime ansPairL
    (encPair (Turing.MultiTapeTM.encList Encoding.encRat)
      (Turing.MultiTapeTM.encList Encoding.encRat)) encBits := by
  unfold ansPairL
  exact .of_tidy (ComputableTidilyInPolyTime.bitsCons (ComputableTidilyInPolyTime.const true)
    (ComputableTidilyInPolyTime.bitsAppend (encVecL_tidy.comp (ComputableTidilyInPolyTime.fst _ _))
      (encVecL_tidy.comp (ComputableTidilyInPolyTime.snd _ _))))

theorem pairP_ansPairL (p : List ℚ × List ℚ) : pairP (ansPairL p).tail = p := by
  have h := vecP_spec p.2 []
  simp only [List.append_nil] at h
  simp [ansPairL, pairP, vecP_spec, h]

end CoupledMinMaxHardness.Codec


