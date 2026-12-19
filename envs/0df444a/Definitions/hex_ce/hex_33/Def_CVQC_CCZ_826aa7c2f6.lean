-- Prove2me | Definitions.hex_ce.hex_33.Def_CVQC_CCZ_826aa7c2f6
-- name    : CVQC_CCZ_826aa7c2f6
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T14:08:08.533404+00:00
-- url     : https://prove2.me/theorems/ce334893-db2c-5d01-9c68-c64879d1b5d6
-- title:
--   Triorthogonal Honest Transversal
-- statement:
--   - **Triorthogonal Honest Transversal.** Index the fourteen distinct triples across the three outer-code blocks.
--   - **Triorthogonal Honest Network.** A CNOT within one block changes exactly its binary word, and every other encoded block stays in its existing register coordinates.
--   - **Triorthogonal Honest Final H.** Actual addresses of the nine decoder Hadamards on prepared plus ancillas.
--   - **Triorthogonal Syndrome Word.** Concrete address chart for the 42 outer data, nine X-check, and 27 Z-check wires.
--
--   The corresponding formal source files are [Lem_QSampVerif_TriorthogonalHonestTransversal](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalHonestTransversal.lean), [Lem_QSampVerif_TriorthogonalHonestNetwork](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalHonestNetwork.lean), [Lem_QSampVerif_TriorthogonalHonestFinalH](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalHonestFinalH.lean), [Lem_QSampVerif_TriorthogonalSyndromeWord](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalSyndromeWord.lean), [Lem_QSampVerif_TriorthogonalHonestRetained](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalHonestRetained.lean), [Lem_QSampVerif_TriorthogonalNativeClifford](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalNativeClifford.lean), [Lem_QSampVerif_CCZNativeTreePlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeTreePlacement.lean), [Lem_QSampVerif_TriorthogonalNativePacketRows](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalNativePacketRows.lean), [Lem_QSampVerif_CCZNativeRosterRows](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeRosterRows.lean), [Lem_QSampVerif_CCZNativeRosterPlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeRosterPlacement.lean), [Lem_QSampVerif_CCZNativeRosterRetained](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeRosterRetained.lean), [Lem_QSampVerif_CCZNativeUsePacketRows](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeUsePacketRows.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalHonestTransversal.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_67.hex_73.Def_CVQC_QuantumCircuits_0e2eed3029
import Definitions.hex_35.hex_43.Def_CVQC_CCZ_825584ca9f
import Definitions.hex_31.hex_f6.Def_CVQC_CCZ_dbbb91a4df
import Definitions.hex_4c.hex_e9.Def_CVQC_QuantumCircuits_86b4a3e2d9
import Definitions.hex_52.hex_79.Def_CVQC_CCZ_ad479dd2fc
import Definitions.hex_35.hex_04.Def_CVQC_QuantumCircuits_624fbfab21
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110
import Definitions.hex_26.hex_4d.Def_CVQC_StatePreparation_20e234b2c0
import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6
import Definitions.hex_f6.hex_74.Def_CVQC_QuantumCircuits_f53b2eb1b3
import Definitions.hex_61.hex_a9.Def_CVQC_CCZ_7fe4c759c7


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TriorthogonalHonestTransversal


set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection
open scoped Matrix

/-- Index the fourteen distinct triples across the three outer-code blocks. -/
def transversalAddress (i : Fin 14) (r : Fin 3) : Fin 42 :=
  finProdFinEquiv (r,i)

private theorem cvqcPrivate1_transversalAddress_injective (i : Fin 14) : Function.Injective (transversalAddress i) := by
  intro a b e
  exact congrArg Prod.fst (finProdFinEquiv.injective e)

/-- The native CCZ call at outer-code coordinate `i`. -/
def transversalCCZInstruction (i : Fin 14) : RealInstr 42 :=
  .ccz (transversalAddress i 0) (transversalAddress i 1) (transversalAddress i 2)

/-- Native injection once at each of the fourteen physical coordinates, in
the order given by the Section 10 verifier. -/
def transversalCCZInstructions : List (RealInstr 42) :=
  (List.finRange 14).map transversalCCZInstruction

/-- Interpret a literal 42-bit basis word as three binary block words in
the outer code's coordinate convention. -/
def transversalBasis (a : Qubits 42) : Blocks Physical :=
  let f r i := (PauliBinary.bitsEquiv 42).symm a (transversalAddress i r)
  (f 0, f 1, f 2)

private def cvqcPrivate1_coordinatePhase (p : Blocks Physical) (i : Fin 14) : ZMod 2 :=
  p.1 i * p.2.1 i * p.2.2 i

private theorem cvqcPrivate1_coordinate_apply {Ref : Type*} (i : Fin 14) (ψ : Qubits 42 → Ref → ℂ)
    (a : Qubits 42) (r : Ref) :
    logicalInstruction (transversalCCZInstruction i) ψ a r =
      PauliBinary.sign (cvqcPrivate1_coordinatePhase (transversalBasis a) i) * ψ a r := by
  change (if a (transversalAddress i 0) && a (transversalAddress i 1) && a (transversalAddress i 2)
    then -ψ a r else ψ a r) = _
  change _ = PauliBinary.sign ((if a (transversalAddress i 0) then 1 else 0) *
    (if a (transversalAddress i 1) then 1 else 0) *
    (if a (transversalAddress i 2) then 1 else 0)) * ψ a r
  cases h₀ : a (transversalAddress i 0) <;> cases h₁ : a (transversalAddress i 1) <;>
    cases h₂ : a (transversalAddress i 2) <;> simp [PauliBinary.sign,h₀,h₁,h₂]

private theorem cvqcPrivate1_run_coordinates {Ref : Type*} (is : List (Fin 14)) (ψ : Qubits 42 → Ref → ℂ)
    (a : Qubits 42) (r : Ref) :
    (is.map transversalCCZInstruction).foldl (fun q op => logicalInstruction op q) ψ a r =
      PauliBinary.sign ((is.map (cvqcPrivate1_coordinatePhase (transversalBasis a))).sum) * ψ a r := by
  induction is generalizing ψ with
  | nil => simp [PauliBinary.sign]
  | cons i is ih =>
    simp only [List.map_cons, List.foldl_cons, ih, cvqcPrivate1_coordinate_apply, List.sum_cons, PauliBinary.sign_add]
    ac_rfl

theorem transversalCCZInstructions_run {Ref : Type*} (ψ : Qubits 42 → Ref → ℂ)
    (a : Qubits 42) (r : Ref) :
    transversalCCZInstructions.foldl (fun q op => logicalInstruction op q) ψ a r =
      PauliBinary.sign (parity (transversalBasis a).1 (transversalBasis a).2.1 (transversalBasis a).2.2) *
        ψ a r := by
  rw [transversalCCZInstructions, cvqcPrivate1_run_coordinates, ← List.ofFn_eq_map, List.sum_ofFn]
  rfl

/-- The exact key and auxiliary assignment of the fourteen distinct
consumptions, with one fresh child's magic state per coordinate. -/
structure TransversalResources (v : ℕ) where
  split : Fin 14 → Fin 8 ≃ Fin 4 ⊕ Fin 4
  tracks : Fin 14 → Fin 4 ≃ Bool × Fin 2
  aux : Fin 14 → UseAuxiliaryPads (Pad (Positions v))
  pads : Fin 14 → NativeUseKeys v

private noncomputable def cvqcPrivate1_coordinateResources {v : ℕ} (S : TransversalResources v) (i : Fin 14) :
    HonestGateResources v 42 (transversalCCZInstruction i) :=
  .ccz _ _ _
    ((cvqcPrivate1_transversalAddress_injective i).ne (by decide : (0 : Fin 3) ≠ 1))
    ((cvqcPrivate1_transversalAddress_injective i).ne (by decide : (0 : Fin 3) ≠ 2))
    ((cvqcPrivate1_transversalAddress_injective i).ne (by decide : (1 : Fin 3) ≠ 2))
    (S.split i) (S.tracks i) (S.aux i) (S.pads i)

/-- Instantiate the resource assignment in the given coordinate order. -/
noncomputable def transversalResourceWord {v : ℕ} (S : TransversalResources v) :
    (is : List (Fin 14)) → HonestCircuitResources v 42 (is.map transversalCCZInstruction)
  | [] => .nil
  | i :: is => .cons (cvqcPrivate1_coordinateResources S i) (transversalResourceWord S is)

/-- Literal schedule of the fourteen authenticated injections. -/
noncomputable def TransversalResources.schedule {Ref : Type*} {v : ℕ} (S : TransversalResources v)
    (π : Equiv.Perm (Positions v)) : HonestAuthenticatedSchedule v 42 Ref π transversalCCZInstructions :=
  (transversalResourceWord S (List.finRange 14)).schedule π

/-- The fourteen literal physical injections on honest encoded outer
blocks perform precisely their two logical CCZ actions, preserving all
chronological records and the verifier's resulting block keys. -/
theorem authenticatedTransversalCCZ_encodeThree {Ref : Type*} {v : ℕ} (S : TransversalResources v)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42)
    (raw : InstructionRecords v transversalCCZInstructions)
    (ψ : Blocks Logical → Ref → ℂ) (α : ℂ) :
    let P : HonestAuthenticatedSchedule v 42 Ref π transversalCCZInstructions := S.schedule π
    P.runPhysical raw k (α • encodeRegister v 42 π k
      (fun a r => encodeThree ψ (transversalBasis a) r)) =
      (P.frameTrace raw k).map (fun out =>
        (out.1, (α * out.2) • encodeRegister v 42 π out.1 (fun a r =>
          encodeThree (fun l s => PauliBinary.sign (parity l.1 l.2.1 l.2.2) * ψ l s)
            (transversalBasis a) r))) := by
  dsimp only
  rw [HonestAuthenticatedSchedule.runPhysical_factor]
  have h :
      transversalCCZInstructions.foldl (fun q op => logicalInstruction op q)
        (fun a r => encodeThree ψ (transversalBasis a) r) =
        fun a r => encodeThree (fun l s => PauliBinary.sign (parity l.1 l.2.1 l.2.2) * ψ l s)
          (transversalBasis a) r := by
    funext a r
    rw [transversalCCZInstructions_run, transversal_ccz_encodeThree]
  rw [h]

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TriorthogonalHonestNetwork


set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms PauliBinary TrapCode CCZInjection
open scoped Matrix

private def cvqcPrivate2_unbit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem cvqcPrivate2_unbit_xor (a b : Bool) : cvqcPrivate2_unbit (xor a b) = cvqcPrivate2_unbit b + cvqcPrivate2_unbit a := by decide +revert

private def cvqcPrivate2_blockWord (a : Qubits 42) (r : Fin 3) : Physical :=
  fun i => cvqcPrivate2_unbit (a (transversalAddress i r))

private def cvqcPrivate2_packWords (p : Fin 3 → Physical) : Blocks Physical := (p 0,p 1,p 2)

private theorem cvqcPrivate2_transversalBasis_blocks (a : Qubits 42) :
    transversalBasis a = cvqcPrivate2_packWords (cvqcPrivate2_blockWord a) := rfl

private def cvqcPrivate2_chooseOuterCnot (r : Fin 3) (g : OuterCnot) : Fin 2 ↪ Fin 42 :=
  useAddressPair (transversalAddress g.1.1 r) (transversalAddress g.1.2 r)
    (fun e => g.2 (congrArg Prod.snd (finProdFinEquiv.injective e)))

private def cvqcPrivate2_outerBasisUpdate (r : Fin 3) (g : OuterCnot) (a : Qubits 42) : Qubits 42 :=
  Function.update a (transversalAddress g.1.2 r)
    (xor (a (transversalAddress g.1.1 r)) (a (transversalAddress g.1.2 r)))

/-- A CNOT within one block changes exactly its binary word, and every
other encoded block stays in its existing register coordinates. -/
private theorem cvqcPrivate2_blockWord_cnot (r : Fin 3) (g : OuterCnot) (a : Qubits 42) :
    cvqcPrivate2_blockWord (cvqcPrivate2_outerBasisUpdate r g a) =
      Function.update (cvqcPrivate2_blockWord a) r (cnotRow g.1 (cvqcPrivate2_blockWord a r)) := by
  funext s i
  by_cases hs : s = r
  · subst s
    rw [Function.update_self]
    by_cases hi : i = g.1.2
    · subst i
      simp only [cvqcPrivate2_blockWord, cvqcPrivate2_outerBasisUpdate, cnotRow, Function.update_self, cvqcPrivate2_unbit_xor]
    · have hn : transversalAddress i r ≠ transversalAddress g.1.2 r :=
        fun e => hi (congrArg Prod.snd (finProdFinEquiv.injective e))
      simp only [cvqcPrivate2_blockWord, cvqcPrivate2_outerBasisUpdate, cnotRow, Function.update_of_ne hi, Function.update_of_ne hn]
  · have hn : transversalAddress i s ≠ transversalAddress g.1.2 r :=
      fun e => hs (congrArg Prod.fst (finProdFinEquiv.injective e))
    simp only [cvqcPrivate2_blockWord, cvqcPrivate2_outerBasisUpdate, Function.update_of_ne hs, Function.update_of_ne hn]

private noncomputable abbrev cvqcPrivate2_blockCnotLogical {Ref : Type*} (r : Fin 3) :=
  runAddressedCnotLogical (Ref := Ref) (cvqcPrivate2_chooseOuterCnot r)

private abbrev cvqcPrivate2_blockCnotPhysical {Ref : Type*} {v : ℕ} (r : Fin 3) :=
  runAddressedCnotCipher (Ref := Ref) (v := v) (cvqcPrivate2_chooseOuterCnot r)

private noncomputable abbrev cvqcPrivate2_blockCnotKeys {v : ℕ} (r : Fin 3) :=
  runAddressedCnotKeys (v := v) (cvqcPrivate2_chooseOuterCnot r)

private theorem cvqcPrivate2_blockCnotPhysical_factor {Ref : Type*} {v : ℕ} (r : Fin 3) (gs : List OuterCnot)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (ψ : Qubits 42 → Ref → ℂ) :
    cvqcPrivate2_blockCnotPhysical r gs (encodeRegister v 42 π k ψ) =
      encodeRegister v 42 π (cvqcPrivate2_blockCnotKeys r gs k) (cvqcPrivate2_blockCnotLogical r gs ψ) :=
  runAddressedCnotCipher_factor (cvqcPrivate2_chooseOuterCnot r) gs π k ψ

private theorem cvqcPrivate2_blockCnotLogical_words {Ref : Type*} (r : Fin 3) (gs : List OuterCnot)
    (φ : (Fin 3 → Physical) → Ref → ℂ) :
    cvqcPrivate2_blockCnotLogical r gs (fun a t => φ (cvqcPrivate2_blockWord a) t) =
      fun a t => φ (Function.update (cvqcPrivate2_blockWord a) r
        ((gs.reverse.map Subtype.val).foldl (fun p g => cnotRow g p) (cvqcPrivate2_blockWord a r))) t := by
  induction gs generalizing φ with
  | nil =>
    funext a t
    change _ = φ (Function.update (cvqcPrivate2_blockWord a) r (cvqcPrivate2_blockWord a r)) t
    rw [Function.update_eq_self]
    rfl
  | cons g gs ih =>
    let F := fun (p : Fin 3 → Physical) (t : Ref) => φ (Function.update p r (cnotRow g.1 (p r))) t
    have h : logicalCNOTAt (cvqcPrivate2_chooseOuterCnot r g) (fun a t => φ (cvqcPrivate2_blockWord a) t) =
        (fun a t => F (cvqcPrivate2_blockWord a) t) := by
      funext a t
      change φ (cvqcPrivate2_blockWord (cvqcPrivate2_outerBasisUpdate r g a)) t = _
      rw [cvqcPrivate2_blockWord_cnot]
    simp only [cvqcPrivate2_blockCnotLogical, runAddressedCnotLogical, List.foldl_cons]
    change cvqcPrivate2_blockCnotLogical r gs (logicalCNOTAt (cvqcPrivate2_chooseOuterCnot r g) (fun a t => φ (cvqcPrivate2_blockWord a) t)) = _
    rw [h, ih]
    funext a t
    simp only [F, Function.update_self, Function.update_idem, List.reverse_cons,
      List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]

/-- Literal block-major schedule through the existing 42 physical ciphertexts. -/
def runThreeBlockCnot {Ref : Type*} {v : ℕ} (gs : List OuterCnot)
    (f : RegisterBasis v 42 → Ref → ℂ) : RegisterBasis v 42 → Ref → ℂ :=
  cvqcPrivate2_blockCnotPhysical 2 gs (cvqcPrivate2_blockCnotPhysical 1 gs (cvqcPrivate2_blockCnotPhysical 0 gs f))

/-- Packet addresses of the three-block CNOT word, in block-major order. -/
def threeBlockCNOTWord (gs : List OuterCnot) : List (Fin 2 ↪ Fin 42) :=
  gs.map (cvqcPrivate2_chooseOuterCnot 0) ++ gs.map (cvqcPrivate2_chooseOuterCnot 1) ++ gs.map (cvqcPrivate2_chooseOuterCnot 2)

theorem runThreeBlockCnot_eq_word {Ref : Type*} {v : ℕ} (gs : List OuterCnot)
    (f : RegisterBasis v 42 → Ref → ℂ) :
    runThreeBlockCnot gs f = runAddressedCnotCipher id (threeBlockCNOTWord gs) f := by
  simp only [runThreeBlockCnot, threeBlockCNOTWord, cvqcPrivate2_blockCnotPhysical,
    runAddressedCnotCipher, List.foldl_append, List.foldl_map, id_eq]

noncomputable def runThreeBlockCnotKeys {v : ℕ} (gs : List OuterCnot)
    (k : RegisterKeys v 42) : RegisterKeys v 42 :=
  cvqcPrivate2_blockCnotKeys 2 gs (cvqcPrivate2_blockCnotKeys 1 gs (cvqcPrivate2_blockCnotKeys 0 gs k))

theorem runThreeBlockCnotKeys_eq_word {v : ℕ} (gs : List OuterCnot) (k : RegisterKeys v 42) :
    runThreeBlockCnotKeys gs k = runAddressedCnotKeys id (threeBlockCNOTWord gs) k := by
  simp only [runThreeBlockCnotKeys, threeBlockCNOTWord, cvqcPrivate2_blockCnotKeys,
    runAddressedCnotKeys, List.foldl_append, List.foldl_map, id_eq]

/-- The literal three-block CNOT schedule on an arbitrary joint amplitude
acts by the independently certified row pullback of all three blocks. -/
theorem runThreeBlockCnot_factor {Ref : Type*} {v : ℕ} (gs : List OuterCnot)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (φ : Blocks Physical → Ref → ℂ) :
    runThreeBlockCnot gs (encodeRegister v 42 π k (fun a t => φ (transversalBasis a) t)) =
      encodeRegister v 42 π (runThreeBlockCnotKeys gs k) (fun a t =>
        let f p := (gs.reverse.map Subtype.val).foldl (fun x g => cnotRow g x) p
        let p := transversalBasis a
        φ (f p.1,f p.2.1,f p.2.2) t) := by
  unfold runThreeBlockCnot runThreeBlockCnotKeys
  simp only [cvqcPrivate2_blockCnotPhysical_factor, cvqcPrivate2_transversalBasis_blocks]
  congr 1
  let f p := (gs.reverse.map Subtype.val).foldl (fun x g => cnotRow g x) p
  have h0 := cvqcPrivate2_blockCnotLogical_words 0 gs (fun p t => φ (cvqcPrivate2_packWords p) t)
  have h1 := cvqcPrivate2_blockCnotLogical_words 1 gs (fun p t => φ (cvqcPrivate2_packWords (Function.update p 0 (f (p 0)))) t)
  have h2 := cvqcPrivate2_blockCnotLogical_words 2 gs (fun p t =>
    φ (cvqcPrivate2_packWords (Function.update (Function.update p 1 (f (p 1))) 0 (f (p 0)))) t)
  rw [h0,h1]
  simp only [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)]
  rw [h2]
  funext a t
  simp only [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), cvqcPrivate2_packWords]
  rfl


/-- Both encoder and decoder words are applied in the original three data
block slots, with all underlying trap masks retained. -/
theorem runThreeBlockCnot_decoder {Ref : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (φ : Blocks Physical → Ref → ℂ) :
    runThreeBlockCnot outerDecoderGates (encodeRegister v 42 π k (fun a t => φ (transversalBasis a) t)) =
      encodeRegister v 42 π (runThreeBlockCnotKeys outerDecoderGates k)
        (fun a t =>
          let p := transversalBasis a
          φ (p.1 ᵥ* encoderMatrix,p.2.1 ᵥ* encoderMatrix,p.2.2 ᵥ* encoderMatrix) t) := by
  refine (runThreeBlockCnot_factor _ π k φ).trans ?_
  apply congrArg (encodeRegister v 42 π _)
  funext x r
  have h (p : Physical) : (outerDecoderGates.reverse.map Subtype.val).foldl (fun a g => cnotRow g a) p =
      p ᵥ* encoderMatrix := by
    rw [List.map_reverse, outerDecoderGates_erase, encoderCnots_action]
  simp only [h]

theorem runThreeBlockCnot_encoder {Ref : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (φ : Blocks Physical → Ref → ℂ) :
    runThreeBlockCnot outerEncoderGates (encodeRegister v 42 π k (fun a t => φ (transversalBasis a) t)) =
      encodeRegister v 42 π (runThreeBlockCnotKeys outerEncoderGates k)
        (fun a t =>
          let p := transversalBasis a
          φ (p.1 ᵥ* decoderMatrix,p.2.1 ᵥ* decoderMatrix,p.2.2 ᵥ* decoderMatrix) t) := by
  refine (runThreeBlockCnot_factor _ π k φ).trans ?_
  apply congrArg (encodeRegister v 42 π _)
  funext x r
  have h (p : Physical) : (outerEncoderGates.reverse.map Subtype.val).foldl (fun a g => cnotRow g a) p =
      p ᵥ* decoderMatrix := by
    rw [outerEncoderGates, List.reverse_reverse, outerDecoderGates_erase, decoderCnots_action]
  simp only [h]

/-- The literal 42-wire basis grouped into the three physical outer
decoder blocks without moving individual packet sites. -/
def decoderPacketChart (v : ℕ) : RegisterBasis v 42 ≃ (Fin 3 → Packets (Positions v)) :=
  (Equiv.arrowCongr (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm (Equiv.refl _)).trans
    (Equiv.curry _ _ _)

theorem decoderPacketChart_apply (v : ℕ) (a : RegisterBasis v 42) (r : Fin 3) (j : Fin 14) :
    decoderPacketChart v a r j = a (transversalAddress j r) := rfl

private theorem cvqcPrivate2_chart_packetUpdate {v : ℕ} (r : Fin 3) (g : OuterCnot) (a : RegisterBasis v 42) :
    decoderPacketChart v (Function.update a (transversalAddress g.1.2 r)
      (a (transversalAddress g.1.2 r) + a (transversalAddress g.1.1 r))) =
      Function.update (decoderPacketChart v a) r (packetCNOT g.1 (decoderPacketChart v a r)) := by
  funext s i
  by_cases hs : s = r
  · subst s
    rw [Function.update_self]
    by_cases hi : i = g.1.2
    · subst i
      simp only [decoderPacketChart_apply,packetCNOT,Function.update_self]
    · have hn : transversalAddress i r ≠ transversalAddress g.1.2 r :=
        fun e => hi (congrArg Prod.snd (finProdFinEquiv.injective e))
      simp only [decoderPacketChart_apply,packetCNOT,Function.update_of_ne hi,Function.update_of_ne hn]
  · have hn : transversalAddress i s ≠ transversalAddress g.1.2 r :=
      fun e => hs (congrArg Prod.fst (finProdFinEquiv.injective e))
    simp only [decoderPacketChart_apply,Function.update_of_ne hs,Function.update_of_ne hn]

private theorem cvqcPrivate2_blockCnotPhysical_packets {Ref : Type*} {v : ℕ} (r : Fin 3) (gs : List OuterCnot)
    (φ : (Fin 3 → Packets (Positions v)) → Ref → ℂ) :
    cvqcPrivate2_blockCnotPhysical r gs (fun a t => φ (decoderPacketChart v a) t) =
      fun a t => φ (Function.update (decoderPacketChart v a) r
        ((gs.reverse.map Subtype.val).foldl (fun p g => packetCNOT g p) (decoderPacketChart v a r))) t := by
  induction gs generalizing φ with
  | nil =>
    funext a t
    change _ = φ (Function.update (decoderPacketChart v a) r (decoderPacketChart v a r)) t
    rw [Function.update_eq_self]
    rfl
  | cons g gs ih =>
    let F := fun (p : Fin 3 → Packets (Positions v)) (t : Ref) => φ (Function.update p r (packetCNOT g.1 (p r))) t
    have h : physicalCNOTAt (cvqcPrivate2_chooseOuterCnot r g) (fun a t => φ (decoderPacketChart v a) t) =
        (fun a t => F (decoderPacketChart v a) t) := by
      funext a t
      change φ (decoderPacketChart v (Function.update a (transversalAddress g.1.2 r)
        (a (transversalAddress g.1.2 r) + a (transversalAddress g.1.1 r)))) t = _
      rw [cvqcPrivate2_chart_packetUpdate]
    change cvqcPrivate2_blockCnotPhysical r gs (physicalCNOTAt (cvqcPrivate2_chooseOuterCnot r g) (fun a t => φ (decoderPacketChart v a) t)) = _
    rw [h, ih]
    funext a t
    simp only [F, Function.update_self, Function.update_idem, List.reverse_cons,
      List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]

private theorem cvqcPrivate2_runThreeBlockCnot_packets {Ref : Type*} {v : ℕ} (gs : List OuterCnot)
    (φ : (Fin 3 → Packets (Positions v)) → Ref → ℂ) (a : RegisterBasis v 42) (r : Ref) :
    runThreeBlockCnot gs (fun b t => φ (decoderPacketChart v b) t) a r =
      φ (fun j => (gs.reverse.map Subtype.val).foldl (fun p g => packetCNOT g p) (decoderPacketChart v a j)) r := by
  unfold runThreeBlockCnot
  let f (p : Packets (Positions v)) := (gs.reverse.map Subtype.val).foldl (fun x g => packetCNOT g x) p
  have h0 := cvqcPrivate2_blockCnotPhysical_packets 0 gs φ
  have h1 := cvqcPrivate2_blockCnotPhysical_packets 1 gs (fun p t => φ (Function.update p 0 (f (p 0))) t)
  have h2 := cvqcPrivate2_blockCnotPhysical_packets 2 gs (fun p t =>
    φ (Function.update (Function.update p 1 (f (p 1))) 0 (f (p 0))) t)
  rw [h0,h1]
  simp only [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)]
  rw [h2]
  simp only [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
  apply congrArg (fun p => φ p r)
  funext j
  fin_cases j <;> simp [f]

private theorem cvqcPrivate2_reversePacketDecoder {ι : Type*} (p : Packets ι) (u : ι) :
    packetColumn (decoderCnots.reverse.foldl (fun a g => packetCNOT g a) p) u =
      packetColumn p u ᵥ* encoderMatrix := by
  rw [packetCNOT_fold_column,encoderCnots_action]

/-- The actual 177 addressed decoder CNOTs have the physical packet
pullback of the certified encoder matrix on every inner site, for
arbitrary ciphertext amplitudes outside the honest codespace. -/
theorem runThreeBlockCnot_decoder_pullback {Ref : Type*} {v : ℕ}
    (φ : RegisterBasis v 42 → Ref → ℂ) (a : RegisterBasis v 42) (r : Ref) :
    runThreeBlockCnot outerDecoderGates φ a r =
      φ ((decoderPacketChart v).symm (fun j l u => ((packetColumn (decoderPacketChart v a j) u) ᵥ* encoderMatrix) l)) r := by
  let E := decoderPacketChart v
  let F (p : Fin 3 → Packets (Positions v)) := φ (E.symm p)
  have hF : (fun b t => F (E b) t) = φ := by
    funext b t
    simp [F]
  have h := cvqcPrivate2_runThreeBlockCnot_packets outerDecoderGates F a r
  rw [hF] at h
  apply h.trans
  apply congrArg (fun p => F p r)
  funext j l u
  rw [List.map_reverse,outerDecoderGates_erase]
  exact congrFun (cvqcPrivate2_reversePacketDecoder (E a j) u) l

/-- The exact decoded phase-state pair beneath the updated trap encoding
after the complete three-block inverse CNOT synthesis. -/
theorem decodeThreeBlockPhaseCipher {Ref : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (η : Ref → ℂ) :
    runThreeBlockCnot outerDecoderGates (encodeRegister v 42 π k (fun a r =>
      let p := transversalBasis a
      PauliBinary.sign (parity p.1 p.2.1 p.2.2) *
        encodeThree (fun _ t => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 6 * η t) p r)) =
      encodeRegister v 42 π (runThreeBlockCnotKeys outerDecoderGates k)
        (fun a r =>
          let p := transversalBasis a
          let l := (decoderLogicals p.1,decoderLogicals p.2.1,decoderLogicals p.2.2)
          if (decoderZeros p.1,decoderZeros p.2.1,decoderZeros p.2.2) = 0 then
            ((((Real.sqrt 8)⁻¹ : ℝ) : ℂ) ^ 3) *
              ((phaseResourceColumn (logicalColumn l 0) : ℂ) *
                (phaseResourceColumn (logicalColumn l 1) : ℂ) * η r)
          else 0) := by
  let F := fun (p : Blocks Physical) (r : Ref) =>
    PauliBinary.sign (parity p.1 p.2.1 p.2.2) *
      encodeThree (fun _ t => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 6 * η t) p r
  refine (runThreeBlockCnot_decoder π k F).trans ?_
  apply congrArg (encodeRegister v 42 π _)
  funext a r
  exact honestDecodedPhaseColumns η (transversalBasis a) r

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TriorthogonalHonestFinalH


set_option autoImplicit false
set_option maxHeartbeats 600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms PauliBinary TrapCode CCZInjection
open scoped Matrix Classical

private def cvqcPrivate3_decoderPlusPosition (j : Fin 3) : Fin 14 := Fin.castAdd 9 (Fin.natAdd 2 j)

/-- Actual addresses of the nine decoder Hadamards on prepared plus ancillas. -/
def decoderPlusAddresses : Fin 3 × Fin 3 ↪ Fin 42 where
  toFun p := transversalAddress (cvqcPrivate3_decoderPlusPosition p.2) p.1
  inj' p q e := by
    have h := finProdFinEquiv.injective e
    apply Prod.ext
    · exact congrArg (fun x : Fin 3 × Fin 14 => x.1) h
    · have he := congrArg (fun x : Fin 3 × Fin 14 => x.2.val) h
      exact Fin.ext (Nat.add_left_cancel he)

private def cvqcPrivate3_decoderPlusSites : List (Fin 3 × Fin 3) :=
  (List.finRange 3).product (List.finRange 3)

/-- The literal first nine final decoder Hadamards. -/
def decoderPlusWord : List (RealInstr 42) :=
  cvqcPrivate3_decoderPlusSites.map (fun p => .h (decoderPlusAddresses p))

/-- The remaining eleven H gates in exact verifier order. -/
def decoderHWord : List (RealInstr 42) :=
  decoderHadamards.map (fun p => .h (transversalAddress p.2 p.1))

theorem decoderHWord_split :
    decoderHWord = decoderPlusWord ++ [.h (transversalAddress 0 2), .h (transversalAddress 1 2)] := rfl

def logicalOutputAddress (j : Fin 2) : Fin 14 := Fin.castAdd 9 (Fin.castAdd 3 j)

/-- The computational basis of one candidate in the live native register. -/
def nativeLogicalColumn (j : Fin 2) (a : Qubits 42) : Qubits 3 :=
  fun r => a (transversalAddress (logicalOutputAddress j) r)

private theorem cvqcPrivate3_decoded_column_address (j : Fin 2) (a : Qubits 42) :
    logicalColumn (let p := transversalBasis a
      (decoderLogicals p.1, decoderLogicals p.2.1, decoderLogicals p.2.2)) j =
      nativeLogicalColumn j a := by
  funext r
  have hb (b : Bool) : decide ((if b then (1 : ZMod 2) else 0) = 1) = b := by decide +revert
  fin_cases r <;> exact hb _

def decoderZZeros (a : Qubits 42) : Prop :=
  let p := transversalBasis a
  (decoderZeros p.1,decoderZeros p.2.1,decoderZeros p.2.2) = 0

def decoderPlusZeros (a : Qubits 42) : Prop :=
  ∀ p : Fin 3 × Fin 3, a (decoderPlusAddresses p) = false

private theorem cvqcPrivate3_decoderZZeros_update (w : Fin 42) (a : Qubits 42) (b : Bool)
    (hw : ∀ (r : Fin 3) (i : Fin 9), transversalAddress (Fin.natAdd 5 i) r ≠ w) :
    decoderZZeros (Function.update a w b) ↔ decoderZZeros a := by
  have h (r : Fin 3) :
      decoderZeros (fun i => (bitsEquiv 42).symm (Function.update a w b) (transversalAddress i r)) =
        decoderZeros (fun i => (bitsEquiv 42).symm a (transversalAddress i r)) := by
    funext i
    change (if Function.update a w b (transversalAddress (Fin.natAdd 5 i) r) then 1 else 0) =
      (if a (transversalAddress (Fin.natAdd 5 i) r) then 1 else 0)
    rw [Function.update_of_ne (hw r i)]
  simp only [decoderZZeros, transversalBasis, h]

private theorem cvqcPrivate3_nativeLogicalColumn_update_off (j : Fin 2) (w : Fin 42) (a : Qubits 42) (b : Bool)
    (hw : ∀ r : Fin 3, transversalAddress (logicalOutputAddress j) r ≠ w) :
    nativeLogicalColumn j (Function.update a w b) = nativeLogicalColumn j a := by
  funext r
  exact Function.update_of_ne (hw r) b a

private theorem cvqcPrivate3_decoderPlus_ne_zeros (p : Fin 3 × Fin 3) (r : Fin 3) (i : Fin 9) :
    transversalAddress (Fin.natAdd 5 i) r ≠ decoderPlusAddresses p := by
  intro e
  have h := congrArg (fun x : Fin 3 × Fin 14 => x.2.val) (finProdFinEquiv.injective e)
  change 5 + i.val = 2 + p.2.val at h
  have hp := p.2.isLt
  omega

private theorem cvqcPrivate3_decoderPlus_ne_logical (p : Fin 3 × Fin 3) (r : Fin 3) (j : Fin 2) :
    transversalAddress (logicalOutputAddress j) r ≠ decoderPlusAddresses p := by
  intro e
  have h := congrArg (fun x : Fin 3 × Fin 14 => x.2.val) (finProdFinEquiv.injective e)
  change j.val = 2 + p.2.val at h
  have hj := j.isLt
  omega

private noncomputable def cvqcPrivate3_phaseRest {Ref : Type*} (η : Ref → ℂ) (a : Qubits 42) (r : Ref) : ℂ :=
  if decoderZZeros a then
    (phaseResourceColumn (nativeLogicalColumn 0 a) : ℂ) *
      (phaseResourceColumn (nativeLogicalColumn 1 a) : ℂ) * η r
  else 0

private theorem cvqcPrivate3_phaseRest_update {Ref : Type*} (η : Ref → ℂ) (p : Fin 3 × Fin 3)
    (a : Qubits 42) (b : Bool) (r : Ref) :
    cvqcPrivate3_phaseRest η (Function.update a (decoderPlusAddresses p) b) r = cvqcPrivate3_phaseRest η a r := by
  unfold cvqcPrivate3_phaseRest
  simp only [cvqcPrivate3_decoderZZeros_update _ _ _ (cvqcPrivate3_decoderPlus_ne_zeros p),
    cvqcPrivate3_nativeLogicalColumn_update_off _ _ _ _ (fun r => cvqcPrivate3_decoderPlus_ne_logical p r _)]

/-- The exact logical phase branches at the output of all inverse CNOTs. -/
noncomputable def decodedPhaseInput {Ref : Type*} (η : Ref → ℂ) (a : Qubits 42) (r : Ref) : ℂ :=
  ((((Real.sqrt 8)⁻¹ : ℝ) : ℂ) ^ 3) * cvqcPrivate3_phaseRest η a r

/-- A scalar carried by external physical wires is preserved by the
logical decoder phase input on the independent original data bank. -/
theorem decodedPhaseInput_factorReference {A Ref : Type*} (ext : A → Ref) (η : Ref → ℂ) (f : A → ℂ)
    (a : Qubits 42) (r : A) :
    decodedPhaseInput (fun t => η (ext t)*f t) a r = decodedPhaseInput η a (ext r)*f r := by
  unfold decodedPhaseInput cvqcPrivate3_phaseRest
  split_ifs <;> simp only [mul_assoc,mul_zero,zero_mul]

private theorem cvqcPrivate3_decoderPlus_initial (a : Qubits 42) :
    hadamardSweepAncillas decoderPlusAddresses ∅ a = ((((Real.sqrt 8)⁻¹ : ℝ) : ℂ) ^ 3) := by
  have hs : Real.sqrt 8 = Real.sqrt 2 ^ 3 := by
    rw [show (8 : ℝ) = 2*2*2 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2*2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  simp only [hadamardSweepAncillas, Finset.notMem_empty, if_false, hadamard, Matrix.of_apply,
    Bool.and_false, Bool.false_eq_true, Finset.prod_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, hs, ← inv_pow, Complex.ofReal_pow, Complex.ofReal_inv,
    ← pow_mul]

private theorem cvqcPrivate3_decoderPlus_final (a : Qubits 42) :
    hadamardSweepAncillas decoderPlusAddresses Finset.univ a = if decoderPlusZeros a then 1 else 0 := by
  classical
  unfold hadamardSweepAncillas decoderPlusZeros
  simp only [Finset.mem_univ, if_true]
  by_cases h : ∀ p : Fin 3 × Fin 3, a (decoderPlusAddresses p) = false
  · rw [if_pos h]
    simp only [h, if_true, Finset.prod_const_one]
  · obtain ⟨p, hp⟩ := not_forall.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hp)

/-- The nine literal authenticated H instructions will reset precisely their
plus coordinates in the plaintext. Both candidate states and all other
reference coordinates remain the same. -/
theorem decoderPlusWord_logical {Ref : Type*} (η : Ref → ℂ) :
    decoderPlusWord.foldl (fun state op => logicalInstruction op state) (decodedPhaseInput η) =
      fun a r => if decoderPlusZeros a then cvqcPrivate3_phaseRest η a r else 0 := by
  have init : decodedPhaseInput η = fun a r =>
      hadamardSweepAncillas decoderPlusAddresses ∅ a * cvqcPrivate3_phaseRest η a r := by
    funext a r
    rw [cvqcPrivate3_decoderPlus_initial]
    rfl
  have all : cvqcPrivate3_decoderPlusSites.toFinset = Finset.univ := by
    ext ⟨i,j⟩
    simp [cvqcPrivate3_decoderPlusSites]
  rw [init, decoderPlusWord,
    logicalHadamardWord_sweep decoderPlusAddresses cvqcPrivate3_decoderPlusSites (by decide)
      ∅ (by simp) (cvqcPrivate3_phaseRest η) (cvqcPrivate3_phaseRest_update η), all, Finset.union_empty]
  funext a r
  rw [cvqcPrivate3_decoderPlus_final]
  split <;> simp


private def cvqcPrivate3_candidateTarget (j : Fin 2) : Fin 42 :=
  transversalAddress (logicalOutputAddress j) 2

private theorem cvqcPrivate3_nativeLogicalColumn_update_target (j : Fin 2) (a : Qubits 42) (b : Bool) :
    nativeLogicalColumn j (Function.update a (cvqcPrivate3_candidateTarget j) b) =
      Function.update (nativeLogicalColumn j a) 2 b := by
  funext r
  by_cases h : r = 2
  · subst r
    simp only [nativeLogicalColumn, cvqcPrivate3_candidateTarget, Function.update_self]
  have hn : transversalAddress (logicalOutputAddress j) r ≠ cvqcPrivate3_candidateTarget j := by
    intro e
    exact h (congrArg Prod.fst (finProdFinEquiv.injective e))
  simp only [nativeLogicalColumn, Function.update_of_ne hn, Function.update_of_ne h]

private theorem cvqcPrivate3_nativeLogicalColumn_update_other (j k : Fin 2) (h : j ≠ k) (a : Qubits 42) (b : Bool) :
    nativeLogicalColumn j (Function.update a (cvqcPrivate3_candidateTarget k) b) = nativeLogicalColumn j a := by
  apply cvqcPrivate3_nativeLogicalColumn_update_off
  intro r e
  have he := congrArg (fun x : Fin 3 × Fin 14 => x.2.val) (finProdFinEquiv.injective e)
  exact h (Fin.ext he)

private theorem cvqcPrivate3_decoderZeroChecks_update_target (j : Fin 2) (a : Qubits 42) (b : Bool) :
    (decoderPlusZeros (Function.update a (cvqcPrivate3_candidateTarget j) b) ∧
      decoderZZeros (Function.update a (cvqcPrivate3_candidateTarget j) b)) ↔ (decoderPlusZeros a ∧ decoderZZeros a) := by
  have h0 (r : Fin 3) (i : Fin 9) : transversalAddress (Fin.natAdd 5 i) r ≠ cvqcPrivate3_candidateTarget j := by
    intro e
    have he := congrArg (fun x : Fin 3 × Fin 14 => x.2.val) (finProdFinEquiv.injective e)
    change 5 + i.val = j.val at he
    have hj := j.isLt
    omega
  have hp (p : Fin 3 × Fin 3) : decoderPlusAddresses p ≠ cvqcPrivate3_candidateTarget j :=
    Ne.symm (cvqcPrivate3_decoderPlus_ne_logical p 2 j)
  simp only [cvqcPrivate3_decoderZZeros_update _ _ _ h0, decoderPlusZeros, Function.update_of_ne (hp _)]

/-- The two decoded logical columns and the verified zero ancillas in their
original order, with arbitrary external reference amplitude. -/
noncomputable def decodedColumns {Ref : Type*} (α β : Qubits 3 → ℂ) (η : Ref → ℂ)
    (a : Qubits 42) (r : Ref) : ℂ :=
  if decoderPlusZeros a ∧ decoderZZeros a then
    α (nativeLogicalColumn 0 a) * β (nativeLogicalColumn 1 a) * η r
  else 0

private noncomputable def cvqcPrivate3_finalColumnH (f : Qubits 3 → ℂ) (b : Qubits 3) : ℂ :=
  logicalHadamardAt 2 (fun x (_ : Unit) => f x) b ()

private theorem cvqcPrivate3_decodedColumns_h_first {Ref : Type*} (α β : Qubits 3 → ℂ) (η : Ref → ℂ) :
    logicalHadamardAt (cvqcPrivate3_candidateTarget 0) (decodedColumns α β η) =
      decodedColumns (cvqcPrivate3_finalColumnH α) β η := by
  funext a r
  unfold logicalHadamardAt decodedColumns cvqcPrivate3_finalColumnH
  simp only [cvqcPrivate3_decoderZeroChecks_update_target, cvqcPrivate3_nativeLogicalColumn_update_target,
    cvqcPrivate3_nativeLogicalColumn_update_other 1 0 (by decide)]
  have hBit : a (cvqcPrivate3_candidateTarget 0) = nativeLogicalColumn 0 a 2 := rfl
  rw [hBit]
  by_cases h : decoderPlusZeros a ∧ decoderZZeros a
  · simp only [h.1, h.2, true_and, if_true, logicalHadamardAt, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    ring
  · simp only [h, if_false, mul_zero, Finset.sum_const_zero]

private theorem cvqcPrivate3_decodedColumns_h_second {Ref : Type*} (α β : Qubits 3 → ℂ) (η : Ref → ℂ) :
    logicalHadamardAt (cvqcPrivate3_candidateTarget 1) (decodedColumns α β η) =
      decodedColumns α (cvqcPrivate3_finalColumnH β) η := by
  funext a r
  unfold logicalHadamardAt decodedColumns cvqcPrivate3_finalColumnH
  simp only [cvqcPrivate3_decoderZeroChecks_update_target, cvqcPrivate3_nativeLogicalColumn_update_target,
    cvqcPrivate3_nativeLogicalColumn_update_other 0 1 (by decide)]
  have hBit : a (cvqcPrivate3_candidateTarget 1) = nativeLogicalColumn 1 a 2 := rfl
  rw [hBit]
  by_cases h : decoderPlusZeros a ∧ decoderZZeros a
  · simp only [h.1, h.2, true_and, if_true, logicalHadamardAt, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  · simp only [h, if_false, mul_zero, Finset.sum_const_zero]

/-- All eleven native decoder Hadamards produce the two exact injection
resources while the other thirty-six logical locations return to zero. -/
theorem decoderHWord_logical {Ref : Type*} (η : Ref → ℂ) :
    decoderHWord.foldl (fun state op => logicalInstruction op state) (decodedPhaseInput η) =
      decodedColumns (fun b => (magicState (b 0,b 1,b 2) : ℂ))
        (fun b => (magicState (b 0,b 1,b 2) : ℂ)) η := by
  rw [decoderHWord_split, List.foldl_append, decoderPlusWord_logical]
  have hRest : (fun a r => if decoderPlusZeros a then cvqcPrivate3_phaseRest η a r else 0) =
      decodedColumns (fun b => (phaseResourceColumn b : ℂ)) (fun b => (phaseResourceColumn b : ℂ)) η := by
    funext a r
    by_cases hp : decoderPlusZeros a <;> by_cases hz : decoderZZeros a <;> simp [cvqcPrivate3_phaseRest,decodedColumns,hp,hz]
  rw [hRest]
  change logicalHadamardAt (cvqcPrivate3_candidateTarget 1) (logicalHadamardAt (cvqcPrivate3_candidateTarget 0)
      (decodedColumns (fun b => (phaseResourceColumn b : ℂ)) (fun b => (phaseResourceColumn b : ℂ)) η)) = _
  rw [cvqcPrivate3_decodedColumns_h_first, cvqcPrivate3_decodedColumns_h_second]
  have hFinal : cvqcPrivate3_finalColumnH (fun b => (phaseResourceColumn b : ℂ)) =
      fun b => (magicState (b 0,b 1,b 2) : ℂ) := funext phaseResourceColumn_finalH
  rw [hFinal]

private noncomputable def cvqcPrivate3_decoderHResources {v : ℕ} (keys : Fin 3 × Fin 14 → Pad (Positions v) × Pad (Positions v)) :
    (locations : List (Fin 3 × Fin 14)) →
      HonestCircuitResources v 42 (locations.map (fun p => .h (transversalAddress p.2 p.1)))
  | [] => .nil
  | p :: ps => .cons (.hadamard (transversalAddress p.2 p.1) (keys p).1 (keys p).2) (cvqcPrivate3_decoderHResources keys ps)

noncomputable def decoderHSchedule {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : Fin 3 × Fin 14 → Pad (Positions v) × Pad (Positions v)) :
    HonestAuthenticatedSchedule v 42 Ref π decoderHWord :=
  (cvqcPrivate3_decoderHResources keys decoderHadamards).schedule π

/-- The literal eleven physical Hadamard consumptions after the CNOT decoder
produce the complete authenticated pair, with every original report retained. -/
theorem decoderHSchedule_factor {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : Fin 3 × Fin 14 → Pad (Positions v) × Pad (Positions v)) (k : RegisterKeys v 42)
    (η : Ref → ℂ) (raw : InstructionRecords v decoderHWord) (c : ℂ) :
    let P : HonestAuthenticatedSchedule v 42 Ref π decoderHWord := decoderHSchedule π keys
    P.runPhysical raw k (c • encodeRegister v 42 π k (decodedPhaseInput η)) =
      (P.frameTrace raw k).map (fun out =>
        (out.1, (c * out.2) • encodeRegister v 42 π out.1
          (decodedColumns (fun b => (magicState (b 0,b 1,b 2) : ℂ))
            (fun b => (magicState (b 0,b 1,b 2) : ℂ)) η))) := by
  dsimp only
  rw [HonestAuthenticatedSchedule.runPhysical_factor, decoderHWord_logical]


/-- The inverse CNOT decoder leaves exactly the phased pair expected by
the eleven literal H commands, on every jointly entangled reference. -/
theorem decodeThreeBlockPhaseCipher_decodedPhaseInput {Ref : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (η : Ref → ℂ) :
    runThreeBlockCnot outerDecoderGates (encodeRegister v 42 π k (fun a r =>
      let p := transversalBasis a
      PauliBinary.sign (parity p.1 p.2.1 p.2.2) *
        encodeThree (fun _ t => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 6 * η t) p r)) =
      encodeRegister v 42 π (runThreeBlockCnotKeys outerDecoderGates k) (decodedPhaseInput η) := by
  rw [decodeThreeBlockPhaseCipher]
  apply congrArg (encodeRegister v 42 π (runThreeBlockCnotKeys outerDecoderGates k))
  funext a r
  dsimp only
  rw [cvqcPrivate3_decoded_column_address, cvqcPrivate3_decoded_column_address]
  unfold decodedPhaseInput cvqcPrivate3_phaseRest decoderZZeros
  by_cases hz : (decoderZeros (transversalBasis a).1, decoderZeros (transversalBasis a).2.1,
      decoderZeros (transversalBasis a).2.2) = 0 <;> simp [hz]

/-- The literal inverse CNOT synthesis and eleven verified Hadamards, in
order, produce the complete authenticated pair of injection states. -/
theorem decoderCnotThenH_factor {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : Fin 3 × Fin 14 → Pad (Positions v) × Pad (Positions v)) (k : RegisterKeys v 42)
    (η : Ref → ℂ) (raw : InstructionRecords v decoderHWord) (c : ℂ) :
    let kCnot := runThreeBlockCnotKeys outerDecoderGates k
    let P : HonestAuthenticatedSchedule v 42 Ref π decoderHWord := decoderHSchedule π keys
    P.runPhysical raw kCnot (c • runThreeBlockCnot outerDecoderGates
      (encodeRegister v 42 π k (fun a r =>
        let p := transversalBasis a
        PauliBinary.sign (parity p.1 p.2.1 p.2.2) *
          encodeThree (fun _ t => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 6 * η t) p r))) =
      (P.frameTrace raw kCnot).map (fun out =>
        (out.1, (c * out.2) • encodeRegister v 42 π out.1
          (decodedColumns (fun b => (magicState (b 0,b 1,b 2) : ℂ))
            (fun b => (magicState (b 0,b 1,b 2) : ℂ)) η))) := by
  dsimp only
  rw [decodeThreeBlockPhaseCipher_decodedPhaseInput]
  exact decoderHSchedule_factor π keys _ η raw c

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TriorthogonalSyndromeWord


set_option autoImplicit false
set_option maxHeartbeats 600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms PauliBinary TrapCode CCZInjection
open scoped Matrix

abbrev SyndromeXLabels := Fin 3 → Check
abbrev SyndromeZLabels := Fin 3 → Fin 9 → ZMod 2
abbrev SyndromeSite := (Fin 3 × Fin 14) ⊕ ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 9))

/-- Concrete address chart for the 42 outer data, nine X-check, and 27 Z-check wires. -/
def syndromeSites : SyndromeSite ≃ Fin 78 :=
  (finProdFinEquiv.sumCongr ((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

def syndromeDataSite (r : Fin 3) (i : Fin 14) : Fin 78 := syndromeSites (.inl (r,i))
def syndromeXSite (r : Fin 3) (j : Fin 3) : Fin 78 := syndromeSites (.inr (.inl (r,j)))
def syndromeZSite (r : Fin 3) (j : Fin 9) : Fin 78 := syndromeSites (.inr (.inr (r,j)))

private abbrev cvqcPrivate4_Edge (checks : ℕ) := Fin 3 × Fin checks × Fin 14

private def cvqcPrivate4_checkChoices (checks : ℕ) : List (cvqcPrivate4_Edge checks) :=
  (List.finRange 3).product ((List.finRange checks).product (List.finRange 14))

private def cvqcPrivate4_checkGates {checks : ℕ} (support : Matrix (Fin checks) (Fin 14) (ZMod 2)) : List (cvqcPrivate4_Edge checks) :=
  (cvqcPrivate4_checkChoices checks).filter (fun e => decide (support e.2.1 e.2.2 = 1))

private def cvqcPrivate4_xGate (e : cvqcPrivate4_Edge 3) : Fin 2 ↪ Fin 78 :=
  useAddressPair (syndromeXSite e.1 e.2.1) (syndromeDataSite e.1 e.2.2) (fun h => by
    have he := syndromeSites.injective h
    cases he)

private def cvqcPrivate4_zGate (e : cvqcPrivate4_Edge 9) : Fin 2 ↪ Fin 78 :=
  useAddressPair (syndromeDataSite e.1 e.2.2) (syndromeZSite e.1 e.2.1) (fun h => by
    have he := syndromeSites.injective h
    cases he)

private theorem cvqcPrivate4_xGate_bipartite (g h : cvqcPrivate4_Edge 3) : cvqcPrivate4_xGate g 0 ≠ cvqcPrivate4_xGate h 1 := by
  intro hEq
  change syndromeXSite g.1 g.2.1 = syndromeDataSite h.1 h.2.2 at hEq
  have e := syndromeSites.injective hEq
  cases e

private theorem cvqcPrivate4_zGate_bipartite (g h : cvqcPrivate4_Edge 9) : cvqcPrivate4_zGate g 0 ≠ cvqcPrivate4_zGate h 1 := by
  intro hEq
  change syndromeDataSite g.1 g.2.2 = syndromeZSite h.1 h.2.1 at hEq
  have e := syndromeSites.injective hEq
  cases e

private theorem cvqcPrivate4_sum_list_filter {A : Type*} (l : List A) (p : A → Bool) (f : A → ZMod 2) :
    ((l.filter p).map f).sum = (l.map (fun a => if p a then f a else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a as ih => cases h : p a <;> simp [h, ih]

private theorem cvqcPrivate4_sum_list_product {A B : Type*} (xs : List A) (ys : List B) (f : A×B → ZMod 2) :
    ((xs.product ys).map f).sum = (xs.map fun x => (ys.map (fun y => f (x,y))).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (((ys.map (fun y => (x,y))) ++ xs.product ys).map f).sum = _
    simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,List.map_cons,List.sum_cons,ih]

private theorem cvqcPrivate4_sum_checkGates {checks : ℕ} (support : Matrix (Fin checks) (Fin 14) (ZMod 2))
    (f : cvqcPrivate4_Edge checks → ZMod 2) :
    ((cvqcPrivate4_checkGates support).map f).sum =
      ∑ r : Fin 3, ∑ c : Fin checks, ∑ j : Fin 14, support c j * f (r,c,j) := by
  unfold cvqcPrivate4_checkGates cvqcPrivate4_checkChoices
  rw [cvqcPrivate4_sum_list_filter, cvqcPrivate4_sum_list_product]
  simp only [cvqcPrivate4_sum_list_product, ← List.ofFn_eq_map, List.sum_ofFn]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
  have hb (t : ZMod 2) : t = 0 ∨ t = 1 := by decide +revert
  rcases hb (support c j) with h | h <;> simp [h]

/-- Pack the data and both physical readout families into the native circuit coordinates. -/
def syndromeBinaryWord (p : OuterBlockLabels) (x : SyndromeXLabels) (z : SyndromeZLabels) : Fin 78 → ZMod 2 :=
  fun a => match syndromeSites.symm a with
    | .inl (r,i) => p r i
    | .inr (.inl (r,j)) => x r j
    | .inr (.inr (r,j)) => z r j

private theorem cvqcPrivate4_syndromeBinaryWord_data (p : OuterBlockLabels) (x : SyndromeXLabels) (z : SyndromeZLabels)
    (r : Fin 3) (i : Fin 14) : syndromeBinaryWord p x z (syndromeDataSite r i) = p r i := by
  simp [syndromeBinaryWord,syndromeDataSite]

private theorem cvqcPrivate4_syndromeBinaryWord_x (p : OuterBlockLabels) (x : SyndromeXLabels) (z : SyndromeZLabels)
    (r : Fin 3) (i : Fin 3) : syndromeBinaryWord p x z (syndromeXSite r i) = x r i := by
  simp [syndromeBinaryWord,syndromeXSite]

private theorem cvqcPrivate4_syndromeBinaryWord_z (p : OuterBlockLabels) (x : SyndromeXLabels) (z : SyndromeZLabels)
    (r : Fin 3) (i : Fin 9) : syndromeBinaryWord p x z (syndromeZSite r i) = z r i := by
  simp [syndromeBinaryWord,syndromeZSite]

private theorem cvqcPrivate4_x_contribution (p : OuterBlockLabels) (x : SyndromeXLabels) (z : SyndromeZLabels)
    (r : Fin 3) (i : Fin 14) :
    ((cvqcPrivate4_checkGates xCheck).map (fun g => if syndromeDataSite r i = cvqcPrivate4_xGate g 1
      then syndromeBinaryWord p x z (cvqcPrivate4_xGate g 0) else 0)).sum = xCheckShift (x r) i := by
  rw [cvqcPrivate4_sum_checkGates]
  have h (s : Fin 3) (c : Fin 3) (j : Fin 14) :
      (if syndromeDataSite r i = cvqcPrivate4_xGate (s,c,j) 1 then syndromeBinaryWord p x z (cvqcPrivate4_xGate (s,c,j) 0) else 0) =
        if r = s ∧ i = j then x s c else 0 := by
    change (if syndromeDataSite r i = syndromeDataSite s j then syndromeBinaryWord p x z (syndromeXSite s c) else 0) = _
    simp [syndromeDataSite, cvqcPrivate4_syndromeBinaryWord_x]
  simp only [h, mul_ite, mul_zero]
  have hx (s : Fin 3) (c : Fin 3) :
      (∑ j : Fin 14, if r = s ∧ i = j then xCheck c j * x s c else 0) =
        if r = s then xCheck c i * x s c else 0 := by
    by_cases hEq : r = s <;> simp [hEq, Finset.sum_ite_eq]
  simp only [hx]
  have hOuter (s : Fin 3) :
      (∑ c : Fin 3, if r = s then xCheck c i * x s c else 0) =
      if r = s then ∑ c : Fin 3, xCheck c i * x s c else 0 := by
    split <;> simp_all
  simp only [hOuter, Finset.sum_ite_eq, Finset.mem_univ, if_true, xCheckShift]
  apply Finset.sum_congr rfl
  intro c _
  exact mul_comm _ _

private theorem cvqcPrivate4_z_contribution (p : OuterBlockLabels) (x : SyndromeXLabels) (z : SyndromeZLabels)
    (r : Fin 3) (i : Fin 9) :
    ((cvqcPrivate4_checkGates zCheck).map (fun g => if syndromeZSite r i = cvqcPrivate4_zGate g 1
      then syndromeBinaryWord p x z (cvqcPrivate4_zGate g 0) else 0)).sum = zCheckSyndrome (p r) i := by
  rw [cvqcPrivate4_sum_checkGates]
  have h (s : Fin 3) (c : Fin 9) (j : Fin 14) :
      (if syndromeZSite r i = cvqcPrivate4_zGate (s,c,j) 1 then syndromeBinaryWord p x z (cvqcPrivate4_zGate (s,c,j) 0) else 0) =
        if r = s ∧ i = c then p s j else 0 := by
    change (if syndromeZSite r i = syndromeZSite s c then syndromeBinaryWord p x z (syndromeDataSite s j) else 0) = _
    simp [syndromeZSite, cvqcPrivate4_syndromeBinaryWord_data]
  simp only [h, mul_ite, mul_zero]
  have hz (s : Fin 3) (c : Fin 9) :
      (∑ j : Fin 14, if r = s ∧ i = c then zCheck c j * p s j else 0) =
        if r = s ∧ i = c then zCheckSyndrome (p s) c else 0 := by
    by_cases he : r = s ∧ i = c <;> simp [he,zCheckSyndrome,dotProduct]
  simp only [hz]
  have hOuter (s : Fin 3) :
      (∑ c : Fin 9, if r = s ∧ i = c then zCheckSyndrome (p s) c else 0) =
      if r = s then zCheckSyndrome (p s) i else 0 := by
    by_cases he : r = s <;> simp [he, Finset.sum_ite_eq]
  simp only [hOuter, Finset.sum_ite_eq, Finset.mem_univ, if_true]


private theorem cvqcPrivate4_x_pullback {Ref : Type*} (φ : Qubits 78 → Ref → ℂ)
    (p : OuterBlockLabels) (x : SyndromeXLabels) (z : SyndromeZLabels) (r : Ref) :
    runAddressedCnotLogical cvqcPrivate4_xGate (cvqcPrivate4_checkGates xCheck) φ (bitsEquiv 78 (syndromeBinaryWord p x z)) r =
      φ (bitsEquiv 78 (syndromeBinaryWord (fun i => p i + xCheckShift (x i)) x z)) r := by
  rw [addressedCnot_logical_bipartite cvqcPrivate4_xGate _ (fun g _ h _ => cvqcPrivate4_xGate_bipartite g h)]
  apply congrArg (fun a => φ (bitsEquiv 78 a) r)
  funext addr
  obtain ⟨tag,rfl⟩ := syndromeSites.surjective addr
  rcases tag with ⟨r,i⟩ | (⟨r,i⟩ | ⟨r,i⟩)
  · change syndromeBinaryWord p x z (syndromeDataSite r i) +
      ((cvqcPrivate4_checkGates xCheck).map (fun g => if syndromeDataSite r i = cvqcPrivate4_xGate g 1 then
        syndromeBinaryWord p x z (cvqcPrivate4_xGate g 0) else 0)).sum =
      syndromeBinaryWord (fun j => p j + xCheckShift (x j)) x z (syndromeDataSite r i)
    rw [cvqcPrivate4_x_contribution, cvqcPrivate4_syndromeBinaryWord_data, cvqcPrivate4_syndromeBinaryWord_data]
    rfl
  · change syndromeBinaryWord p x z (syndromeXSite r i) + _ =
      syndromeBinaryWord (fun j => p j + xCheckShift (x j)) x z (syndromeXSite r i)
    rw [cvqcPrivate4_syndromeBinaryWord_x, cvqcPrivate4_syndromeBinaryWord_x, cvqcPrivate4_sum_checkGates]
    simp only [cvqcPrivate4_xGate, useAddressPair]
    simp [syndromeXSite,syndromeDataSite]
  · change syndromeBinaryWord p x z (syndromeZSite r i) + _ =
      syndromeBinaryWord (fun j => p j + xCheckShift (x j)) x z (syndromeZSite r i)
    rw [cvqcPrivate4_syndromeBinaryWord_z, cvqcPrivate4_syndromeBinaryWord_z, cvqcPrivate4_sum_checkGates]
    simp only [cvqcPrivate4_xGate, useAddressPair]
    simp [syndromeDataSite]

private theorem cvqcPrivate4_z_pullback {Ref : Type*} (φ : Qubits 78 → Ref → ℂ)
    (p : OuterBlockLabels) (x : SyndromeXLabels) (z : SyndromeZLabels) (r : Ref) :
    runAddressedCnotLogical cvqcPrivate4_zGate (cvqcPrivate4_checkGates zCheck) φ (bitsEquiv 78 (syndromeBinaryWord p x z)) r =
      φ (bitsEquiv 78 (syndromeBinaryWord p x (z + fun i => zCheckSyndrome (p i)))) r := by
  rw [addressedCnot_logical_bipartite cvqcPrivate4_zGate _ (fun g _ h _ => cvqcPrivate4_zGate_bipartite g h)]
  apply congrArg (fun a => φ (bitsEquiv 78 a) r)
  funext addr
  obtain ⟨tag,rfl⟩ := syndromeSites.surjective addr
  rcases tag with ⟨r,i⟩ | (⟨r,i⟩ | ⟨r,i⟩)
  · change syndromeBinaryWord p x z (syndromeDataSite r i) + _ =
      syndromeBinaryWord p x (z + fun j => zCheckSyndrome (p j)) (syndromeDataSite r i)
    rw [cvqcPrivate4_syndromeBinaryWord_data, cvqcPrivate4_syndromeBinaryWord_data, cvqcPrivate4_sum_checkGates]
    simp only [cvqcPrivate4_zGate,useAddressPair]
    simp [syndromeDataSite,syndromeZSite]
  · change syndromeBinaryWord p x z (syndromeXSite r i) + _ =
      syndromeBinaryWord p x (z + fun j => zCheckSyndrome (p j)) (syndromeXSite r i)
    rw [cvqcPrivate4_syndromeBinaryWord_x, cvqcPrivate4_syndromeBinaryWord_x, cvqcPrivate4_sum_checkGates]
    simp only [cvqcPrivate4_zGate,useAddressPair]
    simp [syndromeZSite]
  · change syndromeBinaryWord p x z (syndromeZSite r i) +
      ((cvqcPrivate4_checkGates zCheck).map (fun g => if syndromeZSite r i = cvqcPrivate4_zGate g 1 then
        syndromeBinaryWord p x z (cvqcPrivate4_zGate g 0) else 0)).sum =
      syndromeBinaryWord p x (z + fun j => zCheckSyndrome (p j)) (syndromeZSite r i)
    rw [cvqcPrivate4_z_contribution, cvqcPrivate4_syndromeBinaryWord_z, cvqcPrivate4_syndromeBinaryWord_z]
    rfl

/-- The X-edge gates followed by the Z-edge gates are the literal syndrome CNOT network. -/
def runSyndromeCipher {Ref : Type*} {v : ℕ} (f : RegisterBasis v 78 → Ref → ℂ) :
    RegisterBasis v 78 → Ref → ℂ :=
  runAddressedCnotCipher cvqcPrivate4_zGate (cvqcPrivate4_checkGates zCheck) (runAddressedCnotCipher cvqcPrivate4_xGate (cvqcPrivate4_checkGates xCheck) f)

/-- Packet addresses of the physical sequence of syndrome CNOTs, in the
same order as the exact ciphertext semantics. -/
def syndromeCNOTWord : List (Fin 2 ↪ Fin 78) :=
  (cvqcPrivate4_checkGates xCheck).map cvqcPrivate4_xGate ++ (cvqcPrivate4_checkGates zCheck).map cvqcPrivate4_zGate

theorem runSyndromeCipher_eq_word {Ref : Type*} {v : ℕ} (f : RegisterBasis v 78 → Ref → ℂ) :
    runSyndromeCipher f = runAddressedCnotCipher id syndromeCNOTWord f := by
  simp only [runSyndromeCipher, syndromeCNOTWord, runAddressedCnotCipher,
    List.foldl_append, List.foldl_map, id_eq]

private def cvqcPrivate4_addressCnotPackets {v n : ℕ} (address : Fin 2 ↪ Fin n) (a : RegisterBasis v n) :
    RegisterBasis v n := Function.update a (address 1) (a (address 1) + a (address 0))

private theorem cvqcPrivate4_physical_pullback {G Ref : Type*} {v n : ℕ} (address : G → Fin 2 ↪ Fin n)
    (gates : List G) (φ : RegisterBasis v n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) :
    runAddressedCnotCipher address gates φ a r =
      φ (gates.reverse.foldl (fun x g => cvqcPrivate4_addressCnotPackets (address g) x) a) r := by
  induction gates generalizing φ with
  | nil => rfl
  | cons g gs ih =>
    have h : runAddressedCnotCipher address (g::gs) φ =
        runAddressedCnotCipher address gs (physicalCNOTAt (address g) φ) := rfl
    rw [h,ih,List.reverse_cons,List.foldl_append]
    rfl

private theorem cvqcPrivate4_packet_slice {v n : ℕ} (g : Fin 2 ↪ Fin n) (a : RegisterBasis v n) (u : Positions v) :
    (fun j => cvqcPrivate4_addressCnotPackets g a j u) = addressCnotBinary g (fun j => a j u) := by
  funext j
  by_cases h : j = g 1
  · subst j
    rw [cvqcPrivate4_addressCnotPackets,addressCnotBinary,Function.update_self,Function.update_self]
    rfl
  · rw [cvqcPrivate4_addressCnotPackets,addressCnotBinary,Function.update_of_ne h,Function.update_of_ne h]

private theorem cvqcPrivate4_fold_packet_slice {G : Type*} {v n : ℕ} (address : G → Fin 2 ↪ Fin n)
    (gates : List G) (a : RegisterBasis v n) (u : Positions v) :
    (fun j => gates.foldl (fun x g => cvqcPrivate4_addressCnotPackets (address g) x) a j u) =
      gates.foldl (fun x g => addressCnotBinary (address g) x) (fun j => a j u) := by
  induction gates generalizing a with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons,ih,cvqcPrivate4_packet_slice]

private theorem cvqcPrivate4_observe_bits (p q : Fin 78 → ZMod 2)
    (h : ∀ j, (if bitsEquiv 78 p j then 1 else 0 : ℂ) = if bitsEquiv 78 q j then 1 else 0) : p = q := by
  apply (bitsEquiv 78).injective
  funext j
  specialize h j
  cases hp : bitsEquiv 78 p j <;> cases hq : bitsEquiv 78 q j <;> simp_all

private theorem cvqcPrivate4_binary_x_pullback (p : OuterBlockLabels) (x : SyndromeXLabels) (z : SyndromeZLabels) :
    (cvqcPrivate4_checkGates xCheck).reverse.foldl (fun a g => addressCnotBinary (cvqcPrivate4_xGate g) a) (syndromeBinaryWord p x z) =
      syndromeBinaryWord (fun i => p i + xCheckShift (x i)) x z := by
  apply cvqcPrivate4_observe_bits
  intro j
  let test (a : Qubits 78) (_ : Unit) : ℂ := if a j then 1 else 0
  have h := cvqcPrivate4_x_pullback test p x z ()
  rw [addressedCnot_logical_pullback] at h
  exact h

private theorem cvqcPrivate4_binary_z_pullback (p : OuterBlockLabels) (x : SyndromeXLabels) (z : SyndromeZLabels) :
    (cvqcPrivate4_checkGates zCheck).reverse.foldl (fun a g => addressCnotBinary (cvqcPrivate4_zGate g) a) (syndromeBinaryWord p x z) =
      syndromeBinaryWord p x (z + fun i => zCheckSyndrome (p i)) := by
  apply cvqcPrivate4_observe_bits
  intro j
  let test (a : Qubits 78) (_ : Unit) : ℂ := if a j then 1 else 0
  have h := cvqcPrivate4_z_pullback test p x z ()
  rw [addressedCnot_logical_pullback] at h
  exact h

/-- An arbitrary physical packet in each original syndrome location,
with the same bit ordering used by the exact 78-address circuit. -/
def syndromePacketWord {v : ℕ} (p : Fin 3 → Fin 14 → Report v)
    (x : Fin 3 → Fin 3 → Report v) (z : Fin 3 → Fin 9 → Report v) : RegisterBasis v 78 :=
  fun j u => syndromeBinaryWord (fun r i => p r i u) (fun r c => x r c u) (fun r c => z r c u) j

private def cvqcPrivate4_packetZ {v : ℕ} (a : RegisterBasis v 78) : RegisterBasis v 78 :=
  (cvqcPrivate4_checkGates zCheck).reverse.foldl (fun a g => cvqcPrivate4_addressCnotPackets (cvqcPrivate4_zGate g) a) a

private def cvqcPrivate4_packetX {v : ℕ} (a : RegisterBasis v 78) : RegisterBasis v 78 :=
  (cvqcPrivate4_checkGates xCheck).reverse.foldl (fun a g => cvqcPrivate4_addressCnotPackets (cvqcPrivate4_xGate g) a) a

private def cvqcPrivate4_binaryZ (a : Fin 78 → ZMod 2) : Fin 78 → ZMod 2 :=
  (cvqcPrivate4_checkGates zCheck).reverse.foldl (fun a g => addressCnotBinary (cvqcPrivate4_zGate g) a) a

private def cvqcPrivate4_binaryX (a : Fin 78 → ZMod 2) : Fin 78 → ZMod 2 :=
  (cvqcPrivate4_checkGates xCheck).reverse.foldl (fun a g => addressCnotBinary (cvqcPrivate4_xGate g) a) a

private theorem cvqcPrivate4_packetZSlices {v : ℕ} (a : RegisterBasis v 78) (u : Positions v) :
    (fun j => cvqcPrivate4_packetZ a j u) = cvqcPrivate4_binaryZ (fun j => a j u) :=
  cvqcPrivate4_fold_packet_slice cvqcPrivate4_zGate (cvqcPrivate4_checkGates zCheck).reverse a u

private theorem cvqcPrivate4_packetXSlices {v : ℕ} (a : RegisterBasis v 78) (u : Positions v) :
    (fun j => cvqcPrivate4_packetX a j u) = cvqcPrivate4_binaryX (fun j => a j u) :=
  cvqcPrivate4_fold_packet_slice cvqcPrivate4_xGate (cvqcPrivate4_checkGates xCheck).reverse a u

private theorem cvqcPrivate4_packetPullback {v : ℕ} (p : Fin 3 → Fin 14 → Report v)
    (x : Fin 3 → Fin 3 → Report v) (z : Fin 3 → Fin 9 → Report v) :
    cvqcPrivate4_packetX (cvqcPrivate4_packetZ (syndromePacketWord p x z)) = syndromePacketWord
      (fun j i u => p j i u + xCheckShift (fun c => x j c u) i) x
      (fun j c u => z j c u + zCheckSyndrome (fun i => p j i u) c) := by
  funext j u
  let pp (r : Fin 3) (i : Fin 14) := p r i u
  let xx (r c : Fin 3) := x r c u
  let zz (r : Fin 3) (c : Fin 9) := z r c u
  let z' := zz + fun r => zCheckSyndrome (pp r)
  have hZ : (fun j => cvqcPrivate4_packetZ (syndromePacketWord p x z) j u) = syndromeBinaryWord pp xx z' :=
    (cvqcPrivate4_packetZSlices (syndromePacketWord p x z) u).trans (cvqcPrivate4_binary_z_pullback pp xx zz)
  have hX := (cvqcPrivate4_packetXSlices (cvqcPrivate4_packetZ (syndromePacketWord p x z)) u).trans (congrArg cvqcPrivate4_binaryX hZ)
  exact congrFun (hX.trans (cvqcPrivate4_binary_x_pullback pp xx z')) j

/-- The actual syndrome CNOT word has the exact packetwise parity
pullback even on arbitrary physical ciphertext and arbitrary reference. -/
theorem runSyndromeCipher_packet_pullback {Ref : Type*} {v : ℕ} (φ : RegisterBasis v 78 → Ref → ℂ)
    (p : Fin 3 → Fin 14 → Report v) (x : Fin 3 → Fin 3 → Report v) (z : Fin 3 → Fin 9 → Report v) (r : Ref) :
    runSyndromeCipher φ (syndromePacketWord p x z) r = φ (syndromePacketWord
      (fun j i u => p j i u + xCheckShift (fun c => x j c u) i) x
      (fun j c u => z j c u + zCheckSyndrome (fun i => p j i u) c)) r := by
  let a := syndromePacketWord p x z
  let f := runAddressedCnotCipher cvqcPrivate4_xGate (cvqcPrivate4_checkGates xCheck) φ
  have hz : runSyndromeCipher φ a r = f (cvqcPrivate4_packetZ a) r := cvqcPrivate4_physical_pullback cvqcPrivate4_zGate (cvqcPrivate4_checkGates zCheck) f a r
  have hx : f (cvqcPrivate4_packetZ a) r = φ (cvqcPrivate4_packetX (cvqcPrivate4_packetZ a)) r := cvqcPrivate4_physical_pullback cvqcPrivate4_xGate (cvqcPrivate4_checkGates xCheck) φ _ r
  exact hz.trans (hx.trans (congrArg (fun b => φ b r) (cvqcPrivate4_packetPullback p x z)))

noncomputable def runSyndromeKeys {v : ℕ} (k : RegisterKeys v 78) : RegisterKeys v 78 :=
  runAddressedCnotKeys cvqcPrivate4_zGate (cvqcPrivate4_checkGates zCheck) (runAddressedCnotKeys cvqcPrivate4_xGate (cvqcPrivate4_checkGates xCheck) k)

theorem runSyndromeKeys_eq_word {v : ℕ} (k : RegisterKeys v 78) :
    runSyndromeKeys k = runAddressedCnotKeys id syndromeCNOTWord k := by
  simp only [runSyndromeKeys, syndromeCNOTWord, runAddressedCnotKeys,
    List.foldl_append, List.foldl_map, id_eq]

private theorem cvqcPrivate4_addressedCipher_zeroKeys {G : Type*} {v n : ℕ} (address : G → Fin 2 ↪ Fin n) (gs : List G) :
    runAddressedCnotKeys (v := v) address gs (fun _ => ⟨0,0⟩) = fun _ => ⟨0,0⟩ := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have h : registerCNOTKeys (v := v) (address g) (fun _ => ⟨0,0⟩) = fun _ => ⟨0,0⟩ := by
      unfold registerCNOTKeys
      apply (selectedRegister (address g) (Pad (Positions v))).injective
      rw [Equiv.apply_symm_apply]
      refine Prod.ext ?_ rfl
      funext j
      fin_cases j <;> simp [cnotPadUpdate]
    change runAddressedCnotKeys address gs (registerCNOTKeys (address g) (fun _ => ⟨0,0⟩)) = _
    rw [h,ih]

/-- Every literal syndrome CNOT preserves the clear chart of the keys. -/
theorem runSyndromeKeys_zero (v : ℕ) : runSyndromeKeys (v := v) (fun _ => ⟨0,0⟩) = fun _ => ⟨0,0⟩ := by
  unfold runSyndromeKeys
  rw [cvqcPrivate4_addressedCipher_zeroKeys,cvqcPrivate4_addressedCipher_zeroKeys]

/-- An addressed physical CNOT word transports every original packet
pad with coherence on all remaining physical ports. -/
theorem addressedCipher_applyPads {Ref G : Type*} {v n : ℕ} (address : G → Fin 2 ↪ Fin n)
    (gs : List G) (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n) (f : RegisterBasis v n → Ref → ℂ) :
    runAddressedCnotCipher address gs (applyRegisterPads π k f) =
      applyRegisterPads π (runAddressedCnotKeys address gs k) (runAddressedCnotCipher address gs f) := by
  induction gs generalizing k f with
  | nil => rfl
  | cons g gs ih =>
    change runAddressedCnotCipher address gs (physicalCNOTAt (address g) (applyRegisterPads π k f)) =
      applyRegisterPads π (runAddressedCnotKeys address gs (registerCNOTKeys (address g) k))
        (runAddressedCnotCipher address gs (physicalCNOTAt (address g) f))
    have h := funext fun a => funext fun r => physicalCNOTAt_applyRegisterPads (address g) π k f a r
    rw [h]
    exact ih (registerCNOTKeys (address g) k) (physicalCNOTAt (address g) f)

/-- Transport the exact original pad table through the syndrome CNOTs
on every physical state, including arbitrary corrupted code columns. -/
theorem runSyndromeCipher_applyRegisterPads {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 78) (f : RegisterBasis v 78 → Ref → ℂ) :
    runSyndromeCipher (applyRegisterPads π k f) =
      applyRegisterPads π (runSyndromeKeys k) (runSyndromeCipher f) := by
  unfold runSyndromeCipher runSyndromeKeys
  rw [addressedCipher_applyPads,addressedCipher_applyPads]

noncomputable def syndromeRegisterState {Ref : Type*}
    (φ : OuterBlockLabels → SyndromeXLabels → SyndromeZLabels → Ref → ℂ) (a : Qubits 78) (r : Ref) : ℂ :=
  let w := (bitsEquiv 78).symm a
  φ (fun j i => w (syndromeDataSite j i)) (fun j i => w (syndromeXSite j i)) (fun j i => w (syndromeZSite j i)) r

private theorem cvqcPrivate4_syndrome_register_pack {Ref : Type*}
    (φ : OuterBlockLabels → SyndromeXLabels → SyndromeZLabels → Ref → ℂ)
    (p : OuterBlockLabels) (x : SyndromeXLabels) (z : SyndromeZLabels) (r : Ref) :
    syndromeRegisterState φ (bitsEquiv 78 (syndromeBinaryWord p x z)) r = φ p x z r := by
  unfold syndromeRegisterState
  rw [Equiv.symm_apply_apply]
  simp only [cvqcPrivate4_syndromeBinaryWord_data, cvqcPrivate4_syndromeBinaryWord_x, cvqcPrivate4_syndromeBinaryWord_z]

/-- The actual 78-wire authenticated CNOTs implement the source's logical
syndrome pullback, preserving an arbitrary coherent joint input. -/
theorem runSyndromeCipher_factor {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 78) (φ : OuterBlockLabels → SyndromeXLabels → SyndromeZLabels → Ref → ℂ) :
    runSyndromeCipher (encodeRegister v 78 π k (syndromeRegisterState φ)) =
      encodeRegister v 78 π (runSyndromeKeys k) (syndromeRegisterState (threeSyndromePullback φ)) := by
  unfold runSyndromeCipher runSyndromeKeys
  rw [runAddressedCnotCipher_factor, runAddressedCnotCipher_factor]
  apply congrArg (encodeRegister v 78 π _)
  funext a r
  let w := (bitsEquiv 78).symm a
  let p := fun j i => w (syndromeDataSite j i)
  let x := fun j i => w (syndromeXSite j i)
  let z := fun j i => w (syndromeZSite j i)
  have hp : syndromeBinaryWord p x z = w := by
    funext i
    obtain ⟨tag,rfl⟩ := syndromeSites.surjective i
    rcases tag with ⟨i,j⟩ | (⟨i,j⟩ | ⟨i,j⟩)
    · exact cvqcPrivate4_syndromeBinaryWord_data p x z i j
    · exact cvqcPrivate4_syndromeBinaryWord_x p x z i j
    · exact cvqcPrivate4_syndromeBinaryWord_z p x z i j
  have ha : bitsEquiv 78 (syndromeBinaryWord p x z) = a :=
    (congrArg (bitsEquiv 78) hp).trans ((bitsEquiv 78).apply_symm_apply a)
  rw [← ha, cvqcPrivate4_z_pullback, cvqcPrivate4_x_pullback, cvqcPrivate4_syndrome_register_pack, cvqcPrivate4_syndrome_register_pack]
  rfl

/-- For the honest encoded data and prepared syndrome ancillas, the literal
transversal extraction changes only the exactly replayed verifier pads. -/
theorem runSyndromeCipher_honest {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 78) (ψ : Blocks Logical → Ref → ℂ) (plusScale : ℂ) :
    let φ : OuterBlockLabels → SyndromeXLabels → SyndromeZLabels → Ref → ℂ :=
      fun p _ z r => if z = 0 then plusScale * nativeOuterEncoding ψ p r else 0
    runSyndromeCipher (encodeRegister v 78 π k (syndromeRegisterState φ)) =
      encodeRegister v 78 π (runSyndromeKeys k) (syndromeRegisterState φ) := by
  classical
  dsimp only
  rw [runSyndromeCipher_factor]
  apply congrArg (encodeRegister v 78 π (runSyndromeKeys k))
  unfold syndromeRegisterState
  funext a r
  exact threeSyndromePullback_honest ψ plusScale _ _ _ r

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TriorthogonalHonestRetained


set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms PauliBinary TrapCode CCZInjection
open scoped Classical

/-- Embed the two output candidates in the original register and set each
of the thirty-six decoded ancillary coordinates to zero. -/
def assembleCandidateColumns (b₀ b₁ : Qubits 3) (a : Fin 42) : Bool :=
  let p : Fin 3 × Fin 14 := finProdFinEquiv.symm a
  if p.2 = 0 then b₀ p.1 else if p.2 = 1 then b₁ p.1 else false

@[simp] private theorem cvqcPrivate5_assemble_at_address (b₀ b₁ : Qubits 3) (j : Fin 14) (r : Fin 3) :
    assembleCandidateColumns b₀ b₁ (transversalAddress j r) =
      if j = 0 then b₀ r else if j = 1 then b₁ r else false := by
  simp only [assembleCandidateColumns, transversalAddress, Equiv.symm_apply_apply]

private theorem cvqcPrivate5_assemble_first (b₀ b₁ : Qubits 3) :
    nativeLogicalColumn 0 (assembleCandidateColumns b₀ b₁) = b₀ := by
  funext r
  simp [nativeLogicalColumn, logicalOutputAddress]

private theorem cvqcPrivate5_assemble_second (b₀ b₁ : Qubits 3) :
    nativeLogicalColumn 1 (assembleCandidateColumns b₀ b₁) = b₁ := by
  funext r
  simp [nativeLogicalColumn, logicalOutputAddress]

private theorem cvqcPrivate5_assemble_plus_zero (b₀ b₁ : Qubits 3) :
    decoderPlusZeros (assembleCandidateColumns b₀ b₁) := by
  intro p
  let j := Fin.castAdd 9 (Fin.natAdd 2 p.2)
  change assembleCandidateColumns b₀ b₁ (transversalAddress j p.1) = false
  have h0 : j ≠ 0 := fun e => by
    have h := congrArg Fin.val e
    change 2 + p.2.val = 0 at h
    omega
  have h1 : j ≠ 1 := fun e => by
    have h := congrArg Fin.val e
    change 2 + p.2.val = 1 at h
    omega
  simp [h0,h1]

private theorem cvqcPrivate5_assemble_z_zero (b₀ b₁ : Qubits 3) :
    decoderZZeros (assembleCandidateColumns b₀ b₁) := by
  unfold decoderZZeros transversalBasis
  have h (r : Fin 3) :
      decoderZeros (fun i => (bitsEquiv 42).symm (assembleCandidateColumns b₀ b₁) (transversalAddress i r)) = 0 := by
    funext i
    change (if assembleCandidateColumns b₀ b₁ (transversalAddress (Fin.natAdd 5 i) r) then (1 : ZMod 2) else 0) = 0
    have h0 : Fin.natAdd 5 i ≠ 0 := fun e => by
      have h := congrArg Fin.val e
      change 5+i.val = 0 at h
      omega
    have h1 : Fin.natAdd 5 i ≠ 1 := fun e => by
      have h := congrArg Fin.val e
      change 5+i.val = 1 at h
      omega
    simp [h0,h1]
  exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))

private theorem cvqcPrivate5_z_zero_address (a : Qubits 42) (hz : decoderZZeros a) (r : Fin 3) (i : Fin 9) :
    a (transversalAddress (Fin.natAdd 5 i) r) = false := by
  have he (r : Fin 3) :
      decoderZeros (fun i => (bitsEquiv 42).symm a (transversalAddress i r)) = 0 := by
    unfold decoderZZeros transversalBasis at hz
    fin_cases r
    · exact congrArg Prod.fst hz
    · exact congrArg (fun t => t.2.1) hz
    · exact congrArg (fun t => t.2.2) hz
  have h := congrFun (he r) i
  change (if a (transversalAddress (Fin.natAdd 5 i) r) then (1 : ZMod 2) else 0) = 0 at h
  cases hb : a (transversalAddress (Fin.natAdd 5 i) r)
  · rfl
  · exact ((by decide : (1 : ZMod 2) ≠ 0) (by simpa only [hb, if_true] using h)).elim

private theorem cvqcPrivate5_recover_assembled (a : Qubits 42) (h : decoderPlusZeros a ∧ decoderZZeros a) :
    assembleCandidateColumns (nativeLogicalColumn 0 a) (nativeLogicalColumn 1 a) = a := by
  funext address
  obtain ⟨⟨r,j⟩,rfl⟩ := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).surjective address
  change assembleCandidateColumns (nativeLogicalColumn 0 a) (nativeLogicalColumn 1 a)
    (transversalAddress j r) = a (transversalAddress j r)
  rw [cvqcPrivate5_assemble_at_address]
  by_cases h0 : j = 0
  · subst j
    rfl
  by_cases h1 : j = 1
  · subst j
    rfl
  rw [if_neg h0, if_neg h1]
  have hj0 : j.val ≠ 0 := fun e => h0 (Fin.ext e)
  have hj1 : j.val ≠ 1 := fun e => h1 (Fin.ext e)
  by_cases hj : j.val < 5
  · let p : Fin 3 := ⟨j.val-2, by omega⟩
    have hp : decoderPlusAddresses (r,p) = transversalAddress j r := by
      apply congrArg (fun w => transversalAddress w r)
      apply Fin.ext
      change 2+(j.val-2)=j.val
      omega
    rw [← hp]
    exact (h.1 (r,p)).symm
  · let i : Fin 9 := ⟨j.val-5, by have hj := j.isLt; omega⟩
    have hi : Fin.natAdd 5 i = j := by
      apply Fin.ext
      change 5+(j.val-5)=j.val
      omega
    exact (hi ▸ cvqcPrivate5_z_zero_address a h.2 r i).symm

/-- The complete computational support of the prepared decoder output is
exactly the two candidate triples. It contains no further free ancilla bit. -/
def decoderCandidateBasis : (Qubits 3 × Qubits 3) ≃
    {a : Qubits 42 // decoderPlusZeros a ∧ decoderZZeros a} where
  toFun b := ⟨assembleCandidateColumns b.1 b.2, cvqcPrivate5_assemble_plus_zero b.1 b.2, cvqcPrivate5_assemble_z_zero b.1 b.2⟩
  invFun a := (nativeLogicalColumn 0 a.1,nativeLogicalColumn 1 a.1)
  left_inv b := Prod.ext (cvqcPrivate5_assemble_first b.1 b.2) (cvqcPrivate5_assemble_second b.1 b.2)
  right_inv a := Subtype.ext (cvqcPrivate5_recover_assembled a.1 a.2)

private theorem cvqcPrivate5_sum_on_support {I J : Type*} [Fintype I] [Fintype J]
    (good : I → Prop) [DecidablePred good] (e : J ≃ {i : I // good i}) (w : I → ℝ) :
    (∑ a, if good a then w a else 0) = ∑ b, w (e b).1 := by
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  exact (Equiv.sum_comp e (fun a => w a.1)).symm

/-- Product normalization of the literal decoded magic pair and every
verified zero ancilla, before re-encoding or discarding the second triple. -/
theorem decodedMagicPair_weight :
    (∑ a : Qubits 42, ‖decodedColumns (fun b => (magicState (b 0,b 1,b 2) : ℂ))
      (fun b => (magicState (b 0,b 1,b 2) : ℂ)) (fun _ : Unit => 1) a ()‖ ^ 2) = 1 := by
  classical
  let m (b : Qubits 3) := (magicState (b 0,b 1,b 2) : ℂ)
  let good := fun (a : Qubits 42) => decoderPlusZeros a ∧ decoderZZeros a
  have h (a : Qubits 42) : ‖decodedColumns m m (fun _ : Unit => 1) a ()‖ ^ 2 =
      if good a then ‖m (nativeLogicalColumn 0 a)‖ ^ 2 * ‖m (nativeLogicalColumn 1 a)‖ ^ 2 else 0 := by
    unfold decodedColumns good
    split <;> simp [mul_pow]
  change (∑ a : Qubits 42, ‖decodedColumns m m (fun _ : Unit => 1) a ()‖ ^ 2) = 1
  let F (a : Qubits 42) := ‖m (nativeLogicalColumn 0 a)‖ ^ 2 * ‖m (nativeLogicalColumn 1 a)‖ ^ 2
  refine (Finset.sum_congr rfl (fun a _ => h a)).trans ((cvqcPrivate5_sum_on_support good decoderCandidateBasis F).trans ?_)
  rw [Fintype.sum_prod_type]
  have hPair (p : Qubits 3 × Qubits 3) :
      F (decoderCandidateBasis p).1 = ‖m p.1‖ ^ 2 * ‖m p.2‖ ^ 2 := by
    change ‖m (nativeLogicalColumn 0 (assembleCandidateColumns p.1 p.2))‖ ^ 2 *
      ‖m (nativeLogicalColumn 1 (assembleCandidateColumns p.1 p.2))‖ ^ 2 = _
    rw [cvqcPrivate5_assemble_first, cvqcPrivate5_assemble_second]
  simp only [hPair, ← Finset.mul_sum,
    show (∑ b, ‖m b‖ ^ 2) = 1 from magicColumn_weight, mul_one]


/-- Output labels of the first candidate, in the paper's block order. -/
def firstCandidateAddress : Fin 3 ↪ Fin 42 where
  toFun r := transversalAddress 0 r
  inj' _ _ e := congrArg (fun p : Fin 3 × Fin 14 => p.1) (finProdFinEquiv.injective e)

private def cvqcPrivate5_secondInOutside (b : Qubits 3) (i : OutsideSelection firstCandidateAddress) : Bool :=
  assembleCandidateColumns (fun _ => false) b i.1

private theorem cvqcPrivate5_secondInOutside_injective : Function.Injective cvqcPrivate5_secondInOutside := by
  intro a b h
  funext r
  have ho : transversalAddress 1 r ∉ Set.range firstCandidateAddress := by
    rintro ⟨j,e⟩
    have h := congrArg (fun p : Fin 3 × Fin 14 => p.2) (finProdFinEquiv.injective e)
    exact (by decide : (0 : Fin 14) ≠ 1) h
  have hEq := congrFun h ⟨transversalAddress 1 r,ho⟩
  simpa [cvqcPrivate5_secondInOutside] using hEq

private noncomputable def cvqcPrivate5_nativeMagicColumn (b : Qubits 3) : ℂ := (magicState (b 0,b 1,b 2) : ℂ)

private noncomputable def cvqcPrivate5_outsideCandidate (a : OutsideSelection firstCandidateAddress → Bool) : ℂ :=
  ∑ b : Qubits 3, if cvqcPrivate5_secondInOutside b = a then cvqcPrivate5_nativeMagicColumn b else 0

private theorem cvqcPrivate5_outsideCandidate_on (b : Qubits 3) :
    cvqcPrivate5_outsideCandidate (cvqcPrivate5_secondInOutside b) = cvqcPrivate5_nativeMagicColumn b := by
  unfold cvqcPrivate5_outsideCandidate
  rw [Finset.sum_eq_single b]
  · rw [if_pos rfl]
  · intro a _ h
    exact if_neg (fun e => h (cvqcPrivate5_secondInOutside_injective e))
  · simp

private theorem cvqcPrivate5_outsideCandidate_off (a : OutsideSelection firstCandidateAddress → Bool)
    (h : ∀ b, cvqcPrivate5_secondInOutside b ≠ a) : cvqcPrivate5_outsideCandidate a = 0 := by
  unfold cvqcPrivate5_outsideCandidate
  exact Finset.sum_eq_zero (fun b _ => if_neg (h b))

private theorem cvqcPrivate5_outsideCandidate_weight : (∑ a, ‖cvqcPrivate5_outsideCandidate a‖ ^ 2) = 1 := by
  classical
  have h (a : OutsideSelection firstCandidateAddress → Bool) :
      ‖cvqcPrivate5_outsideCandidate a‖ ^ 2 =
        ∑ b, if cvqcPrivate5_secondInOutside b = a then ‖cvqcPrivate5_nativeMagicColumn b‖ ^ 2 else 0 := by
    by_cases he : ∃ b, cvqcPrivate5_secondInOutside b = a
    · obtain ⟨b,rfl⟩ := he
      rw [cvqcPrivate5_outsideCandidate_on]
      simp only [cvqcPrivate5_secondInOutside_injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · push Not at he
      simp [cvqcPrivate5_outsideCandidate_off a he,he]
  refine (Finset.sum_congr rfl (fun a _ => h a)).trans ?_
  rw [Finset.sum_comm]
  simpa only [Finset.sum_ite_eq, Finset.mem_univ, if_true, cvqcPrivate5_nativeMagicColumn] using magicColumn_weight

private theorem cvqcPrivate5_restrictAssembledOutside (a b : Qubits 3) :
    (fun i : OutsideSelection firstCandidateAddress => assembleCandidateColumns a b i.1) = cvqcPrivate5_secondInOutside b := by
  funext i
  obtain ⟨⟨r,j⟩,he⟩ := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).surjective i.1
  have ht : transversalAddress j r = i.1 := he
  have hn : j ≠ 0 := by
    intro e
    subst j
    exact i.2 ⟨r,ht⟩
  change assembleCandidateColumns a b i.1 = assembleCandidateColumns (fun _ => false) b i.1
  rw [← ht]
  simp [hn]

private theorem cvqcPrivate5_outsideReconstruction (a : Qubits 42) (b : Qubits 3)
    (h : cvqcPrivate5_secondInOutside b = fun i : OutsideSelection firstCandidateAddress => a i.1) :
    assembleCandidateColumns (nativeLogicalColumn 0 a) b = a := by
  funext i
  obtain ⟨⟨r,j⟩,rfl⟩ := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).surjective i
  change assembleCandidateColumns (nativeLogicalColumn 0 a) b (transversalAddress j r) =
    a (transversalAddress j r)
  by_cases h0 : j = 0
  · subst j
    rw [cvqcPrivate5_assemble_at_address, if_pos rfl]
    rfl
  · have hi : transversalAddress j r ∉ Set.range firstCandidateAddress := by
      rintro ⟨s,e⟩
      have h' := congrArg (fun p : Fin 3 × Fin 14 => p.2) (finProdFinEquiv.injective e)
      exact h0 h'.symm
    have h' := cvqcPrivate5_restrictAssembledOutside (nativeLogicalColumn 0 a) b
    rw [h] at h'
    exact congrFun h' ⟨transversalAddress j r,hi⟩

private theorem cvqcPrivate5_decodedColumns_product {Ref : Type*} (η : Ref → ℂ) :
    decodedColumns cvqcPrivate5_nativeMagicColumn cvqcPrivate5_nativeMagicColumn η =
      fun b r => (cvqcPrivate5_nativeMagicColumn ((selectedRegister firstCandidateAddress Bool b).1) * η r) *
        cvqcPrivate5_outsideCandidate ((selectedRegister firstCandidateAddress Bool b).2) := by
  funext a r
  let good := decoderPlusZeros a ∧ decoderZZeros a
  have hSelected : (selectedRegister firstCandidateAddress Bool a).1 = nativeLogicalColumn 0 a := rfl
  rw [hSelected]
  change (if good then _ else _) =
    (cvqcPrivate5_nativeMagicColumn (nativeLogicalColumn 0 a) * η r) *
      cvqcPrivate5_outsideCandidate (fun i : OutsideSelection firstCandidateAddress => a i.1)
  by_cases ha : good
  · rw [if_pos ha]
    have hE := cvqcPrivate5_restrictAssembledOutside (nativeLogicalColumn 0 a) (nativeLogicalColumn 1 a)
    rw [cvqcPrivate5_recover_assembled a ha] at hE
    rw [hE, cvqcPrivate5_outsideCandidate_on]
    ring
  · rw [if_neg ha, cvqcPrivate5_outsideCandidate_off, mul_zero]
    intro b hb
    have hE := cvqcPrivate5_outsideReconstruction a b hb
    apply ha
    dsimp only [good]
    rw [← hE]
    exact ⟨cvqcPrivate5_assemble_plus_zero _ _,cvqcPrivate5_assemble_z_zero _ _⟩

/-- Trace thirty-nine physical ciphertexts in the actual decoder output and
retain the first magic triple with precisely its three final verifier keys. -/
theorem traceDecodedSecondAndAncillas {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 42) (η : Ref → ℂ) (a a' : RegisterBasis v 3) (r s : Ref) :
    let C := encodeRegister v 42 π k (decodedColumns cvqcPrivate5_nativeMagicColumn cvqcPrivate5_nativeMagicColumn η)
    let e := (selectedRegister firstCandidateAddress (Report v)).symm
    (∑ o, C (e (a,o)) r * star (C (e (a',o)) s)) =
      (authenticatedMagicColumn π (k ∘ firstCandidateAddress) a * η r) *
        star (authenticatedMagicColumn π (k ∘ firstCandidateAddress) a' * η s) := by
  dsimp only
  rw [cvqcPrivate5_decodedColumns_product]
  have h := traceOutsideSelection firstCandidateAddress π k
    (fun b t => cvqcPrivate5_nativeMagicColumn b * η t) cvqcPrivate5_outsideCandidate cvqcPrivate5_outsideCandidate_weight a a' r s
  have hCipher (x : RegisterBasis v 3) (t : Ref) :
      encodeRegister v 3 π (k ∘ firstCandidateAddress) (fun b q => cvqcPrivate5_nativeMagicColumn b * η q) x t =
        authenticatedMagicColumn π (k ∘ firstCandidateAddress) x * η t := by
    unfold authenticatedMagicColumn cvqcPrivate5_nativeMagicColumn
    unfold encodeRegister
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp only [hCipher] at h
  exact h


/-- The exact authenticated decoder suffix has total accepted physical
weight one, before tracing its normalized discarded ciphertexts. -/
theorem honestDecoderAcceptedWeight {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : Fin 3 × Fin 14 → Pad (Positions v) × Pad (Positions v)) (k : RegisterKeys v 42) :
    let inner := runThreeBlockCnotKeys outerDecoderGates k
    let P : HonestAuthenticatedSchedule v 42 Unit π decoderHWord := decoderHSchedule π keys
    let init := runThreeBlockCnot outerDecoderGates (encodeRegister v 42 π k (fun a (r : Unit) =>
      let p := transversalBasis a
      PauliBinary.sign (parity p.1 p.2.1 p.2.2) *
        encodeThree (fun _ (_ : Unit) => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 6) p r))
    (∑ raw, (P.runPhysical raw inner init).elim 0
      (fun out => ∑ a, ‖out.2 a ()‖ ^ 2)) = 1 := by
  dsimp only
  let P : HonestAuthenticatedSchedule v 42 Unit π decoderHWord := decoderHSchedule π keys
  let key := runThreeBlockCnotKeys outerDecoderGates k
  refine (Finset.sum_congr rfl (fun raw _ => ?_)).trans (P.traceWeight_sum key)
  have h := decoderCnotThenH_factor π keys k (fun _ : Unit => 1) raw 1
  simp only [one_smul, one_mul, mul_one] at h
  rw [h]
  change ((P.frameTrace raw key).map _).elim 0 _ = _
  cases hd : P.frameTrace raw key with
  | none => rfl
  | some z =>
    simp only [Option.map_some, Option.elim_some, Pi.smul_apply, smul_eq_mul,
      norm_mul, mul_pow, ← Finset.mul_sum, encodeRegister_total_weight,
      decodedMagicPair_weight, mul_one, acceptedTraceWeight]

/-- At the literal split of the decoded ciphertext, the first candidate
and its coherent reference are tensor-separated from a normalized discarded
register. -/
theorem decodedCipher_selected_factor {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 42) (η : Ref → ℂ) :
    ∃ outside : (OutsideSelection firstCandidateAddress → Report v) → ℂ,
      (∑ o, ‖outside o‖ ^ 2) = 1 ∧
      ∀ (a : RegisterBasis v 3) (o : OutsideSelection firstCandidateAddress → Report v) (r : Ref),
        encodeRegister v 42 π k (decodedColumns cvqcPrivate5_nativeMagicColumn cvqcPrivate5_nativeMagicColumn η)
          ((selectedRegister firstCandidateAddress (Report v)).symm (a,o)) r =
          (authenticatedMagicColumn π (k ∘ firstCandidateAddress) a * η r) * outside o := by
  refine ⟨encodeOutsideSelection firstCandidateAddress π k cvqcPrivate5_outsideCandidate, ?_, ?_⟩
  · exact (encodeOutsideSelection_weight firstCandidateAddress π k cvqcPrivate5_outsideCandidate).trans cvqcPrivate5_outsideCandidate_weight
  · intro a o r
    rw [cvqcPrivate5_decodedColumns_product, encodeRegister_selected_product firstCandidateAddress π k
      (fun b t => cvqcPrivate5_nativeMagicColumn b * η t) cvqcPrivate5_outsideCandidate a o r]
    congr 1
    unfold authenticatedMagicColumn cvqcPrivate5_nativeMagicColumn encodeRegister
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TriorthogonalNativeClifford


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer CCZInjection HonestSourceEval UnaryTupleArithmetic

/-- A fixed operation on one coordinate of the placed ciphertext packets. -/
structure PacketGate (roles : ℕ) where
  width : ℕ
  operands : Fin width ↪ Fin roles
  instruction : Instr width

def PacketGate.cnot {roles : ℕ} (operands : Fin 2 ↪ Fin roles) : PacketGate roles :=
  ⟨2, operands, .cnot 0 1 (by decide)⟩

def PacketGate.hadamard {roles : ℕ} (wire : Fin roles) : PacketGate roles :=
  ⟨1, ⟨fun _ => wire, fun a b _ => Subsingleton.elim a b⟩, .h 0⟩

def placedPacketColumn {roles n ambient : ℕ} (place : Fin roles × Fin n ↪ Fin ambient) (i : Fin n) :
    Fin roles ↪ Fin ambient :=
  ⟨fun r => place (r,i), fun _ _ h => congrArg Prod.fst (place.injective h)⟩

def PacketGate.job {roles n ambient : ℕ} (op : PacketGate roles)
    (place : Fin roles × Fin n ↪ Fin ambient) (i : Fin n) : CircuitTemplate ambient :=
  ⟨op.width, op.operands.trans (placedPacketColumn place i), [[op.instruction]]⟩

/-- The columns hold the actual original physical addresses. The same table
drives every gate operand and every measured coordinate. -/
def packetColumns {roles n ambient : ℕ} (place : Fin roles × Fin n ↪ Fin ambient) : Str :=
  tup (List.ofFn fun i : Fin n => wireList (List.ofFn (placedPacketColumn place i)))

private theorem cvqcPrivate6_packetGateRows_polytime {roles : ℕ} (op : PacketGate roles) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {n ambient : ℕ} (place : Fin roles × Fin n ↪ Fin ambient),
        f (packetColumns place) = tup (List.ofFn fun i => (op.job place i).input) := by
  choose field hField hF using (fun r : Fin roles => tupField_polytime r)
  let operands (w : Str) := tup (List.ofFn fun j => field (op.operands j) w)
  have hOperands : PolyTimeComputable operands := by
    have h := tuple_polytime (List.ofFn (field ∘ op.operands)) (fun f hf => by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
      exact hField (op.operands j))
    simpa only [operands, List.map_ofFn, Function.comp_def] using h
  let code := encCirc [[op.instruction]]
  let frame (w : Str) := w ++ selfDelim code
  let row (w : Str) := selfDelim (frame (selfDelim (operands w)))
  have hFrame : PolyTimeComputable frame := by
    have h : StringTransducers.rewriteBits [] (selfDelim code) (fun b => [b]) = frame := by
      funext w
      simp [StringTransducers.rewriteBits,frame]
    rw [← h]
    exact StringTransducers.rewriteBits_polytime ..
  have hRow : PolyTimeComputable row := StringTransducers.selfDelim_polytime.comp
    (hFrame.comp (StringTransducers.selfDelim_polytime.comp hOperands))
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime hRow
  refine ⟨f,hf,?_⟩
  intro n ambient place
  have hAt (i : Fin n) : row (wireList (List.ofFn (placedPacketColumn place i))) = selfDelim (op.job place i).input := by
    let a (r : Fin roles) := unary (placedPacketColumn place i r).val
    have hW : wireList (List.ofFn (placedPacketColumn place i)) = tup (List.ofFn a) := by
      simp only [wireList,List.map_ofFn,Function.comp_def,a]
    have hO : operands (tup (List.ofFn a)) = wireList (List.ofFn (op.job place i).wires) := by
      simp only [operands, hF, wireList, List.map_ofFn, Function.comp_def]
      rfl
    change selfDelim (frame (selfDelim (operands (wireList (List.ofFn (placedPacketColumn place i)))))) = _
    rw [hW,hO]
    simp only [frame,code,CircuitTemplate.input,PacketGate.job,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [packetColumns,h]
  simpa only [tup,List.ofFn_eq_map,List.flatMap_map] using
    (List.flatMap_congr (l := List.finRange n) (fun i _ => hAt i))

private theorem cvqcPrivate6_packetGateWord_polytime {roles : ℕ} (ops : List (PacketGate roles)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {n ambient : ℕ} (place : Fin roles × Fin n ↪ Fin ambient),
        f (packetColumns place) = tup ((ops.flatMap fun op => List.ofFn (op.job place)).map CircuitTemplate.input) := by
  induction ops with
  | nil =>
    refine ⟨StringTransducers.rewriteBits [] [] (fun _ => []), StringTransducers.rewriteBits_polytime .., ?_⟩
    intro n ambient place
    simp [StringTransducers.rewriteBits,tup]
  | cons op ops ih =>
    obtain ⟨first,hFirst,hf⟩ := cvqcPrivate6_packetGateRows_polytime op
    obtain ⟨rest,hRest,hr⟩ := ih
    refine ⟨fun w => first w ++ rest w,hFirst.append hRest,?_⟩
    intro n ambient place
    simp only [hf,hr,List.flatMap_cons,List.map_append,tup,List.flatMap_append,List.map_ofFn,Function.comp_def]

private theorem cvqcPrivate6_packetReadout_polytime {roles : ℕ} (reads : List (Fin roles)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {n ambient : ℕ} (place : Fin roles × Fin n ↪ Fin ambient),
        f (packetColumns place) = wireList (reads.flatMap fun r => List.ofFn fun i : Fin n => place (r,i)) := by
  induction reads with
  | nil =>
    refine ⟨StringTransducers.rewriteBits [] [] (fun _ => []), StringTransducers.rewriteBits_polytime .., ?_⟩
    intro n ambient place
    simp [StringTransducers.rewriteBits,wireList,tup]
  | cons read reads ih =>
    obtain ⟨field,hField,hf⟩ := tupField_polytime read
    obtain ⟨first,hFirst,hMap⟩ := StackMachineComposition.TupleMap.map_polytime
      (StringTransducers.selfDelim_polytime.comp hField)
    obtain ⟨rest,hRest,hr⟩ := ih
    refine ⟨fun w => first w ++ rest w,hFirst.append hRest,?_⟩
    intro n ambient place
    have hAt (i : Fin n) : field (wireList (List.ofFn (placedPacketColumn place i))) = unary (place (read,i)).val := by
      change field (tup ((List.ofFn (placedPacketColumn place i)).map fun a => unary a.val)) = _
      rw [List.map_ofFn]
      exact hf (fun r => unary (placedPacketColumn place i r).val)
    change first (packetColumns place) ++ rest (packetColumns place) = _
    rw [hr,packetColumns,hMap]
    rw [List.ofFn_eq_map,List.flatMap_map]
    have hWord : (List.finRange n).flatMap (fun i => selfDelim (field (wireList (List.ofFn (placedPacketColumn place i))))) =
        (List.finRange n).flatMap (fun i => selfDelim (unary (place (read,i)).val)) :=
      List.flatMap_congr (fun i _ => congrArg selfDelim (hAt i))
    change ((List.finRange n).flatMap (fun i => selfDelim (field (wireList (List.ofFn (placedPacketColumn place i)))))) ++ _ = _
    rw [hWord]
    simp only [List.ofFn_eq_map,tup,List.flatMap_map,Function.comp_def,
      List.flatMap_cons,wireList,List.map_append,List.map_map,List.flatMap_append]

/-- Exactly one aligned gate group is placed before the next group. Readout
addresses are emitted packet by packet in the order the verifier expects. -/
def packetCliffordEval {roles n ambient : ℕ} (ops : List (PacketGate roles)) (reads : List (Fin roles))
    (place : Fin roles × Fin n ↪ Fin ambient) : EvalCircuit :=
  let jobs := ops.flatMap fun op => List.ofFn (op.job place)
  ⟨ambient,singletonLayers (jobs.map CircuitTemplate.instantiated).flatten,
    reads.flatMap fun r => List.ofFn fun i : Fin n => place (r,i)⟩

theorem packetCliffordEval_reportLength {roles n ambient : ℕ} (ops : List (PacketGate roles)) (reads : List (Fin roles))
    (place : Fin roles × Fin n ↪ Fin ambient) : (packetCliffordEval ops reads place).outW.length = reads.length*n := by
  simp [packetCliffordEval,List.length_flatMap,List.sum_replicate,Nat.mul_comm]

private theorem cvqcPrivate6_flattenSingletonMap {α β : Type*} (f : α → β) (l : List α) :
    (l.map fun a => [f a]).flatten = l.map f := by
  induction l with
  | nil => rfl
  | cons a tail ih => simp only [List.map_cons,List.flatten_cons,List.singleton_append,ih]

theorem packetCliffordEval_circuit {roles n ambient : ℕ} (ops : List (PacketGate roles)) (reads : List (Fin roles))
    (place : Fin roles × Fin n ↪ Fin ambient) :
    (packetCliffordEval ops reads place).circ = ops.flatMap fun op => List.ofFn fun i =>
      [Steane.embedInstr (op.operands.trans (placedPacketColumn place i)) op.instruction] := by
  have hColumn (op : PacketGate roles) : ((List.ofFn (op.job place)).map CircuitTemplate.instantiated).flatten =
      List.ofFn fun i => [Steane.embedInstr (op.operands.trans (placedPacketColumn place i)) op.instruction] := by
    simp only [List.ofFn_eq_map,List.map_map,Function.comp_def,
      CircuitTemplate.instantiated,PacketGate.job,Steane.embedCircuit,List.map_cons,List.map_nil,
      cvqcPrivate6_flattenSingletonMap]
  have hLayers (cs : Layered ambient) (h : ∀ l ∈ cs, l.length = 1) : singletonLayers cs = cs := by
    unfold singletonLayers
    induction cs with
    | nil => rfl
    | cons l cs ih =>
      have hl := h l List.mem_cons_self
      obtain ⟨g,hg⟩ := List.length_eq_one_iff.mp hl
      rw [hg,List.flatten_cons,List.singleton_append,List.map_cons,
        ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]
  have hWords : ((ops.flatMap fun op => List.ofFn (op.job place)).map CircuitTemplate.instantiated).flatten =
      ops.flatMap fun op => List.ofFn fun i =>
        [Steane.embedInstr (op.operands.trans (placedPacketColumn place i)) op.instruction] := by
    induction ops with
    | nil => rfl
    | cons op tail ih => simp only [List.flatMap_cons,List.map_append,List.flatten_append,hColumn,ih]
  change singletonLayers ((ops.flatMap fun op => List.ofFn (op.job place)).map CircuitTemplate.instantiated).flatten = _
  rw [hWords,hLayers]
  intro l hl
  obtain ⟨op,_,he⟩ := List.mem_flatMap.mp hl
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
  rfl

theorem packetCliffordEval_sizes {roles n ambient : ℕ} (ops : List (PacketGate roles)) (reads : List (Fin roles))
    (place : Fin roles × Fin n ↪ Fin ambient) :
    (packetCliffordEval ops reads place).circ.flatten.length = ops.length*n ∧
      (packetCliffordEval ops reads place).outW.length = reads.length*n := by
  constructor
  · rw [packetCliffordEval_circuit]
    let column (op : PacketGate roles) : Layered ambient := List.ofFn fun i =>
      [Steane.embedInstr (op.operands.trans (placedPacketColumn place i)) op.instruction]
    change (ops.flatMap column).flatten.length = ops.length*n
    induction ops with
    | nil => simp only [List.flatMap_nil,List.flatten_nil,List.length_nil,Nat.zero_mul]
    | cons op tail ih =>
      simp only [List.flatMap_cons,List.flatten_append,List.length_append,ih,List.length_cons,Nat.succ_mul]
      rw [show (column op).flatten.length = n by
        simp only [column,List.ofFn_eq_map,cvqcPrivate6_flattenSingletonMap,List.length_map,List.length_finRange]]
      exact Nat.add_comm _ _
  · change (reads.flatMap fun r => List.ofFn fun i : Fin n => place (r,i)).length = reads.length*n
    induction reads with
    | nil => simp
    | cons r tail ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_ofFn,ih,List.length_cons,Nat.succ_mul]
      exact Nat.add_comm _ _

theorem packetCliffordEval_polytime {roles : ℕ} (ops : List (PacketGate roles)) (reads : List (Fin roles)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {n ambient : ℕ} (place : Fin roles × Fin n ↪ Fin ambient),
        f (tup [unary ambient,packetColumns place]) = (packetCliffordEval ops reads place).encode := by
  obtain ⟨jobs,hJobs,hj⟩ := cvqcPrivate6_packetGateWord_polytime ops
  obtain ⟨compile,hCompile,hc⟩ := instantiateCircuitTemplates_polytime
  obtain ⟨report,hReport,hr⟩ := cvqcPrivate6_packetReadout_polytime reads
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let circ := compile ∘ jobs ∘ field 1
  let out := report ∘ field 1
  refine ⟨fun w => tup [field 0 w,circ w,out w],?_,?_⟩
  · apply tuple_polytime [field 0,circ,out]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 0
    · exact hCompile.comp (hJobs.comp (hField 1))
    · exact hReport.comp (hField 1)
  intro n ambient place
  let w := tup [unary ambient,packetColumns place]
  change tup [field 0 w,compile (jobs (field 1 w)),report (field 1 w)] = _
  rw [show field 0 w = unary ambient from hF 0 ![unary ambient,packetColumns place],
    show field 1 w = packetColumns place from hF 1 ![unary ambient,packetColumns place],hj,hc,hr]
  rfl

def syndromeXReadSites : List (Fin 78) :=
  (List.finRange 3).flatMap fun r => List.ofFn (syndromeXSite r)

def syndromeZReadSites : List (Fin 78) :=
  (List.finRange 3).flatMap fun r => List.ofFn (syndromeZSite r)

/-- The literal syndrome CNOTs precede all X basis rotations. The raw report
contains the nine X ancilla packets followed by the 27 Z ancilla packets. -/
def nativeSyndromeGateWord : List (PacketGate 78) :=
  syndromeCNOTWord.map PacketGate.cnot ++ syndromeXReadSites.map PacketGate.hadamard

set_option maxRecDepth 70000 in
set_option maxHeartbeats 5000000 in
theorem nativeSyndromeGateWord_length : nativeSyndromeGateWord.length = 195 := by decide

set_option maxRecDepth 70000 in
set_option maxHeartbeats 5000000 in
theorem outerDecoderWord_length : (threeBlockCNOTWord outerDecoderGates).length = 177 := by decide

def nativeSyndromeEval {n ambient : ℕ} (place : Fin 78 × Fin n ↪ Fin ambient) : EvalCircuit :=
  packetCliffordEval nativeSyndromeGateWord (syndromeXReadSites ++ syndromeZReadSites) place

theorem nativeSyndromeEval_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (place : Fin 78 × Fin n ↪ Fin ambient),
      f (tup [unary ambient,packetColumns place]) = (nativeSyndromeEval place).encode :=
  packetCliffordEval_polytime _ _

/-- The outer CNOT decoder is a gate-only command. The later authenticated
Hadamards keep their separate Bell measurement rounds. -/
def nativeOuterDecoderEval {n ambient : ℕ} (place : Fin 42 × Fin n ↪ Fin ambient) : EvalCircuit :=
  packetCliffordEval ((threeBlockCNOTWord outerDecoderGates).map PacketGate.cnot) [] place

theorem nativeOuterDecoderEval_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (place : Fin 42 × Fin n ↪ Fin ambient),
      f (tup [unary ambient,packetColumns place]) = (nativeOuterDecoderEval place).encode :=
  packetCliffordEval_polytime _ _

/-- The node begins with the actual reversed CNOT word on its fresh data
packets before any of the fourteen injected CCZ uses. -/
def nativeOuterEncoderEval {n ambient : ℕ} (place : Fin 42 × Fin n ↪ Fin ambient) : EvalCircuit :=
  packetCliffordEval ((threeBlockCNOTWord outerEncoderGates).map PacketGate.cnot) [] place

theorem outerEncoderWord_length : (threeBlockCNOTWord outerEncoderGates).length = 177 := by
  have hCount (gs : List OuterCnot) : (threeBlockCNOTWord gs).length = 3*gs.length := by
    simp [threeBlockCNOTWord,Nat.succ_mul]
    omega
  rw [hCount,outerEncoderGates,List.length_reverse,← hCount,outerDecoderWord_length]

theorem packetCliffordEval_gateLength {roles n ambient : ℕ} (ops : List (PacketGate roles)) (reads : List (Fin roles))
    (place : Fin roles × Fin n ↪ Fin ambient) : (packetCliffordEval ops reads place).circ.flatten.length = ops.length*n := by
  rw [packetCliffordEval_circuit]
  let word (op : PacketGate roles) : List (List (Instr ambient)) := List.ofFn fun i =>
    [Steane.embedInstr (op.operands.trans (placedPacketColumn place i)) op.instruction]
  change (ops.flatMap word).flatten.length = ops.length*n
  have hWord (op : PacketGate roles) : (word op).flatten.length = n := by
    unfold word
    rw [List.length_flatten,List.ofFn_eq_map,List.map_map]
    simp [Function.comp_def,List.sum_replicate]
  induction ops with
  | nil => simp only [List.flatMap_nil,List.flatten_nil,List.length_nil,zero_mul]
  | cons op rest ih =>
    rw [List.flatMap_cons,List.flatten_append,List.length_append,ih,hWord,List.length_cons,Nat.succ_mul,Nat.add_comm]

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeTreePlacement


set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.TriorthogonalCCZ

open Distillation

namespace CCZNodeAuxPacket

private theorem cvqcPrivate7_decoderH_injective : Function.Injective (fun g : Fin 11 => decoderH g 1) := by
  intro i j h
  simp only [decoderH,hadamard,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq, and_true] at h
  exact Sum.inr.inj (hadamardRoster.injective h)

private theorem cvqcPrivate7_useOutput_ne_decoderH (member : Fin 3 → Bool) (i : Fin 14) (r : Fin 3) (g : Fin 11) :
    useOutput member i r ≠ decoderH g 1 := by
  fin_cases r
  · exact fun e => by cases e
  · exact fun e => by cases e
  · exact useH_ne_decoderH i 3 g 1 1

/-- The literal eleven-H suffix updates exactly the coordinates of the
ordered decoder list. Every other address is the original use output. -/
def decoderPacket (member : Fin 14 → Fin 3 → Bool) (p : Fin 3 × Fin 14) : CCZNodeAuxPacket :=
  if h : decoderHadamards.idxOf p < 11 then decoderH ⟨decoderHadamards.idxOf p,h⟩ 1
  else useOutput (member p.2) p.2 p.1

theorem decoderPacket_atH (member : Fin 14 → Fin 3 → Bool) (g : Fin 11) :
    decoderPacket member (decoderHadamardWire g) = decoderH g 1 := by
  have h : decoderHadamards.idxOf (decoderHadamardWire g) = g.val :=
    decoderHadamards_nodup.idxOf_getElem g.val g.isLt
  simp only [decoderPacket,h,dif_pos g.isLt,Fin.eta]

theorem decoderPacket_injective (member : Fin 14 → Fin 3 → Bool) : Function.Injective (decoderPacket member) := by
  intro p q h
  unfold decoderPacket at h
  split at h <;> split at h
  · rename_i hp hq
    have e := congrArg Fin.val (cvqcPrivate7_decoderH_injective h)
    exact (List.getElem_idxOf hp).symm.trans ((congrArg decoderHadamardWire (Fin.ext e)).trans (List.getElem_idxOf hq))
  · exact (cvqcPrivate7_useOutput_ne_decoderH (member q.2) q.2 q.1 _ h.symm).elim
  · exact (cvqcPrivate7_useOutput_ne_decoderH (member p.2) p.2 p.1 _ h).elim
  · exact useOutput_injective member h

/-- The first decoded logical output in each of the three paper rows. -/
def retained (member : Fin 14 → Fin 3 → Bool) (r : Fin 3) : CCZNodeAuxPacket := decoderPacket member (r,0)

theorem retained_first (member : Fin 14 → Fin 3 → Bool) :
    retained member 0 = upper 0 1 (member 0 1) 0 := rfl

theorem retained_second (member : Fin 14 → Fin 3 → Bool) :
    retained member 1 = upper 0 2 (member 0 2) 0 := rfl

theorem retained_third (member : Fin 14 → Fin 3 → Bool) :
    retained member 2 = decoderH 9 1 := rfl

theorem retained_atFirstCandidate (member : Fin 14 → Fin 3 → Bool) (r : Fin 3) :
    decoderPacket member ((finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm (firstCandidateAddress r)) =
      retained member r := by
  change decoderPacket member (finProdFinEquiv.symm (finProdFinEquiv (r,0))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem retained_injective (member : Fin 14 → Fin 3 → Bool) : Function.Injective (retained member) :=
  fun _ _ h => congrArg Prod.fst (decoderPacket_injective member h)

end CCZNodeAuxPacket

abbrev CCZPublicMembers (depth : ℕ) := CCZTreeNode depth → Fin 14 → Fin 3 → Bool

namespace CCZTreeNode

variable {depth : ℕ}

/-- One newly retained triple, already resident on the actual final
physical endpoints of the independently addressed node. -/
def retainedPacket (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (r : Fin 3) : CCZTreePacket depth :=
  .inr (node,CCZNodeAuxPacket.retained (member node) r)

/-- The original source of the magic operand of a use call. At the
bottom level it is the selected leaf. Otherwise its address is exactly
the earlier child's first decoded output, with no copying or reloading. -/
def childPacket (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14) (r : Fin 3) :
    CCZTreePacket depth :=
  if h : node.1.val+1 < depth then (node.childNode i h).retainedPacket member r
  else .inl (node.childLeaf i (by have := node.1.isLt; omega),r)

theorem childPacket_node (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14) (r : Fin 3)
    (h : node.1.val+1 < depth) : node.childPacket member i r = (node.childNode i h).retainedPacket member r :=
  dif_pos h

theorem childPacket_leaf (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14) (r : Fin 3)
    (h : node.1.val+1 = depth) : node.childPacket member i r = .inl (node.childLeaf i h,r) :=
  dif_neg (by omega)

theorem childPacket_injective (node : CCZTreeNode depth) (member : CCZPublicMembers depth) :
    Function.Injective (fun p : Fin 14 × Fin 3 => node.childPacket member p.1 p.2) := by
  rintro ⟨i,r⟩ ⟨j,s⟩ he
  by_cases h : node.1.val+1 < depth
  · simp only [childPacket_node _ _ _ _ h,retainedPacket,Sum.inr.injEq,Prod.mk.injEq] at he
    have hij := node.childNode_injective h he.1
    subst j
    exact Prod.ext rfl (CCZNodeAuxPacket.retained_injective _ he.2)
  · have h' : node.1.val+1 = depth := by have := node.1.isLt; omega
    simp only [childPacket_leaf _ _ _ _ h',Sum.inl.injEq,Prod.mk.injEq] at he
    exact Prod.ext (node.childLeaf_injective h' he.1) he.2

theorem childPacket_ne_fresh (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) (r : Fin 3) (a : CCZNodeAuxPacket) : node.childPacket member i r ≠ .inr (node,a) := by
  intro he
  by_cases h : node.1.val+1 < depth
  · simp only [childPacket_node _ _ _ _ h,retainedPacket,Sum.inr.injEq,Prod.mk.injEq] at he
    have hh := congrArg (fun p : CCZTreeNode depth => p.1.val) he.1
    change node.1.val+1 = node.1.val at hh
    omega
  · have h' : node.1.val+1 = depth := by have := node.1.isLt; omega
    rw [childPacket_leaf _ _ _ _ h'] at he
    cases he

/-- The actual initial six wires of a Section 10 use invocation. The
three magic roles use the earlier child's retained physical output,
and the three data roles start at the node's outer-code packets. -/
def useInputPacket (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14) :
    Fin 6 ↪ CCZTreePacket depth where
  toFun w := match (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm w with
    | .inl r => node.childPacket member i r
    | .inr r => .inr (node,CCZNodeAuxPacket.outer r i)
  inj' := by
    intro w z he
    let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
    apply E.symm.injective
    change (match E.symm w with
      | .inl r => node.childPacket member i r
      | .inr r => Sum.inr (node,CCZNodeAuxPacket.outer r i)) =
      (match E.symm z with
      | .inl r => node.childPacket member i r
      | .inr r => Sum.inr (node,CCZNodeAuxPacket.outer r i)) at he
    cases hw : E.symm w with
    | inl a =>
      cases hz : E.symm z with
      | inl b =>
        rw [hw,hz] at he
        have hh : (i,a) = (i,b) := node.childPacket_injective member he
        exact congrArg Sum.inl (congrArg Prod.snd hh)
      | inr b =>
        rw [hw,hz] at he
        exact (node.childPacket_ne_fresh member i a _ he).elim
    | inr a =>
      cases hz : E.symm z with
      | inl b =>
        rw [hw,hz] at he
        exact (node.childPacket_ne_fresh member i b _ he.symm).elim
      | inr b =>
        rw [hw,hz] at he
        simpa only [CCZNodeAuxPacket.outer,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq,true_and,and_true] using he

/-- The independently addressed syndrome roster in exactly the public
78-role layout of the verified native Clifford compiler. -/
def syndromePacket (node : CCZTreeNode depth) (member : CCZPublicMembers depth) : Fin 78 ↪ CCZTreePacket depth where
  toFun w := .inr (node, match syndromeSites.symm w with
    | .inl (r,i) => CCZNodeAuxPacket.useOutput (member node i) i r
    | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
    | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c)
  inj' := by
    intro a b h
    apply syndromeSites.symm.injective
    have h' := congrArg Prod.snd (Sum.inr.inj h)
    change (match syndromeSites.symm a with
      | .inl (r,i) => CCZNodeAuxPacket.useOutput (member node i) i r
      | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
      | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c) =
      (match syndromeSites.symm b with
      | .inl (r,i) => CCZNodeAuxPacket.useOutput (member node i) i r
      | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
      | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c) at h'
    rcases ha : syndromeSites.symm a with ⟨r,i⟩ | (⟨r,i⟩ | ⟨r,i⟩) <;>
      rcases hb : syndromeSites.symm b with ⟨s,j⟩ | (⟨s,j⟩ | ⟨s,j⟩) <;> simp only [ha,hb] at h'
    all_goals try first | exact congrArg Sum.inl (CCZNodeAuxPacket.useOutput_injective (member node) h') |
      simpa [CCZNodeAuxPacket.checkX,CCZNodeAuxPacket.checkZ] using h'
    all_goals first | fin_cases r <;> cases h' | fin_cases s <;> cases h'

/-- The physical 42-row inverse CNOT decoder starts on the same 42
surviving data packets that were used by the preceding syndrome. -/
def decoderInputPacket (node : CCZTreeNode depth) (member : CCZPublicMembers depth) : Fin 42 ↪ CCZTreePacket depth :=
  ((finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm.toEmbedding.trans
    ⟨fun p => syndromeDataSite p.1 p.2,fun _ _ h => Sum.inl.inj (syndromeSites.injective h)⟩).trans
    (node.syndromePacket member)

theorem decoderInputPacket_at (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14) (r : Fin 3) :
    node.decoderInputPacket member (transversalAddress i r) = node.syndromePacket member (syndromeDataSite r i) := by
  change node.syndromePacket member (syndromeDataSite (finProdFinEquiv.symm (finProdFinEquiv (r,i))).1
    (finProdFinEquiv.symm (finProdFinEquiv (r,i))).2) = _
  rw [Equiv.symm_apply_apply]

/-- Lift original packet roles into physical qubit addresses using the
same global injection for selected leaves and independently named ancillas. -/
def placePackets {roles width ambient : ℕ} (rolesAt : Fin roles ↪ CCZTreePacket depth)
    (place : CCZTreePacket depth × Fin width ↪ Fin ambient) : Fin roles × Fin width ↪ Fin ambient :=
  (rolesAt.prodMap (Function.Embedding.refl _)).trans place

end CCZTreeNode

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TriorthogonalNativePacketRows


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The handoff stores the ordered coordinates of each authenticated packet
together. Keep that packet order on input to the column compiler. -/
def packetRows {roles n ambient : ℕ} (place : Fin roles × Fin n ↪ Fin ambient) : Str :=
  tup (List.ofFn fun r : Fin roles => wireList (List.ofFn fun i : Fin n => place (r,i)))

theorem packetColumnsFromRows_polytime (roles : ℕ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {n ambient : ℕ} (place : Fin roles × Fin n ↪ Fin ambient),
        f (tup [packetRows place,unary n]) = packetColumns place := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun r : Fin roles => tupField_polytime r)
  let address (r : Fin roles) (w : Str) := lookup (tup [pair 1 w,field r (pair 0 w)])
  have hAddress (r : Fin roles) : PolyTimeComputable (address r) :=
    hLookup.comp ((hPair 1).tup2 ((hField r).comp (hPair 0)))
  let column (w : Str) := tup (List.ofFn fun r => address r w)
  have hColumn : PolyTimeComputable column := by
    have h := tuple_polytime (List.ofFn address) (fun f hf => by
      obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hf
      exact hAddress r)
    simpa only [column,List.map_ofFn,Function.comp_def] using h
  obtain ⟨f,hf,h⟩ := NativeTemplateStream.indexedRows_polytime (StringTransducers.selfDelim_polytime.comp hColumn)
  refine ⟨f,hf,?_⟩
  intro n ambient place
  let wires (r : Fin roles) := List.ofFn fun i : Fin n => unary (place (r,i)).val
  have hRows : packetRows place = tup (List.ofFn fun r => tup (wires r)) := by
    simp only [packetRows,wireList,List.map_ofFn,Function.comp_def,wires]
  have hAt (i : Fin n) : column (tup [packetRows place,unary i.val]) =
      wireList (List.ofFn (placedPacketColumn place i)) := by
    let w := tup [packetRows place,unary i.val]
    have hOne (r : Fin roles) : address r w = unary (place (r,i)).val := by
      change lookup (tup [pair 1 w,field r (pair 0 w)]) = _
      rw [show pair 0 w = packetRows place from hP 0 ![packetRows place,unary i.val],
        show pair 1 w = unary i.val from hP 1 ![packetRows place,unary i.val],hRows,hF]
      have hi : i.val < (wires r).length := by simp [wires]
      rw [hl _ _ hi]
      simp only [wires,List.getElem_ofFn]
    change tup (List.ofFn fun r => address r w) = _
    simp only [hOne,wireList,List.map_ofFn,Function.comp_def]
    rfl
  rw [h,← TicketRows.finRange_values,List.flatMap_map]
  change (List.finRange n).flatMap (fun i => selfDelim (column (tup [packetRows place,unary i.val]))) = _
  rw [List.flatMap_congr (fun i _ => congrArg selfDelim (hAt i))]
  simp only [packetColumns,tup,List.ofFn_eq_map,List.flatMap_map]

/-- Compile the original placed packet rows to the fixed-width command
consumed by the shared prover. The same public limits determine padding. -/
theorem packetCliffordProgramFromRows_polytime {roles : ℕ} (ops : List (PacketGate roles))
    (reads : List (Fin roles)) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (place : Fin roles × Fin n ↪ Fin ambient) (gates reports : ℕ),
      ops.length*n ≤ gates → reads.length*n ≤ reports →
      f (tup [unary ambient,unary gates,unary reports,packetRows place,unary n]) =
        NativeProgramEncoding.evalProgram ambient gates reports (packetCliffordEval ops reads place) le_rfl := by
  obtain ⟨columns,hColumns,hc⟩ := packetColumnsFromRows_polytime roles
  obtain ⟨compile,hCompile,he⟩ := packetCliffordEval_polytime ops reads
  obtain ⟨program,hProgram,hp⟩ := NativeProgramEncoding.evalProgram_polytime
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let wires (w : Str) := columns (tup [field 3 w,field 4 w])
  have hWires : PolyTimeComputable wires := hColumns.comp ((hField 3).tup2 (hField 4))
  let circuit (w : Str) := compile (tup [field 0 w,wires w])
  have hCircuit : PolyTimeComputable circuit := hCompile.comp ((hField 0).tup2 hWires)
  let fs := [field 0,field 1,field 2,circuit]
  refine ⟨fun w => program (tup (fs.map fun f => f w)),hProgram.comp (tuple_polytime fs ?_),?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hField 2
    · exact hCircuit
  intro n ambient place gates reports hg hr
  let a : Fin 5 → Str := ![unary ambient,unary gates,unary reports,packetRows place,unary n]
  let w := tup (List.ofFn a)
  have ha (j : Fin 5) : field j w = a j := hF j a
  have hw : wires w = packetColumns place := by
    change columns (tup [field 3 w,field 4 w]) = _
    rw [ha,ha]
    exact hc place
  have hEval : circuit w = (packetCliffordEval ops reads place).encode := by
    change compile (tup [field 0 w,wires w]) = _
    rw [ha,hw]
    exact he place
  change program (tup [field 0 w,field 1 w,field 2 w,circuit w]) = _
  rw [ha,ha,ha,hEval]
  obtain ⟨hG,hR⟩ := packetCliffordEval_sizes ops reads place
  exact hp ambient gates reports (packetCliffordEval ops reads place) le_rfl (hG.le.trans hg) (hR.le.trans hr)

theorem nativeSyndromeProgram_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (place : Fin 78 × Fin n ↪ Fin ambient) (gates reports : ℕ),
      nativeSyndromeGateWord.length*n ≤ gates → 36*n ≤ reports →
      f (tup [unary ambient,unary gates,unary reports,packetRows place,unary n]) =
        NativeProgramEncoding.evalProgram ambient gates reports (nativeSyndromeEval place) le_rfl := by
  obtain ⟨f,hf,h⟩ := packetCliffordProgramFromRows_polytime nativeSyndromeGateWord
    (syndromeXReadSites ++ syndromeZReadSites)
  exact ⟨f,hf,fun place gates reports hg hr => h place gates reports hg hr⟩

theorem nativeOuterDecoderProgram_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (place : Fin 42 × Fin n ↪ Fin ambient) (gates reports : ℕ),
      (threeBlockCNOTWord outerDecoderGates).length*n ≤ gates →
      f (tup [unary ambient,unary gates,unary reports,packetRows place,unary n]) =
        NativeProgramEncoding.evalProgram ambient gates reports (nativeOuterDecoderEval place) le_rfl := by
  obtain ⟨f,hf,h⟩ := packetCliffordProgramFromRows_polytime
    ((threeBlockCNOTWord outerDecoderGates).map PacketGate.cnot) []
  exact ⟨f,hf,fun place gates reports hg => h place gates reports (by simpa only [List.length_map] using hg)
    (by simp)⟩

theorem nativeOuterEncoderProgram_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (place : Fin 42 × Fin n ↪ Fin ambient) (gates reports : ℕ),
      177*n ≤ gates →
      f (tup [unary ambient,unary gates,unary reports,packetRows place,unary n]) =
        NativeProgramEncoding.evalProgram ambient gates reports (nativeOuterEncoderEval place) le_rfl := by
  obtain ⟨f,hf,h⟩ := packetCliffordProgramFromRows_polytime
    ((threeBlockCNOTWord outerEncoderGates).map PacketGate.cnot) []
  exact ⟨f,hf,fun place gates reports hg => h place gates reports
    (by simpa only [List.length_map,outerEncoderWord_length] using hg) (by simp)⟩

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeRosterRows


set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 2300000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

/-- The first selected accepted leaf addresses for every requested
auxiliary job, in its original authenticated coordinate order. -/
structure CCZAcceptedNodeRoster (width ambient : ℕ) (roster : List Str) (base : ℕ) where
  root (s : CCZPreparedAuxPacket) : Fin (s.kind.logicalWires*width) ↪ Fin ambient
  record (s : CCZPreparedAuxPacket) : ∃ h : base+s.job.val < roster.length, ∃ keys tail,
    roster[base+s.job.val]'h = tup (tup [wireList (List.ofFn (root s)),keys] :: tail)

def CCZAcceptedNodeRoster.wire {width ambient base : ℕ} {roster : List Str}
    (R : CCZAcceptedNodeRoster width ambient roster base) (p : CCZNodeAuxPacket) (j : Fin width) : Fin ambient :=
  let s := cczPreparedAuxPacketEquiv p
  R.root s (finProdFinEquiv (s.packet,j))

private def cvqcPrivate9_wireWords {n ambient : ℕ} (f : Fin n → Fin ambient) : List Str :=
  List.ofFn fun j => unary (f j).val

private theorem cvqcPrivate9_wireList_words {n ambient : ℕ} (f : Fin n → Fin ambient) :
    wireList (List.ofFn f) = tup (cvqcPrivate9_wireWords f) := by
  simp only [wireList,cvqcPrivate9_wireWords,List.map_ofFn,Function.comp_def]

private theorem cvqcPrivate9_wireWords_packet {w blocks ambient : ℕ} (f : Fin (blocks*w) → Fin ambient) (p : Fin blocks) :
    (cvqcPrivate9_wireWords f |>.drop (p.val*w) |>.take w) = cvqcPrivate9_wireWords (fun j : Fin w => f (finProdFinEquiv (p,j))) := by
  have hFit : p.val*w+w ≤ blocks*w := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right w p.isLt
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,List.length_ofFn,cvqcPrivate9_wireWords]
    omega
  · intro i hi hj
    rw [List.getElem_take,List.getElem_drop]
    simp only [cvqcPrivate9_wireWords,List.getElem_ofFn]
    apply congrArg (fun j => unary (f j).val)
    apply Fin.ext
    change p.val*w+i = i+w*p.val
    ac_rfl

/-- Physical packet choice controlled by one original public member
selector. For a static operand both alternatives are the same packet. -/
structure CCZPacketChoice where
  selector : Fin 14 × Fin 3
  ifFalse : CCZNodeAuxPacket
  ifTrue : CCZNodeAuxPacket

def CCZPacketChoice.fixed (p : CCZNodeAuxPacket) : CCZPacketChoice := ⟨(0,0),p,p⟩

def CCZPacketChoice.selected (c : CCZPacketChoice) (member : Fin 14 → Fin 3 → Bool) : CCZNodeAuxPacket :=
  if member c.selector.1 c.selector.2 then c.ifTrue else c.ifFalse

private def cvqcPrivate9_addressCode (p : CCZNodeAuxPacket) : Str :=
  let s := cczPreparedAuxPacketEquiv p
  tup [unary s.job.val,unary s.packet.val]

private def CCZPacketChoice.cvqcPrivate9_code (c : CCZPacketChoice) : Str :=
  tup [unary (finProdFinEquiv c.selector).val,tup [cvqcPrivate9_addressCode c.ifFalse,cvqcPrivate9_addressCode c.ifTrue]]

/-- The public member word in the literal injection/controlled-call
order, one unary Boolean field per call. -/
def cczPublicMemberWord (m : Fin 14 → Fin 3 → Bool) : Str :=
  tup (List.ofFn fun i : Fin 42 =>
    let j := (finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42).symm i
    unary (m j.1 j.2).toNat)

private theorem cvqcPrivate9_constant_polytime (s : Str) : PolyTimeComputable (fun _ : Str => s) := by
  have h : StringTransducers.rewriteBits s [] (fun _ => []) = fun _ : Str => s := by
    funext w
    simp [StringTransducers.rewriteBits]
  exact h ▸ StringTransducers.rewriteBits_polytime ..

/-- Serialize exactly the packet rows described by the fixed native
instruction roles and the current public selector bits. The original
accepted preparation roster is the only address source. -/
theorem cczRosterPacketRows_polytime {roles : ℕ} (plan : Fin roles → CCZPacketChoice) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {width ambient base : ℕ} {roster : List Str}
        (R : CCZAcceptedNodeRoster width ambient roster base) (member : Fin 14 → Fin 3 → Bool),
        f (tup [unary base,unary width,cczPublicMemberWord member,tup roster]) =
          tup (List.ofFn (fun i => wireList (List.ofFn (R.wire ((plan i).selected member))))) := by
  obtain ⟨packet,hPacket,hp⟩ := cczRosterPacketLookup_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hP using (fun i : Fin 2 => tupField_polytime i)
  choose field hField hF using (fun i : Fin 4 => tupField_polytime i)
  let table := List.ofFn fun i => (plan i).cvqcPrivate9_code
  let pc (i : Fin 4) := field i ∘ pair 0
  have hPC (i : Fin 4) : PolyTimeComputable (pc i) := (hField i).comp (hPair 0)
  let desc (w : Str) := lookup (tup [pair 1 w,tup table])
  have hDesc : PolyTimeComputable desc := hLookup.comp ((hPair 1).tup2 (cvqcPrivate9_constant_polytime _))
  let bit (w : Str) := lookup (tup [pair 0 (desc w),pc 2 w])
  have hBit : PolyTimeComputable bit := hLookup.comp (((hPair 0).comp hDesc).tup2 (hPC 2))
  let addr (w : Str) := lookup (tup [bit w,pair 1 (desc w)])
  have hAddr : PolyTimeComputable addr := hLookup.comp (hBit.tup2 ((hPair 1).comp hDesc))
  let args (w : Str) := tup [pc 0 w,pair 0 (addr w),pair 1 (addr w),pc 1 w,pc 3 w]
  have hArgs : PolyTimeComputable args := by
    apply UnaryTupleArithmetic.tuple_polytime [pc 0,pair 0 ∘ addr,pair 1 ∘ addr,pc 1,pc 3]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hPC 0
    · exact (hPair 0).comp hAddr
    · exact (hPair 1).comp hAddr
    · exact hPC 1
    · exact hPC 3
  let emit := selfDelim ∘ packet ∘ args
  have hEmit : PolyTimeComputable emit := StringTransducers.selfDelim_polytime.comp (hPacket.comp hArgs)
  obtain ⟨loop,hLoop,hL⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  let copy := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hCopy : PolyTimeComputable copy := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [copy w,unary roles]),hLoop.comp (hCopy.tup2 (cvqcPrivate9_constant_polytime _)),?_⟩
  intro width ambient base roster R member
  let fields : Fin 4 → Str := ![unary base,unary width,cczPublicMemberWord member,tup roster]
  let W := tup (List.ofFn fields)
  have hCopyAt : copy W = W := by simp [copy,StringTransducers.rewriteBits]
  change loop (tup [copy W,unary roles]) = _
  rw [hCopyAt,hL,← TicketRows.finRange_values,List.flatMap_map]
  have hOne (i : Fin roles) : emit (tup [W,unary i.val]) =
      selfDelim (wireList (List.ofFn (R.wire ((plan i).selected member)))) := by
    let w := tup [W,unary i.val]
    let C := plan i
    let p := C.selected member
    let s := cczPreparedAuxPacketEquiv p
    let k := (finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42) C.selector
    let b := member C.selector.1 C.selector.2
    have hPCAt (j : Fin 4) : pc j w = fields j := by
      change field j (pair 0 w) = _
      rw [show pair 0 w = W from hP 0 ![W,unary i.val]]
      exact hF j fields
    have hDescAt : desc w = C.cvqcPrivate9_code := by
      change lookup (tup [pair 1 w,tup table]) = _
      rw [show pair 1 w = unary i.val from hP 1 ![W,unary i.val],hl _ _ (by simpa only [table,List.length_ofFn] using i.isLt)]
      exact List.getElem_ofFn _
    have hIndex : pair 0 (desc w) = unary k.val := by
      rw [hDescAt]
      exact hP 0 ![unary k.val,tup [cvqcPrivate9_addressCode C.ifFalse,cvqcPrivate9_addressCode C.ifTrue]]
    have hChoices : pair 1 (desc w) = tup [cvqcPrivate9_addressCode C.ifFalse,cvqcPrivate9_addressCode C.ifTrue] := by
      rw [hDescAt]
      exact hP 1 ![unary k.val,tup [cvqcPrivate9_addressCode C.ifFalse,cvqcPrivate9_addressCode C.ifTrue]]
    have hBitAt : bit w = unary b.toNat := by
      change lookup (tup [pair 0 (desc w),pc 2 w]) = _
      rw [hIndex,hPCAt]
      let bank := List.ofFn fun i : Fin 42 =>
        let j := (finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42).symm i
        unary (member j.1 j.2).toNat
      change lookup (tup [unary k.val,tup bank]) = _
      rw [hl _ _ (by simpa only [bank,List.length_ofFn] using k.isLt),List.getElem_ofFn,Equiv.symm_apply_apply]
    have hAddress : addr w = cvqcPrivate9_addressCode p := by
      change lookup (tup [bit w,pair 1 (desc w)]) = _
      have hb : b.toNat < [cvqcPrivate9_addressCode C.ifFalse,cvqcPrivate9_addressCode C.ifTrue].length := by
        simp only [List.length_cons,List.length_nil]
        cases b <;> decide
      rw [hBitAt,hChoices,hl _ _ hb]
      change ([cvqcPrivate9_addressCode C.ifFalse,cvqcPrivate9_addressCode C.ifTrue])[b.toNat]'hb = cvqcPrivate9_addressCode (if b then C.ifTrue else C.ifFalse)
      have hPick (t : Bool) (h : t.toNat < [cvqcPrivate9_addressCode C.ifFalse,cvqcPrivate9_addressCode C.ifTrue].length) :
          ([cvqcPrivate9_addressCode C.ifFalse,cvqcPrivate9_addressCode C.ifTrue])[t.toNat]'h = cvqcPrivate9_addressCode (if t then C.ifTrue else C.ifFalse) := by
        cases t <;> rfl
      exact hPick b hb
    have hArg : args w = tup [unary base,unary s.job.val,unary s.packet.val,unary width,tup roster] := by
      change tup [pc 0 w,pair 0 (addr w),pair 1 (addr w),pc 1 w,pc 3 w] = _
      rw [hPCAt,hAddress,hPCAt,hPCAt,
        show pair 0 (cvqcPrivate9_addressCode p) = unary s.job.val from hP 0 ![unary s.job.val,unary s.packet.val],
        show pair 1 (cvqcPrivate9_addressCode p) = unary s.packet.val from hP 1 ![unary s.job.val,unary s.packet.val]]
      rfl
    obtain ⟨hj,keys,tail,hRecord⟩ := R.record s
    rw [cvqcPrivate9_wireList_words] at hRecord
    have hFit : s.packet.val*width+width ≤ (cvqcPrivate9_wireWords (R.root s)).length := by
      rw [cvqcPrivate9_wireWords,List.length_ofFn,← Nat.succ_mul]
      exact Nat.mul_le_mul_right width s.packet.isLt
    change selfDelim (packet (args w)) = _
    rw [hArg,hp roster (cvqcPrivate9_wireWords (R.root s)) keys tail base s.job.val s.packet.val width hj hRecord hFit,
      cvqcPrivate9_wireWords_packet,cvqcPrivate9_wireList_words]
    rfl
  change (List.finRange roles).flatMap (fun i => emit (tup [W,unary i.val])) = _
  rw [List.flatMap_congr (fun i _ => hOne i)]
  simp only [tup,List.ofFn_eq_map,List.flatMap_map]

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeRosterPlacement


set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

private theorem cvqcPrivate10_fixed_selected (p : CCZNodeAuxPacket) (m : Fin 14 → Fin 3 → Bool) :
    (CCZPacketChoice.fixed p).selected m = p := by
  unfold CCZPacketChoice.fixed CCZPacketChoice.selected
  split <;> rfl

private def cvqcPrivate10_liveChoice (i : Fin 14) (r : Fin 3) : CCZPacketChoice :=
  ![⟨(i,1),CCZNodeAuxPacket.upper i 1 false 0,CCZNodeAuxPacket.upper i 1 true 0⟩,
    ⟨(i,2),CCZNodeAuxPacket.upper i 2 false 0,CCZNodeAuxPacket.upper i 2 true 0⟩,
    CCZPacketChoice.fixed (CCZNodeAuxPacket.useH i 3 1)] r

private theorem cvqcPrivate10_liveChoice_selected (i : Fin 14) (r : Fin 3) (member : Fin 14 → Fin 3 → Bool) :
    (cvqcPrivate10_liveChoice i r).selected member = CCZNodeAuxPacket.useOutput (member i) i r := by
  fin_cases r
  · change (if member i 1 then _ else _) = CCZNodeAuxPacket.upper i 1 (member i 1) 0
    cases member i 1 <;> rfl
  · change (if member i 2 then _ else _) = CCZNodeAuxPacket.upper i 2 (member i 2) 0
    cases member i 2 <;> rfl
  · change (if member 0 0 then _ else _) = CCZNodeAuxPacket.useH i 3 1
    split <;> rfl

/-- The role choices for the literal 78-packet syndrome instruction
word, in exactly its compiler input order. -/
def cczSyndromePacketChoice (w : Fin 78) : CCZPacketChoice :=
  match syndromeSites.symm w with
  | .inl (r,i) => cvqcPrivate10_liveChoice i r
  | .inr (.inl (r,c)) => CCZPacketChoice.fixed (CCZNodeAuxPacket.checkX r c)
  | .inr (.inr (r,c)) => CCZPacketChoice.fixed (CCZNodeAuxPacket.checkZ r c)

theorem cczSyndromePacketChoice_placed {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (w : Fin 78) : node.syndromePacket member w = .inr (node,(cczSyndromePacketChoice w).selected (member node)) := by
  change Sum.inr (node, match syndromeSites.symm w with
    | .inl (r,i) => CCZNodeAuxPacket.useOutput (member node i) i r
    | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
    | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c) = _
  unfold cczSyndromePacketChoice
  rcases syndromeSites.symm w with ⟨r,i⟩ | (⟨r,c⟩ | ⟨r,c⟩)
  · rw [cvqcPrivate10_liveChoice_selected]
  · rw [cvqcPrivate10_fixed_selected]
  · rw [cvqcPrivate10_fixed_selected]

/-- The inverse-CNOT decoder reads just the data portion of that same
syndrome roster, in the checked 42-packet address order. -/
def cczDecoderPacketChoice (w : Fin 42) : CCZPacketChoice :=
  let p := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm w
  cczSyndromePacketChoice (syndromeDataSite p.1 p.2)

theorem cczDecoderPacketChoice_placed {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (w : Fin 42) : node.decoderInputPacket member w = .inr (node,(cczDecoderPacketChoice w).selected (member node)) := by
  let q := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm w
  exact cczSyndromePacketChoice_placed node member (syndromeDataSite q.1 q.2)

private theorem cvqcPrivate10_rosterRows_placed {roles : ℕ} (plan : Fin roles → CCZPacketChoice)
    (q : ∀ {depth : ℕ}, CCZTreeNode depth → CCZPublicMembers depth → Fin roles ↪ CCZTreePacket depth)
    (hq : ∀ {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (r : Fin roles),
      q node member r = .inr (node,(plan r).selected (member node))) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {depth width ambient base : ℕ} {roster : List Str}
        (R : CCZAcceptedNodeRoster width ambient roster base) (node : CCZTreeNode depth)
        (member : CCZPublicMembers depth) (place : CCZTreePacket depth × Fin width ↪ Fin ambient),
        (∀ p j, R.wire p j = place (.inr (node,p),j)) →
        f (tup [unary base,unary width,cczPublicMemberWord (member node),tup roster]) =
          packetRows (CCZTreeNode.placePackets (q node member) place) := by
  obtain ⟨f,hf,h⟩ := cczRosterPacketRows_polytime plan
  refine ⟨f,hf,?_⟩
  intro depth width ambient base roster R node member place hPlace
  rw [h R (member node)]
  unfold packetRows
  apply congrArg tup
  apply congrArg List.ofFn
  funext r
  apply congrArg wireList
  apply congrArg List.ofFn
  funext j
  change R.wire ((plan r).selected (member node)) j = place (q node member r,j)
  rw [hPlace,hq]

theorem cczSyndromeRosterRows_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {depth width ambient base : ℕ} {roster : List Str}
      (R : CCZAcceptedNodeRoster width ambient roster base) (node : CCZTreeNode depth)
      (member : CCZPublicMembers depth) (place : CCZTreePacket depth × Fin width ↪ Fin ambient),
      (∀ p j, R.wire p j = place (.inr (node,p),j)) →
      f (tup [unary base,unary width,cczPublicMemberWord (member node),tup roster]) =
        packetRows (CCZTreeNode.placePackets (node.syndromePacket member) place) :=
  cvqcPrivate10_rosterRows_placed cczSyndromePacketChoice CCZTreeNode.syndromePacket cczSyndromePacketChoice_placed

theorem cczDecoderRosterRows_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {depth width ambient base : ℕ} {roster : List Str}
      (R : CCZAcceptedNodeRoster width ambient roster base) (node : CCZTreeNode depth)
      (member : CCZPublicMembers depth) (place : CCZTreePacket depth × Fin width ↪ Fin ambient),
      (∀ p j, R.wire p j = place (.inr (node,p),j)) →
      f (tup [unary base,unary width,cczPublicMemberWord (member node),tup roster]) =
        packetRows (CCZTreeNode.placePackets (node.decoderInputPacket member) place) :=
  cvqcPrivate10_rosterRows_placed cczDecoderPacketChoice CCZTreeNode.decoderInputPacket cczDecoderPacketChoice_placed

def cczEncoderPacketChoice (w : Fin 42) : CCZPacketChoice :=
  let p := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm w
  CCZPacketChoice.fixed (CCZNodeAuxPacket.outer p.1 p.2)

/-- The original 42 placed zero/plus packets before the first outer
CNOT encoder. The encoder does not teleport any physical packet. -/
def cczEncoderPacket {depth : ℕ} (node : CCZTreeNode depth) : Fin 42 ↪ CCZTreePacket depth where
  toFun w := .inr (node,(cczEncoderPacketChoice w).ifFalse)
  inj' := by
    intro a b h
    let E : Fin 3 × Fin 14 ≃ Fin 42 := finProdFinEquiv
    have he := congrArg Prod.snd (Sum.inr.inj h)
    change CCZNodeAuxPacket.outer (E.symm a).1 (E.symm a).2 = CCZNodeAuxPacket.outer (E.symm b).1 (E.symm b).2 at he
    exact E.symm.injective (Sum.inl.inj he)

theorem cczEncoderRosterRows_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {depth width ambient base : ℕ} {roster : List Str}
      (R : CCZAcceptedNodeRoster width ambient roster base) (node : CCZTreeNode depth)
      (member : CCZPublicMembers depth) (place : CCZTreePacket depth × Fin width ↪ Fin ambient),
      (∀ p j, R.wire p j = place (.inr (node,p),j)) →
      f (tup [unary base,unary width,cczPublicMemberWord (member node),tup roster]) =
        packetRows (CCZTreeNode.placePackets (cczEncoderPacket node) place) := by
  apply cvqcPrivate10_rosterRows_placed cczEncoderPacketChoice (fun node _ => cczEncoderPacket node)
  intro depth node member w
  rw [show (cczEncoderPacketChoice w).selected (member node) = (cczEncoderPacketChoice w).ifFalse from cvqcPrivate10_fixed_selected _ _]
  rfl

def cczDecoderBellPacketChoice (g : Fin 11) (r : Fin 2) : CCZPacketChoice :=
  let a := decoderHadamardWire g
  ![cvqcPrivate10_liveChoice a.2 a.1,CCZPacketChoice.fixed (CCZNodeAuxPacket.decoderH g 0)] r

theorem cczDecoderBellPacketChoice_data (member : Fin 14 → Fin 3 → Bool) (g : Fin 11) :
    let a := decoderHadamardWire g
    (cczDecoderBellPacketChoice g 0).selected member = CCZNodeAuxPacket.useOutput (member a.2) a.2 a.1 :=
  cvqcPrivate10_liveChoice_selected (decoderHadamardWire g).2 (decoderHadamardWire g).1 member

theorem cczDecoderBellPacketChoice_first (member : Fin 14 → Fin 3 → Bool) (g : Fin 11) :
    (cczDecoderBellPacketChoice g 1).selected member = CCZNodeAuxPacket.decoderH g 0 :=
  cvqcPrivate10_fixed_selected _ member

private theorem cvqcPrivate10_cczDecoderBellPacket_ne (member : Fin 14 → Fin 3 → Bool) (g : Fin 11) :
    (cczDecoderBellPacketChoice g 0).selected member ≠ (cczDecoderBellPacketChoice g 1).selected member := by
  let a := decoderHadamardWire g
  change (cvqcPrivate10_liveChoice a.2 a.1).selected member ≠ (CCZPacketChoice.fixed (CCZNodeAuxPacket.decoderH g 0)).selected member
  rw [cvqcPrivate10_liveChoice_selected]
  rw [cvqcPrivate10_fixed_selected]
  have h (r : Fin 3) : CCZNodeAuxPacket.useOutput (member a.2) a.2 r ≠ CCZNodeAuxPacket.decoderH g 0 := by
    fin_cases r
    · exact fun e => by cases e
    · exact fun e => by cases e
    · exact CCZNodeAuxPacket.useH_ne_decoderH _ 3 g 1 0
  exact h a.1

/-- The decoder's Bell inputs are the current working data packet and
the first endpoint of its fresh H pair. The second endpoint survives as
the new working packet. The eleven working roles are pairwise distinct. -/
def cczDecoderBellPacket {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (g : Fin 11) : Fin 2 ↪ CCZTreePacket depth where
  toFun r := .inr (node,(cczDecoderBellPacketChoice g r).selected (member node))
  inj' := by
    intro a b h
    have he := congrArg Prod.snd (Sum.inr.inj h)
    fin_cases a <;> fin_cases b
    · rfl
    · exact (cvqcPrivate10_cczDecoderBellPacket_ne (member node) g he).elim
    · exact (cvqcPrivate10_cczDecoderBellPacket_ne (member node) g he.symm).elim
    · rfl

theorem cczDecoderBellRosterRows_polytime (g : Fin 11) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {depth width ambient base : ℕ} {roster : List Str}
      (R : CCZAcceptedNodeRoster width ambient roster base) (node : CCZTreeNode depth)
      (member : CCZPublicMembers depth) (place : CCZTreePacket depth × Fin width ↪ Fin ambient),
      (∀ p j, R.wire p j = place (.inr (node,p),j)) →
      f (tup [unary base,unary width,cczPublicMemberWord (member node),tup roster]) =
        packetRows (CCZTreeNode.placePackets (cczDecoderBellPacket node member g) place) :=
  cvqcPrivate10_rosterRows_placed (cczDecoderBellPacketChoice g) (fun node member => cczDecoderBellPacket node member g)
    (fun _ _ _ => rfl)

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeRosterRetained


set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

def retainedChoice (r : Fin 3) : CCZPacketChoice :=
  ![⟨(0,1),CCZNodeAuxPacket.upper 0 1 false 0,CCZNodeAuxPacket.upper 0 1 true 0⟩,
    ⟨(0,2),CCZNodeAuxPacket.upper 0 2 false 0,CCZNodeAuxPacket.upper 0 2 true 0⟩,
    CCZPacketChoice.fixed (CCZNodeAuxPacket.decoderH 9 1)] r

theorem retainedChoice_selected (r : Fin 3) (member : Fin 14 → Fin 3 → Bool) :
    (retainedChoice r).selected member = CCZNodeAuxPacket.retained member r := by
  fin_cases r
  · change (if member 0 1 then _ else _) = CCZNodeAuxPacket.upper 0 1 (member 0 1) 0
    cases member 0 1 <;> rfl
  · change (if member 0 2 then _ else _) = CCZNodeAuxPacket.upper 0 2 (member 0 2) 0
    cases member 0 2 <;> rfl
  · change (if member 0 0 then _ else _) = CCZNodeAuxPacket.decoderH 9 1
    split <;> rfl

/-- The exact physical three-packet output of an accepted node, also
used as its original input address by whichever parent consumes it. -/
def cczRetainedPacket {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth) :
    Fin 3 ↪ CCZTreePacket depth :=
  ⟨node.retainedPacket member,fun _ _ h => CCZNodeAuxPacket.retained_injective _ (congrArg Prod.snd (Sum.inr.inj h))⟩

theorem cczRetainedRosterRows_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {depth width ambient base : ℕ} {roster : List Str}
      (R : CCZAcceptedNodeRoster width ambient roster base) (node : CCZTreeNode depth)
      (member : CCZPublicMembers depth) (place : CCZTreePacket depth × Fin width ↪ Fin ambient),
      (∀ p j, R.wire p j = place (.inr (node,p),j)) →
      f (tup [unary base,unary width,cczPublicMemberWord (member node),tup roster]) =
        packetRows (CCZTreeNode.placePackets (cczRetainedPacket node member) place) := by
  obtain ⟨f,hf,h⟩ := cczRosterPacketRows_polytime retainedChoice
  refine ⟨f,hf,?_⟩
  intro depth width ambient base roster R node member place hPlace
  rw [h R (member node)]
  unfold packetRows
  apply congrArg tup
  apply congrArg List.ofFn
  funext r
  apply congrArg wireList
  apply congrArg List.ofFn
  funext j
  change R.wire ((retainedChoice r).selected (member node)) j = place (node.retainedPacket member r,j)
  rw [retainedChoice_selected,hPlace]
  rfl

/-- The received selector record at each of the 42 public controlled
calls is simply serialized in injection order, without reinterpreting
the verifier's hidden control bit. -/
theorem cczPublicMemberWord_fromBits_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ member : Fin 14 → Fin 3 → Bool,
      f (List.ofFn fun j : Fin 42 =>
        let p := (finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42).symm j
        member p.1 p.2) = cczPublicMemberWord member := by
  let f := StringTransducers.rewriteBits [] [] (fun b => selfDelim (unary b.toNat))
  refine ⟨f,StringTransducers.rewriteBits_polytime ..,?_⟩
  intro member
  simp only [f,StringTransducers.rewriteBits,List.nil_append,List.append_nil,cczPublicMemberWord,tup,List.ofFn_eq_map]
  simp only [List.flatMap_map]

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeUsePacketRows


set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1700000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval CCZInjection GardenHose

/-- A port comes from one of the six already active input packets or
from a fresh auxiliary job in the same node's accepted roster. -/
abbrev CCZUsePacketChoice := Fin 6 ⊕ CCZPacketChoice

def useHadamard (i : Fin 14) (g : Fin 4) (s : Fin 2) : CCZUsePacketChoice :=
  .inr (CCZPacketChoice.fixed (CCZNodeAuxPacket.useH i g s))

def useGadget (i : Fin 14) (g : Fin 3) (e : Distillation.GadgetMemberEndpoint 2) : CCZUsePacketChoice :=
  let f (b : Bool) := CCZNodeAuxPacket.gadget i g ((b,e.1),e.2)
  .inr ⟨(i,g),f false,f true⟩

private def cvqcPrivate12_useUpper (i : Fin 14) (g : Fin 3) (r : Fin 2) : CCZUsePacketChoice :=
  useGadget i g ((false,false,r),1)

private def cvqcPrivate12_useLower (i : Fin 14) (g : Fin 3) (r : Fin 2) : CCZUsePacketChoice :=
  .inr (CCZPacketChoice.fixed (CCZNodeAuxPacket.lower i g r))

/-- The ten original measurement groups are the filtered chronology of
the actual native injection instruction word. -/
def cczUseReadGroup (s : Fin 10) : NativeUseGroup :=
  ![.hadamard 0,.direct 0,.hadamard 1,.controlled 0,.hadamard 2,
    .direct 1,.controlled 1,.direct 2,.controlled 2,.hadamard 3] s

theorem cczUseReadGroup_eq (s : Fin 10) : cczUseReadGroup s = nativeUseLayerGroup s := by
  fin_cases s <;> rfl

/-- Number of literal instructions strictly before each read, including
the CNOT prelude and any earlier verifier-only Pauli frame changes. -/
private def cvqcPrivate12_beforeRead (s : Fin 10) : ℕ := ![2,4,5,6,7,9,10,12,13,15] s

abbrev cczUseReadInstructionCount := cvqcPrivate12_beforeRead

/-- The working packet before the given chronological instruction index.
Read or teleported packets have been removed from their old working roles. -/
def usePrefixAddress (i : Fin 14) (instructions : ℕ) (w : Fin 6) : Option CCZUsePacketChoice :=
  (nativeUseInstructions.take instructions).foldl
    (CCZNodeAuxPacket.routeUseInstruction (fun g => useHadamard i g 1) (cvqcPrivate12_useUpper i)) (some ∘ Sum.inl) w

/-- Live working packet on entry to a grouped native read. -/
def useWorkingAddress (i : Fin 14) (s : Fin 10) (w : Fin 6) : Option CCZUsePacketChoice :=
  usePrefixAddress i (cvqcPrivate12_beforeRead s) w

/-- Total address query used by the native read compiler. For schedules
using this query, liveness is established separately. -/
def useActiveAddress (i : Fin 14) (s : Fin 10) (w : Fin 6) : CCZUsePacketChoice :=
  (useWorkingAddress i s w).getD (.inl w)

private def cvqcPrivate12_useControlledWires (g : Fin 3) (j : Fin 2) : Fin 6 := ![![0,1],![0,2],![1,2]] g j

private def cvqcPrivate12_useControlledReadAddress (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10) (g : Fin 3) (p : Fin 8 × Bool) : CCZUsePacketChoice :=
  match controlledEndpointEquiv split tracks (.inl p) with
  | .inl j => useActiveAddress i s (cvqcPrivate12_useControlledWires g j)
  | .inr (.inl e) => useGadget i g e
  | .inr (.inr j) => cvqcPrivate12_useLower i g j

private def cvqcPrivate12_bellSlots : Fin 16 ≃ Fin 8 × Bool :=
  (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).symm.trans
    ((Equiv.refl (Fin 8)).prodCongr finTwoEquiv)

private def cvqcPrivate12_useControlledReadAddresses (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10) (g : Fin 3) : List CCZUsePacketChoice :=
  List.ofFn fun j : Fin 16 => cvqcPrivate12_useControlledReadAddress split tracks i s g (cvqcPrivate12_bellSlots j)

/-- Addresses of the data, two lower input packets, and selected member
of the actual controlled Bell bank, in native `Fin 8 × Bool` order. -/
theorem useControlledReadAddress_cases (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10) (g : Fin 3) (p : Fin 8 × Bool) :
    cvqcPrivate12_useControlledReadAddress split tracks i s g p =
      Sum.elim (useActiveAddress i s ∘ cvqcPrivate12_useControlledWires g) (Sum.elim (useGadget i g) (cvqcPrivate12_useLower i g))
        (controlledEndpointEquiv split tracks (.inl p)) := by
  unfold cvqcPrivate12_useControlledReadAddress
  rcases controlledEndpointEquiv split tracks (.inl p) with j | (e | j) <;> rfl

private def cvqcPrivate12_hRows (i : Fin 14) (s : Fin 10) (w : Fin 6) (g : Fin 4) : List CCZUsePacketChoice :=
  [useActiveAddress i s w,useHadamard i g 0]

/-- Exact register operands at each of the ten actual grouped reads.
The first list has four extra roles for the two prelude CNOTs. The
second has the target role of its prelude CNOT. The measured roles at
either cut start at index zero. -/
def cczUseReadAddresses (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10) : List CCZUsePacketChoice :=
  ![cvqcPrivate12_hRows i 0 5 0 ++ [.inl 0,.inl 3,.inl 1,.inl 4],
    [useActiveAddress i 1 5,.inl 2],
    cvqcPrivate12_hRows i 2 1 1,
    cvqcPrivate12_useControlledReadAddresses split tracks i 3 0,
    cvqcPrivate12_hRows i 4 1 2,
    [useActiveAddress i 5 4],
    cvqcPrivate12_useControlledReadAddresses split tracks i 6 1,
    [useActiveAddress i 7 3],
    cvqcPrivate12_useControlledReadAddresses split tracks i 8 2,
    cvqcPrivate12_hRows i 9 2 3] s

def cczUseReadRoleCount (s : Fin 10) : ℕ := ![6,2,2,16,2,1,16,1,16,2] s

theorem cczUseReadAddresses_length (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10) : (cczUseReadAddresses split tracks i s).length = cczUseReadRoleCount s := by
  fin_cases s <;> rfl

def cczUseReadRole (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10) (r : Fin (cczUseReadRoleCount s)) : CCZUsePacketChoice :=
  (cczUseReadAddresses split tracks i s)[r.val]'(r.isLt.trans_eq (cczUseReadAddresses_length split tracks i s).symm)

/-- Every needed working-labelled input of a read is still active in
the literal instruction prefix. In particular the total formula using
`getD` never falls back on a deleted measured packet at these cuts. -/
theorem cczUseWorkingAddress_active_input (i : Fin 14) :
    (useWorkingAddress i 0 5).isSome ∧ (useWorkingAddress i 1 5).isSome ∧
    (useWorkingAddress i 2 1).isSome ∧ (useWorkingAddress i 3 0).isSome ∧
    (useWorkingAddress i 3 1).isSome ∧ (useWorkingAddress i 4 1).isSome ∧
    (useWorkingAddress i 5 4).isSome ∧ (useWorkingAddress i 6 0).isSome ∧
    (useWorkingAddress i 6 2).isSome ∧ (useWorkingAddress i 7 3).isSome ∧
    (useWorkingAddress i 8 1).isSome ∧ (useWorkingAddress i 8 2).isSome ∧
    (useWorkingAddress i 9 2).isSome := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The exact two CNOTs and the exact subsequent CNOT in the loaded
native preparation have these working-row pullbacks. -/
theorem cczUsePrelude_zero (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (x : NativeUseRegister v split tracks 0 Unit) :
    (nativeUseCutPrelude v split tracks 0 Unit x).1 =
      nativeCNOTAtEquiv (n := 6) (useAddressPair 0 3 (by decide))
        (nativeCNOTAtEquiv (n := 6) (useAddressPair 1 4 (by decide)) x.1) := rfl

theorem cczUsePrelude_one (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (x : NativeUseRegister v split tracks 1 Unit) :
    (nativeUseCutPrelude v split tracks 1 Unit x).1 =
      nativeCNOTAtEquiv (n := 6) (useAddressPair 5 2 (by decide)) x.1 := rfl

/-- An address in a resolved injection roster, before embedding into the
global selected preparation and retained child banks. -/
abbrev CCZResolvedUsePacket := Fin 6 ⊕ CCZNodeAuxPacket

def resolveUsePacket (member : Fin 14 → Fin 3 → Bool) : CCZUsePacketChoice → CCZResolvedUsePacket
  | .inl w => .inl w
  | .inr p => .inr (p.selected member)

private theorem cvqcPrivate12_resolve_hadamard (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (g : Fin 4) (s : Fin 2) :
    resolveUsePacket m (useHadamard i g s) = .inr (CCZNodeAuxPacket.useH i g s) := by
  change Sum.inr (if m 0 0 then _ else _) = _
  split <;> rfl

private theorem cvqcPrivate12_resolve_gadget (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (g : Fin 3)
    (e : Distillation.GadgetMemberEndpoint 2) :
    resolveUsePacket m (useGadget i g e) = .inr (CCZNodeAuxPacket.gadget i g ((m i g,e.1),e.2)) := by
  change Sum.inr (if m i g then _ else _) = _
  cases m i g <;> rfl

private theorem cvqcPrivate12_resolve_lower (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (g : Fin 3) (r : Fin 2) :
    resolveUsePacket m (cvqcPrivate12_useLower i g r) = .inr (CCZNodeAuxPacket.lower i g r) := by
  change Sum.inr (if m 0 0 then _ else _) = _
  split <;> rfl

private theorem cvqcPrivate12_resolve_upper (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (g : Fin 3) (r : Fin 2) :
    resolveUsePacket m (cvqcPrivate12_useUpper i g r) = .inr (CCZNodeAuxPacket.upper i g (m i g) r) := by
  exact cvqcPrivate12_resolve_gadget m i g ((false,false,r),1)

/-- Relabeling physical packet identities commutes with a complete original
instruction prefix, including deletion of measured working labels. -/
theorem CCZNodeAuxPacket.routeUsePrefix_map {A B : Type*} (F : A → B)
    (H : Fin 4 → A) (U : Fin 3 → Fin 2 → A) (ls : List NativeUseInstruction) (a : Fin 6 → Option A) :
    (fun w => ((ls.foldl (routeUseInstruction H U) a) w).map F) =
      ls.foldl (routeUseInstruction (F ∘ H) (fun g r => F (U g r))) (fun w => (a w).map F) := by
  have mapUpdate (x : Fin 6 → Option A) (j : Fin 6) (z : Option A) :
      (fun r => (Function.update x j z r).map F) = Function.update (fun r => (x r).map F) j (z.map F) := by
    funext r
    by_cases h : r = j
    · subst r; rw [Function.update_self,Function.update_self]
    · rw [Function.update_of_ne h,Function.update_of_ne h]
  have hOp (op : NativeUseInstruction) (x : Fin 6 → Option A) :
      (fun w => (routeUseInstruction H U x op w).map F) =
        routeUseInstruction (F ∘ H) (fun g r => F (U g r)) (fun w => (x w).map F) op := by
    cases op <;> simp only [routeUseInstruction,mapUpdate,Option.map_some,Option.map_none,Function.comp_apply]
  induction ls generalizing a with
  | nil => rfl
  | cons t ls ih =>
    simp only [List.foldl_cons]
    rw [ih (routeUseInstruction H U a t),hOp t a]

/-- Resolve the original dynamic-choice prefix on its actual member bits. -/
theorem resolveUsePrefixAddress (i : Fin 14) (m : Fin 14 → Fin 3 → Bool) (instructions : ℕ) :
    (fun w => (usePrefixAddress i instructions w).map (resolveUsePacket m)) =
      (nativeUseInstructions.take instructions).foldl (CCZNodeAuxPacket.routeUseInstruction
        (fun g => Sum.inr (CCZNodeAuxPacket.useH i g 1)) (fun g r => Sum.inr (CCZNodeAuxPacket.upper i g (m i g) r)))
        (some ∘ Sum.inl) := by
  unfold usePrefixAddress
  rw [CCZNodeAuxPacket.routeUsePrefix_map]
  have hH : resolveUsePacket m ∘ (fun g => useHadamard i g 1) =
      fun g => Sum.inr (CCZNodeAuxPacket.useH i g 1) := funext fun g => cvqcPrivate12_resolve_hadamard m i g 1
  have hU : (fun g r => resolveUsePacket m (cvqcPrivate12_useUpper i g r)) =
      fun g r => Sum.inr (CCZNodeAuxPacket.upper i g (m i g) r) := funext fun g => funext (cvqcPrivate12_resolve_upper m i g)
  rw [hH,hU]
  rfl

/-- The three controlled Bell cuts in collection order. -/
def cczUseControlCut (g : Fin 3) : Fin 10 := ![3,6,8] g

private def cvqcPrivate12_controlledLive (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (g : Fin 3) (j : Fin 2) : CCZResolvedUsePacket :=
  ![![.inl 0,.inr (CCZNodeAuxPacket.useH i 1 1)],
    ![.inr (CCZNodeAuxPacket.upper i 0 (m i 0) 0),.inl 2],
    ![.inr (CCZNodeAuxPacket.useH i 2 1),.inr (CCZNodeAuxPacket.upper i 1 (m i 1) 1)]] g j

private theorem cvqcPrivate12_resolve_controlledLive (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (g : Fin 3) (j : Fin 2) :
    resolveUsePacket m (useActiveAddress i (cczUseControlCut g) (cvqcPrivate12_useControlledWires g j)) = cvqcPrivate12_controlledLive m i g j := by
  fin_cases g <;> fin_cases j
  · rfl
  · exact cvqcPrivate12_resolve_hadamard m i 1 1
  · exact cvqcPrivate12_resolve_gadget m i 0 ((false,false,0),1)
  · rfl
  · exact cvqcPrivate12_resolve_hadamard m i 2 1
  · exact cvqcPrivate12_resolve_gadget m i 1 ((false,false,1),1)

private theorem cvqcPrivate12_controlledLive_injective (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (g : Fin 3) :
    Function.Injective (cvqcPrivate12_controlledLive m i g) := by
  intro a b h
  fin_cases g <;> fin_cases a <;> fin_cases b <;> first | rfl | cases h

private theorem cvqcPrivate12_controlledLive_ne_gadget (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (g : Fin 3) (j : Fin 2)
    (e : Distillation.GadgetMemberEndpoint 2) :
    cvqcPrivate12_controlledLive m i g j ≠ .inr (CCZNodeAuxPacket.gadget i g ((m i g,e.1),e.2)) := by
  intro h
  fin_cases g <;> fin_cases j <;> cases h

private theorem cvqcPrivate12_controlledLive_ne_lower (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (g : Fin 3) (j r : Fin 2) :
    cvqcPrivate12_controlledLive m i g j ≠ .inr (CCZNodeAuxPacket.lower i g r) := by
  intro h
  fin_cases g <;> fin_cases j <;> cases h

private def cvqcPrivate12_controlledResolved (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (g : Fin 3) :
    OrderedControlledEndpoint → CCZResolvedUsePacket
  | .inl j => cvqcPrivate12_controlledLive m i g j
  | .inr (.inl e) => .inr (CCZNodeAuxPacket.gadget i g ((m i g,e.1),e.2))
  | .inr (.inr j) => .inr (CCZNodeAuxPacket.lower i g j)

private theorem cvqcPrivate12_resolve_controlled (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (g : Fin 3) (p : Fin 8 × Bool) :
    resolveUsePacket m (cvqcPrivate12_useControlledReadAddress split tracks i (cczUseControlCut g) g p) =
      cvqcPrivate12_controlledResolved m i g (controlledEndpointEquiv split tracks (.inl p)) := by
  rw [useControlledReadAddress_cases]
  rcases controlledEndpointEquiv split tracks (.inl p) with j | (e | r)
  · exact cvqcPrivate12_resolve_controlledLive m i g j
  · exact cvqcPrivate12_resolve_gadget m i g e
  · exact cvqcPrivate12_resolve_lower m i g r

private theorem cvqcPrivate12_controlledResolved_injective (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (g : Fin 3) :
    Function.Injective (cvqcPrivate12_controlledResolved m i g) := by
  rintro (a | (e | a)) (b | (f | b)) h
  · exact congrArg Sum.inl (cvqcPrivate12_controlledLive_injective m i g h)
  · exact (cvqcPrivate12_controlledLive_ne_gadget m i g a f h).elim
  · exact (cvqcPrivate12_controlledLive_ne_lower m i g a b h).elim
  · exact (cvqcPrivate12_controlledLive_ne_gadget m i g b e h.symm).elim
  · simp [cvqcPrivate12_controlledResolved,CCZNodeAuxPacket.gadget] at h ⊢
    exact Prod.ext h.1 h.2
  · cases h
  · exact (cvqcPrivate12_controlledLive_ne_lower m i g b a h.symm).elim
  · cases h
  · simpa [cvqcPrivate12_controlledResolved,CCZNodeAuxPacket.lower] using h

private theorem cvqcPrivate12_controlledAddress_injective (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (g : Fin 3) :
    Function.Injective (fun p : Fin 16 => resolveUsePacket m
      (cvqcPrivate12_useControlledReadAddress split tracks i (cczUseControlCut g) g (cvqcPrivate12_bellSlots p))) := by
  intro a b h
  change resolveUsePacket m (cvqcPrivate12_useControlledReadAddress split tracks i (cczUseControlCut g) g (cvqcPrivate12_bellSlots a)) =
    resolveUsePacket m (cvqcPrivate12_useControlledReadAddress split tracks i (cczUseControlCut g) g (cvqcPrivate12_bellSlots b)) at h
  rw [cvqcPrivate12_resolve_controlled,cvqcPrivate12_resolve_controlled] at h
  exact cvqcPrivate12_bellSlots.injective (Sum.inl.inj ((controlledEndpointEquiv split tracks).injective
    (cvqcPrivate12_controlledResolved_injective m i g h)))

private theorem cvqcPrivate12_readRole_controlled (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (g : Fin 3) (j : Fin 16) :
    cczUseReadRole split tracks i (cczUseControlCut g) (Fin.cast (by fin_cases g <;> rfl) j) =
      cvqcPrivate12_useControlledReadAddress split tracks i (cczUseControlCut g) g (cvqcPrivate12_bellSlots j) := by
  fin_cases g <;> exact List.getElem_ofFn _

/-- The original interleaved X/Z report index of each controlled Bell pair. -/
def cczUseControlledRoleIndex (g : Fin 3) : Fin 8 × Bool ≃ Fin (cczUseReadRoleCount (cczUseControlCut g)) :=
  cvqcPrivate12_bellSlots.symm.trans (finCongr (by fin_cases g <;> rfl))

private theorem cvqcPrivate12_nativeControlledCount_le (g : Fin 3) : nativeControlledCount g ≤ 6 := by
  fin_cases g <;> decide

/-- Recover the physical source of each controlled read using the exact
ordered data/resource/lower convention of the circuit analysis. -/
theorem cczUseReadRole_controlled (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (g : Fin 3) (p : Fin 8 × Bool) :
    cczUseReadRole split tracks i (cczUseControlCut g) (cczUseControlledRoleIndex g p) =
      match controlledEndpointEquiv split tracks (.inl p) with
      | .inl r => useActiveAddress i (cczUseControlCut g)
          ((nativeControlledSelect g r).castLE (cvqcPrivate12_nativeControlledCount_le g))
      | .inr (.inl e) => useGadget i g e
      | .inr (.inr r) => .inr (CCZPacketChoice.fixed (CCZNodeAuxPacket.lower i g r)) := by
  have h := cvqcPrivate12_readRole_controlled split tracks i g (cvqcPrivate12_bellSlots.symm p)
  change cczUseReadRole split tracks i (cczUseControlCut g) (cczUseControlledRoleIndex g p) = _ at h
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  have hw (r : Fin 2) : cvqcPrivate12_useControlledWires g r =
      (nativeControlledSelect g r).castLE (cvqcPrivate12_nativeControlledCount_le g) := by fin_cases g <;> fin_cases r <;> rfl
  unfold cvqcPrivate12_useControlledReadAddress
  rcases controlledEndpointEquiv split tracks (.inl p) with r | (e | r)
  · exact congrArg (useActiveAddress i (cczUseControlCut g)) (hw r)
  all_goals rfl

/-- Pairwise distinct instruction addresses for all ten groups, for
either physical member in each controlled gadget. This is independent
of the placement of the six incoming and fresh auxiliary packets. -/
theorem cczUseReadRole_injective (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (s : Fin 10) :
    Function.Injective (fun r => resolveUsePacket m (cczUseReadRole split tracks i s r)) := by
  have hControlled (g : Fin 3) : Function.Injective (fun r => resolveUsePacket m (cczUseReadRole split tracks i (cczUseControlCut g) r)) := by
    have hLen : 16 = cczUseReadRoleCount (cczUseControlCut g) := by fin_cases g <;> rfl
    let e : Fin 16 ≃ Fin (cczUseReadRoleCount (cczUseControlCut g)) := finCongr hLen
    intro a b h
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    have hAt (j : Fin 16) := cvqcPrivate12_readRole_controlled split tracks i g j
    change resolveUsePacket m (cczUseReadRole split tracks i (cczUseControlCut g) (Fin.cast hLen a)) =
      resolveUsePacket m (cczUseReadRole split tracks i (cczUseControlCut g) (Fin.cast hLen b)) at h
    rw [hAt,hAt] at h
    exact congrArg e (cvqcPrivate12_controlledAddress_injective split tracks m i g h)
  fin_cases s
  · let row : Fin 6 → CCZResolvedUsePacket := ![.inl 5,.inr (CCZNodeAuxPacket.useH i 0 0),.inl 0,.inl 3,.inl 1,.inl 4]
    have hRow (r : Fin 6) : resolveUsePacket m (cczUseReadRole split tracks i 0 r) = row r := by
      fin_cases r <;> first | rfl | exact cvqcPrivate12_resolve_hadamard m i 0 0
    intro a b h
    have he : row a = row b := (hRow a).symm.trans (h.trans (hRow b))
    fin_cases a <;> fin_cases b <;> first | rfl | cases he
  · let row : Fin 2 → CCZResolvedUsePacket := ![.inr (CCZNodeAuxPacket.useH i 0 1),.inl 2]
    have hRow (r : Fin 2) : resolveUsePacket m (cczUseReadRole split tracks i 1 r) = row r := by
      fin_cases r <;> first | rfl | exact cvqcPrivate12_resolve_hadamard m i 0 1
    intro a b h
    have he : row a = row b := (hRow a).symm.trans (h.trans (hRow b))
    fin_cases a <;> fin_cases b <;> first | rfl | cases he
  · let row : Fin 2 → CCZResolvedUsePacket := ![.inl 1,.inr (CCZNodeAuxPacket.useH i 1 0)]
    have hRow (r : Fin 2) : resolveUsePacket m (cczUseReadRole split tracks i 2 r) = row r := by
      fin_cases r <;> first | rfl | exact cvqcPrivate12_resolve_hadamard m i 1 0
    intro a b h
    have he : row a = row b := (hRow a).symm.trans (h.trans (hRow b))
    fin_cases a <;> fin_cases b <;> first | rfl | cases he
  · exact hControlled 0
  · let row : Fin 2 → CCZResolvedUsePacket := ![.inr (CCZNodeAuxPacket.upper i 0 (m i 0) 1),.inr (CCZNodeAuxPacket.useH i 2 0)]
    have hRow (r : Fin 2) : resolveUsePacket m (cczUseReadRole split tracks i 4 r) = row r := by
      fin_cases r
      · exact cvqcPrivate12_resolve_gadget m i 0 ((false,false,1),1)
      · exact cvqcPrivate12_resolve_hadamard m i 2 0
    intro a b h
    have he : row a = row b := (hRow a).symm.trans (h.trans (hRow b))
    fin_cases a <;> fin_cases b <;> first | rfl | cases he
  · intro a b _
    exact Subsingleton.elim (α := Fin 1) a b
  · exact hControlled 1
  · intro a b _
    exact Subsingleton.elim (α := Fin 1) a b
  · exact hControlled 2
  · let row : Fin 2 → CCZResolvedUsePacket := ![.inr (CCZNodeAuxPacket.upper i 2 (m i 2) 1),.inr (CCZNodeAuxPacket.useH i 3 0)]
    have hRow (r : Fin 2) : resolveUsePacket m (cczUseReadRole split tracks i 9 r) = row r := by
      fin_cases r
      · exact cvqcPrivate12_resolve_gadget m i 2 ((false,false,1),1)
      · exact cvqcPrivate12_resolve_hadamard m i 3 0
    intro a b h
    have he : row a = row b := (hRow a).symm.trans (h.trans (hRow b))
    fin_cases a <;> fin_cases b <;> first | rfl | cases he

/-- The outer data are loaded through the six live input roles. No
additional operand of these cuts is an outer packet in the same node. -/
theorem cczUseReadRole_ne_outer (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (s : Fin 10) (r : Fin (cczUseReadRoleCount s))
    (a : Fin 3) (b : Fin 14) :
    resolveUsePacket m (cczUseReadRole split tracks i s r) ≠ .inr (CCZNodeAuxPacket.outer a b) := by
  have hControlled (g : Fin 3) (j : Fin (cczUseReadRoleCount (cczUseControlCut g))) :
      resolveUsePacket m (cczUseReadRole split tracks i (cczUseControlCut g) j) ≠ .inr (CCZNodeAuxPacket.outer a b) := by
    have hLen : 16 = cczUseReadRoleCount (cczUseControlCut g) := by fin_cases g <;> rfl
    let e : Fin 16 ≃ Fin (cczUseReadRoleCount (cczUseControlCut g)) := finCongr hLen
    obtain ⟨k,rfl⟩ := e.surjective j
    change resolveUsePacket m (cczUseReadRole split tracks i (cczUseControlCut g) (Fin.cast hLen k)) ≠ _
    rw [cvqcPrivate12_readRole_controlled,cvqcPrivate12_resolve_controlled]
    rcases controlledEndpointEquiv split tracks (.inl (cvqcPrivate12_bellSlots k)) with x | (x | x)
    · intro h
      fin_cases g <;> fin_cases x <;> cases h
    all_goals intro h; cases h
  fin_cases s
  · change Fin 6 at r
    fin_cases r
    · intro h; cases h
    · intro h
      have hRole := (cvqcPrivate12_resolve_hadamard m i 0 0).symm.trans h
      cases hRole
    all_goals intro h; cases h
  · change Fin 2 at r
    fin_cases r
    · intro h
      have hRole := (cvqcPrivate12_resolve_hadamard m i 0 1).symm.trans h
      cases hRole
    · intro h; cases h
  · change Fin 2 at r
    fin_cases r
    · intro h; cases h
    · intro h
      have hRole := (cvqcPrivate12_resolve_hadamard m i 1 0).symm.trans h
      cases hRole
  · exact hControlled 0 r
  · change Fin 2 at r
    fin_cases r
    · intro h
      have hRole := (cvqcPrivate12_resolve_gadget m i 0 ((false,false,1),1)).symm.trans h
      cases hRole
    · intro h
      have hRole := (cvqcPrivate12_resolve_hadamard m i 2 0).symm.trans h
      cases hRole
  · change Fin 1 at r
    fin_cases r
    intro h; cases h
  · exact hControlled 1 r
  · change Fin 1 at r
    fin_cases r
    intro h; cases h
  · exact hControlled 2 r
  · change Fin 2 at r
    fin_cases r
    · intro h
      have hRole := (cvqcPrivate12_resolve_gadget m i 2 ((false,false,1),1)).symm.trans h
      cases hRole
    · intro h
      have hRole := (cvqcPrivate12_resolve_hadamard m i 3 0).symm.trans h
      cases hRole

/-- Replacing the selected physical member in each controlled group only
renames that member's actual packet coordinates. -/
theorem cczUseReadRole_pair_cases (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (m m' : Fin 14 → Fin 3 → Bool) (i : Fin 14) (P : CCZResolvedUsePacket → CCZResolvedUsePacket → Prop)
    (hIncoming : ∀ r, P (.inl r) (.inl r))
    (hHadamard : ∀ g e, P (.inr (CCZNodeAuxPacket.useH i g e)) (.inr (CCZNodeAuxPacket.useH i g e)))
    (hGadget : ∀ (g : Fin 3) (e : Distillation.GadgetMemberEndpoint 2),
      P (.inr (CCZNodeAuxPacket.gadget i g ((m i g,e.1),e.2)))
        (.inr (CCZNodeAuxPacket.gadget i g ((m' i g,e.1),e.2))))
    (hLower : ∀ g r, P (.inr (CCZNodeAuxPacket.lower i g r)) (.inr (CCZNodeAuxPacket.lower i g r)))
    (s : Fin 10) (r : Fin (cczUseReadRoleCount s)) :
    P (resolveUsePacket m (cczUseReadRole split tracks i s r))
      (resolveUsePacket m' (cczUseReadRole split tracks i s r)) := by
  have H (g : Fin 4) (e : Fin 2) :
      P (resolveUsePacket m (useHadamard i g e)) (resolveUsePacket m' (useHadamard i g e)) := by
    rw [cvqcPrivate12_resolve_hadamard,cvqcPrivate12_resolve_hadamard]
    exact hHadamard g e
  have G (g : Fin 3) (e : Distillation.GadgetMemberEndpoint 2) :
      P (resolveUsePacket m (useGadget i g e)) (resolveUsePacket m' (useGadget i g e)) := by
    rw [cvqcPrivate12_resolve_gadget,cvqcPrivate12_resolve_gadget]
    exact hGadget g e
  have C (g : Fin 3) (j : Fin (cczUseReadRoleCount (cczUseControlCut g))) :
      P (resolveUsePacket m (cczUseReadRole split tracks i (cczUseControlCut g) j))
        (resolveUsePacket m' (cczUseReadRole split tracks i (cczUseControlCut g) j)) := by
    have hLen : 16 = cczUseReadRoleCount (cczUseControlCut g) := by fin_cases g <;> rfl
    let e : Fin 16 ≃ Fin (cczUseReadRoleCount (cczUseControlCut g)) := finCongr hLen
    obtain ⟨k,rfl⟩ := e.surjective j
    change P (resolveUsePacket m (cczUseReadRole split tracks i (cczUseControlCut g) (Fin.cast hLen k)))
      (resolveUsePacket m' (cczUseReadRole split tracks i (cczUseControlCut g) (Fin.cast hLen k)))
    simp only [cvqcPrivate12_readRole_controlled,cvqcPrivate12_resolve_controlled]
    rcases controlledEndpointEquiv split tracks (.inl (cvqcPrivate12_bellSlots k)) with x | (x | x)
    · fin_cases g <;> fin_cases x
      · exact hIncoming 0
      · exact hHadamard 1 1
      · exact hGadget 0 ((false,false,0),1)
      · exact hIncoming 2
      · exact hHadamard 2 1
      · exact hGadget 1 ((false,false,1),1)
    · exact hGadget _ _
    · exact hLower _ _
  fin_cases s
  · change Fin 6 at r
    fin_cases r <;> first | exact hIncoming _ | exact H 0 0
  · change Fin 2 at r
    fin_cases r <;> first | exact hIncoming _ | exact H 0 1
  · change Fin 2 at r
    fin_cases r <;> first | exact hIncoming _ | exact H 1 0
  · exact C 0 r
  · change Fin 2 at r
    fin_cases r
    · exact G 0 ((false,false,1),1)
    · exact H 2 0
  · change Fin 1 at r
    fin_cases r
    exact hIncoming _
  · exact C 1 r
  · change Fin 1 at r
    fin_cases r
    exact hIncoming _
  · exact C 2 r
  · change Fin 2 at r
    fin_cases r
    · exact G 2 ((false,false,1),1)
    · exact H 3 0

/-- Every controlled-gadget operand belongs to its actually selected
member. A command never changes the alternative member bank. -/
theorem cczUseReadRole_selected_cases (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (member : Fin 14 → Fin 3 → Bool) (i : Fin 14) (P : CCZResolvedUsePacket → Prop)
    (hIncoming : ∀ r, P (.inl r))
    (hHadamard : ∀ g e, P (.inr (CCZNodeAuxPacket.useH i g e)))
    (hGadget : ∀ (g : Fin 3) (e : Distillation.GadgetMemberEndpoint 2),
      P (.inr (CCZNodeAuxPacket.gadget i g ((member i g,e.1),e.2))))
    (hLower : ∀ g r, P (.inr (CCZNodeAuxPacket.lower i g r)))
    (s : Fin 10) (r : Fin (cczUseReadRoleCount s)) :
    P (resolveUsePacket member (cczUseReadRole split tracks i s r)) :=
  cczUseReadRole_pair_cases split tracks member member i (fun q _ => P q) hIncoming hHadamard hGadget hLower s r

/-- Each resolved read role uses an incoming packet or one of the exact
fresh injection auxiliaries at the current use coordinate. -/
theorem cczUseReadRole_cases (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (member : Fin 14 → Fin 3 → Bool) (i : Fin 14) (P : CCZResolvedUsePacket → Prop)
    (hIncoming : ∀ r, P (.inl r))
    (hHadamard : ∀ g e, P (.inr (CCZNodeAuxPacket.useH i g e)))
    (hGadget : ∀ g e, P (.inr (CCZNodeAuxPacket.gadget i g e)))
    (hLower : ∀ g r, P (.inr (CCZNodeAuxPacket.lower i g r)))
    (s : Fin 10) (r : Fin (cczUseReadRoleCount s)) :
    P (resolveUsePacket member (cczUseReadRole split tracks i s r)) :=
  cczUseReadRole_selected_cases split tracks member i P hIncoming hHadamard
    (fun g e => hGadget g ((member i g,e.1),e.2)) hLower s r

/-- A native H pair is opened exactly at its Bell group. -/
def cczUseOpenHadamard (g : Fin 4) : Fin 10 := ![0,2,4,9] g

/-- All operands are incoming packets or resources that are opened by this
point in the original chronology. The same statement covers the CNOT
preludes, so unopened auxiliary pairs remain coherent. -/
inductive CCZUseOpened (i : Fin 14) (s : Fin 10) : CCZResolvedUsePacket → Prop where
  | incoming (r : Fin 6) : CCZUseOpened i s (.inl r)
  | hadamard (g : Fin 4) (e : Fin 2) (h : (cczUseOpenHadamard g).val ≤ s.val) :
      CCZUseOpened i s (.inr (CCZNodeAuxPacket.useH i g e))
  | gadget (g : Fin 3) (e : Distillation.GadgetEndpoint 2) (h : (cczUseControlCut g).val ≤ s.val) :
      CCZUseOpened i s (.inr (CCZNodeAuxPacket.gadget i g e))
  | lower (g : Fin 3) (r : Fin 2) (h : (cczUseControlCut g).val ≤ s.val) :
      CCZUseOpened i s (.inr (CCZNodeAuxPacket.lower i g r))

theorem cczUseReadRole_opened (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (s : Fin 10) (r : Fin (cczUseReadRoleCount s)) :
    CCZUseOpened i s (resolveUsePacket m (cczUseReadRole split tracks i s r)) := by
  have hControlled (g : Fin 3) (j : Fin (cczUseReadRoleCount (cczUseControlCut g))) :
      CCZUseOpened i (cczUseControlCut g) (resolveUsePacket m (cczUseReadRole split tracks i (cczUseControlCut g) j)) := by
    have hLen : 16 = cczUseReadRoleCount (cczUseControlCut g) := by fin_cases g <;> rfl
    let e : Fin 16 ≃ Fin (cczUseReadRoleCount (cczUseControlCut g)) := finCongr hLen
    obtain ⟨k,hk⟩ := e.surjective j
    have hRead : cczUseReadRole split tracks i (cczUseControlCut g) (e k) = _ := cvqcPrivate12_readRole_controlled split tracks i g k
    rw [← hk,hRead,cvqcPrivate12_resolve_controlled]
    clear hRead hk j e hLen
    rcases controlledEndpointEquiv split tracks (.inl (cvqcPrivate12_bellSlots k)) with x | (x | x)
    · fin_cases g <;> fin_cases x
      · exact .incoming _
      · exact .hadamard 1 1 (by decide)
      · exact .gadget 0 ((m i 0,false,false,0),1) (by decide)
      · exact .incoming _
      · exact .hadamard 2 1 (by decide)
      · exact .gadget 1 ((m i 1,false,false,1),1) (by decide)
    · exact .gadget g ((m i g,x.1),x.2) le_rfl
    · exact .lower g x le_rfl
  fin_cases s
  · change Fin 6 at r
    fin_cases r <;> first | exact .incoming _ | exact (cvqcPrivate12_resolve_hadamard m i 0 0) ▸ CCZUseOpened.hadamard 0 0 (by decide)
  · change Fin 2 at r
    fin_cases r <;> first | exact .incoming _ | exact (cvqcPrivate12_resolve_hadamard m i 0 1) ▸ CCZUseOpened.hadamard 0 1 (by decide)
  · change Fin 2 at r
    fin_cases r <;> first | exact .incoming _ | exact (cvqcPrivate12_resolve_hadamard m i 1 0) ▸ CCZUseOpened.hadamard 1 0 (by decide)
  · exact hControlled 0 r
  · change Fin 2 at r
    fin_cases r
    · exact (cvqcPrivate12_resolve_gadget m i 0 ((false,false,1),1)) ▸ CCZUseOpened.gadget 0 _ (by decide)
    · exact (cvqcPrivate12_resolve_hadamard m i 2 0) ▸ CCZUseOpened.hadamard 2 0 (by decide)
  · change Fin 1 at r
    fin_cases r
    exact .incoming _
  · exact hControlled 1 r
  · change Fin 1 at r
    fin_cases r
    exact .incoming _
  · exact hControlled 2 r
  · change Fin 2 at r
    fin_cases r
    · exact (cvqcPrivate12_resolve_gadget m i 2 ((false,false,1),1)) ▸ CCZUseOpened.gadget 2 _ (by decide)
    · exact (cvqcPrivate12_resolve_hadamard m i 3 0) ▸ CCZUseOpened.hadamard 3 0 (by decide)

private def cvqcPrivate12_firstHRecipientRead (g : Fin 4) : Option (Fin 10) := ![some 1,some 3,some 8,none] g

private def cvqcPrivate12_controlledUpperRead (g : Fin 3) (r : Fin 2) : Option (Fin 10) :=
  ![![some 6,some 4],![none,some 8],![none,some 9]] g r

private def cvqcPrivate12_controlledPacketRead (g : Fin 3) (e : Distillation.GadgetEndpoint 2) : Option (Fin 10) :=
  let (_,input,lower,r) := e.1
  if e.2 = 0 ∨ input = true then some (cczUseControlCut g)
  else if lower then none else cvqcPrivate12_controlledUpperRead g r

/-- The original cut at which a physical packet can be reported. Recipient
packets receive their later measurement time, and retained lower tracks
and final output packets have no later report. -/
def cczUsePacketReadTime : CCZResolvedUsePacket → Option (Fin 10)
  | .inl r => some (![3,2,6,7,5,0] r)
  | .inr (.inr (.inr (.inr (.inl (g,e))))) =>
      match CCZNodeAuxPacket.hadamardRoster.symm g with
      | .inl (_,h) => if e = 0 then some (cczUseOpenHadamard h) else cvqcPrivate12_firstHRecipientRead h
      | .inr _ => none
  | .inr (.inr (.inr (.inr (.inr (.inl (_,g,e)))))) => cvqcPrivate12_controlledPacketRead g e
  | .inr (.inr (.inr (.inr (.inr (.inr (_,g,_)))))) => some (cczUseControlCut g)
  | _ => none

private theorem cvqcPrivate12_cczUsePacketReadTime_hadamard (i : Fin 14) (g : Fin 4) (e : Fin 2) :
    cczUsePacketReadTime (.inr (CCZNodeAuxPacket.useH i g e)) =
      if e = 0 then some (cczUseOpenHadamard g) else cvqcPrivate12_firstHRecipientRead g := by
  change (match CCZNodeAuxPacket.hadamardRoster.symm (CCZNodeAuxPacket.hadamardRoster (.inl (i,g))) with
    | .inl (_,h) => if e = 0 then some (cczUseOpenHadamard h) else cvqcPrivate12_firstHRecipientRead h
    | .inr _ => none) = _
  rw [Equiv.symm_apply_apply]

/-- The number of measured operands in each original group. Prelude-only
operands follow those coordinates in the original packet word. -/
def cczUseMeasuredCount (s : Fin 10) : ℕ := ![2,1,2,16,2,1,16,1,16,2] s

def cczUseMeasuredRole (s : Fin 10) : Fin (cczUseMeasuredCount s) ↪ Fin (cczUseReadRoleCount s) :=
  Fin.castLEEmb (by fin_cases s <;> decide)

/-- Every measured packet belongs to just this original report group.
Reusing a resource output as a later working input therefore preserves
all previous report coordinates. -/
theorem cczUseMeasuredRole_time (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (s : Fin 10) (r : Fin (cczUseMeasuredCount s)) :
    cczUsePacketReadTime (resolveUsePacket m (cczUseReadRole split tracks i s (cczUseMeasuredRole s r))) = some s := by
  have hControlled (g : Fin 3) (p : Fin 8 × Bool) :
      cczUsePacketReadTime (resolveUsePacket m (cczUseReadRole split tracks i (cczUseControlCut g)
        (cczUseControlledRoleIndex g p))) = some (cczUseControlCut g) := by
    change cczUsePacketReadTime (resolveUsePacket m (cczUseReadRole split tracks i (cczUseControlCut g)
      (Fin.cast (by fin_cases g <;> rfl) (cvqcPrivate12_bellSlots.symm p)))) = _
    rw [cvqcPrivate12_readRole_controlled,cvqcPrivate12_bellSlots.apply_symm_apply,cvqcPrivate12_resolve_controlled]
    rcases he : controlledEndpointEquiv split tracks (.inl p) with z | (⟨⟨input,lower,r⟩,j⟩ | z)
    · fin_cases g <;> fin_cases z <;> first | rfl | (
        change cczUsePacketReadTime (.inr (CCZNodeAuxPacket.useH i _ 1)) = _
        rw [cvqcPrivate12_cczUsePacketReadTime_hadamard]
        rfl)
    · by_cases h : j = 0 ∨ input = true
      · change (if j = 0 ∨ input = true then some (cczUseControlCut g)
          else if lower then none else cvqcPrivate12_controlledUpperRead g r) = _
        rw [if_pos h]
      · have hj : j = 1 := by fin_cases j <;> first | rfl | exact (h (Or.inl rfl)).elim
        have hi : input = false := Bool.eq_false_of_not_eq_true fun hI => h (Or.inr hI)
        subst input j
        have he' : controlledEndpointEquiv split tracks (.inr (tracks.symm (lower,r))) =
            .inr (.inl ((false,lower,r),1)) := by
          rw [controlledEndpointEquiv_output,tracks.apply_symm_apply]
        have hn := (controlledEndpointEquiv split tracks).injective (he.trans he'.symm)
        cases hn
    · rfl
  have hControlled' (g : Fin 3) (j : Fin (cczUseReadRoleCount (cczUseControlCut g))) :
      cczUsePacketReadTime (resolveUsePacket m (cczUseReadRole split tracks i (cczUseControlCut g) j)) = some (cczUseControlCut g) := by
    obtain ⟨p,rfl⟩ := (cczUseControlledRoleIndex g).surjective j
    exact hControlled g p
  fin_cases s
  · change Fin 2 at r
    fin_cases r
    · rfl
    · change cczUsePacketReadTime (resolveUsePacket m (useHadamard i 0 0)) = _
      rw [cvqcPrivate12_resolve_hadamard,cvqcPrivate12_cczUsePacketReadTime_hadamard]
      rfl
  · change Fin 1 at r
    have hr : r = 0 := Subsingleton.elim _ _
    rw [hr]
    change cczUsePacketReadTime (resolveUsePacket m (useHadamard i 0 1)) = _
    rw [cvqcPrivate12_resolve_hadamard,cvqcPrivate12_cczUsePacketReadTime_hadamard]
    rfl
  · change Fin 2 at r
    fin_cases r
    · rfl
    · change cczUsePacketReadTime (resolveUsePacket m (useHadamard i 1 0)) = _
      rw [cvqcPrivate12_resolve_hadamard,cvqcPrivate12_cczUsePacketReadTime_hadamard]
      rfl
  · exact hControlled' 0 _
  · change Fin 2 at r
    fin_cases r
    · change cczUsePacketReadTime (resolveUsePacket m (useGadget i 0 ((false,false,1),1))) = _
      rw [cvqcPrivate12_resolve_gadget]
      rfl
    · change cczUsePacketReadTime (resolveUsePacket m (useHadamard i 2 0)) = _
      rw [cvqcPrivate12_resolve_hadamard,cvqcPrivate12_cczUsePacketReadTime_hadamard]
      rfl
  · change Fin 1 at r
    have hr : r = 0 := Subsingleton.elim _ _
    rw [hr]
    rfl
  · exact hControlled' 1 _
  · change Fin 1 at r
    have hr : r = 0 := Subsingleton.elim _ _
    rw [hr]
    rfl
  · exact hControlled' 2 _
  · change Fin 2 at r
    fin_cases r
    · change cczUsePacketReadTime (resolveUsePacket m (useGadget i 2 ((false,false,1),1))) = _
      rw [cvqcPrivate12_resolve_gadget]
      rfl
    · change cczUsePacketReadTime (resolveUsePacket m (useHadamard i 3 0)) = _
      rw [cvqcPrivate12_resolve_hadamard,cvqcPrivate12_cczUsePacketReadTime_hadamard]
      rfl

/-- The later native command never touches packet coordinates already
reported at a prior group, including its extra prelude CNOT target. -/
theorem cczUseReadRole_preserves_prior (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (past now : Fin 10) (h : past.val < now.val)
    (r : Fin (cczUseReadRoleCount now)) :
    cczUsePacketReadTime (resolveUsePacket m (cczUseReadRole split tracks i now r)) ≠ some past := by
  intro he
  have hMeasured (j : Fin (cczUseMeasuredCount now)) (hj : cczUseMeasuredRole now j = r) : False := by
    rw [← hj,cczUseMeasuredRole_time] at he
    exact (Nat.ne_of_lt h) (congrArg Fin.val (Option.some.inj he)).symm
  have hFull : ∀ s : Fin 10, 2 ≤ s.val → cczUseMeasuredCount s = cczUseReadRoleCount s := by
    intro s hs
    fin_cases s
    · change 2 ≤ 0 at hs
      omega
    · change 2 ≤ 1 at hs
      omega
    all_goals rfl
  by_cases hLarge : 2 ≤ now.val
  · exact hMeasured (r.cast (hFull now hLarge).symm) (Fin.ext rfl)
  · have hn : now = 1 := Fin.ext (by omega)
    subst now
    change Fin 2 at r
    fin_cases r
    · exact hMeasured (0 : Fin 1) rfl
    · have ho : past = 0 := Fin.ext (by omega)
      subst past
      cases he

/-- A grouped read consumes only the public member choices already
announced for this invocation by its current controlled Bell cut. -/
theorem cczUseReadRole_agrees (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (m m' : Fin 14 → Fin 3 → Bool) (i : Fin 14) (s : Fin 10)
    (hKnown : ∀ g, (cczUseControlCut g).val ≤ s.val → m i g = m' i g)
    (r : Fin (cczUseReadRoleCount s)) :
    resolveUsePacket m (cczUseReadRole split tracks i s r) = resolveUsePacket m' (cczUseReadRole split tracks i s r) := by
  have hControlled (g : Fin 3) (h : ∀ t, (cczUseControlCut t).val ≤ (cczUseControlCut g).val → m i t = m' i t)
      (j : Fin (cczUseReadRoleCount (cczUseControlCut g))) :
      resolveUsePacket m (cczUseReadRole split tracks i (cczUseControlCut g) j) =
        resolveUsePacket m' (cczUseReadRole split tracks i (cczUseControlCut g) j) := by
    have hLen : 16 = cczUseReadRoleCount (cczUseControlCut g) := by fin_cases g <;> rfl
    let e : Fin 16 ≃ Fin (cczUseReadRoleCount (cczUseControlCut g)) := finCongr hLen
    obtain ⟨k,hk⟩ := e.surjective j
    have hh : cczUseReadRole split tracks i (cczUseControlCut g) (e k) = _ := cvqcPrivate12_readRole_controlled split tracks i g k
    rw [← hk,hh,cvqcPrivate12_resolve_controlled,cvqcPrivate12_resolve_controlled]
    rcases controlledEndpointEquiv split tracks (.inl (cvqcPrivate12_bellSlots k)) with x | (x | x)
    · fin_cases g <;> fin_cases x <;> try rfl
      · change Sum.inr (CCZNodeAuxPacket.upper i 0 (m i 0) 0) = Sum.inr (CCZNodeAuxPacket.upper i 0 (m' i 0) 0)
        rw [h 0 (by decide)]
      · change Sum.inr (CCZNodeAuxPacket.upper i 1 (m i 1) 1) = Sum.inr (CCZNodeAuxPacket.upper i 1 (m' i 1) 1)
        rw [h 1 (by decide)]
    · change Sum.inr (CCZNodeAuxPacket.gadget i g ((m i g,x.1),x.2)) =
        Sum.inr (CCZNodeAuxPacket.gadget i g ((m' i g,x.1),x.2))
      rw [h g le_rfl]
    · rfl
  fin_cases s
  · change Fin 6 at r
    fin_cases r <;> first | rfl | exact (cvqcPrivate12_resolve_hadamard m i 0 0).trans (cvqcPrivate12_resolve_hadamard m' i 0 0).symm
  · change Fin 2 at r
    fin_cases r <;> first | rfl | exact (cvqcPrivate12_resolve_hadamard m i 0 1).trans (cvqcPrivate12_resolve_hadamard m' i 0 1).symm
  · change Fin 2 at r
    fin_cases r <;> first | rfl | exact (cvqcPrivate12_resolve_hadamard m i 1 0).trans (cvqcPrivate12_resolve_hadamard m' i 1 0).symm
  · exact hControlled 0 hKnown r
  · change Fin 2 at r
    fin_cases r
    · refine (cvqcPrivate12_resolve_gadget m i 0 ((false,false,1),1)).trans ?_
      rw [hKnown 0 (by decide)]
      exact (cvqcPrivate12_resolve_gadget m' i 0 ((false,false,1),1)).symm
    · exact (cvqcPrivate12_resolve_hadamard m i 2 0).trans (cvqcPrivate12_resolve_hadamard m' i 2 0).symm
  · change Fin 1 at r
    fin_cases r
    rfl
  · exact hControlled 1 hKnown r
  · change Fin 1 at r
    fin_cases r
    rfl
  · exact hControlled 2 hKnown r
  · change Fin 2 at r
    fin_cases r
    · refine (cvqcPrivate12_resolve_gadget m i 2 ((false,false,1),1)).trans ?_
      rw [hKnown 2 (by decide)]
      exact (cvqcPrivate12_resolve_gadget m' i 2 ((false,false,1),1)).symm
    · exact (cvqcPrivate12_resolve_hadamard m i 3 0).trans (cvqcPrivate12_resolve_hadamard m' i 3 0).symm

end QSampVerif.TriorthogonalCCZ

end


