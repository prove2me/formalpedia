-- Prove2me | Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T02:51:18.281554+00:00
-- url     : https://prove2.me/theorems/beff4cee-22aa-4817-97be-08a35a04edb3
-- title:
--   Haar OIs Add Haar
-- statement:
--   Definitions and structural lemmas for Haar OIs Add Haar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarOIsAddHaar.lean

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Theorems.hex_14.hex_69.Thm_GlobalTheory_AdelicUnitaryTop_compactSpace_adicCompletionIntegers
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.StdPairLoc
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped Matrix
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measFv GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.borelFv
variable {F : Type} [Field F] [NumberField F]
section Blocks
variable {R : Type} {n a m : ℕ}
def leftBlock (X : Matrix (Fin n) (Fin (a + m)) R) : Matrix (Fin n) (Fin a) R := fun i j => X i (Fin.castAdd m j)
def rightBlock' (X : Matrix (Fin n) (Fin (a + m)) R) : Matrix (Fin n) (Fin m) R := fun i j => X i (Fin.natAdd a j)
end Blocks
def InPow (v : Pl F) (c : ℕ) (x : Fv F v) : Prop := ((unifAt v : Fv F v) ^ c)⁻¹ * x ∈ v.adicCompletionIntegers F
def InGLO (v : Pl F) {p : ℕ} (A : Matrix (Fin p) (Fin p) (Fv F v)) : Prop :=
  (∀ i j, A i j ∈ v.adicCompletionIntegers F) ∧ A.det ≠ 0 ∧ A.det⁻¹ ∈ v.adicCompletionIntegers F
open Classical in

def stdBig (v : Pl F) (ν : (Fv F v)ˣ →* ℂˣ) {a m : ℕ} (X : Matrix (Fin a) (Fin (a + m)) (Fv F v)) : ℂ :=
  if h : InGLO v (leftBlock X) ∧ ∀ i j, InPow v (condExp ν) (rightBlock' X i j) then
    (((ν (Units.mk0 _ h.1.2.1))⁻¹ : ℂˣ) : ℂ) else 0
open Classical in

def stdSmall (v : Pl F) (ν : (Fv F v)ˣ →* ℂˣ) {a' a : ℕ} (Y : Matrix (Fin a') (Fin (a + a')) (Fv F v)) : ℂ :=
  if h : (∀ i j, InPow v (condExp ν) (leftBlock Y i j)) ∧ InGLO v (rightBlock' Y) then
    (((ν (Units.mk0 _ h.2.2.1))⁻¹ : ℂˣ) : ℂ) else 0
section Ins
variable {R : Type} [Zero R] {a b : ℕ}
def insB (Y : Matrix (Fin a) (Fin (a + b)) R) (t : Fin a → R) : Matrix (Fin a) (Fin (a + (b + 2))) R := fun i j =>
  if h₁ : j.1 < a then Y i ⟨j.1, by omega⟩ else if h₂ : j.1 = a then t i else if h₃ : j.1 = a + b + 1 then 0 else
    Y i ⟨j.1 - 1, by have := j.2; omega⟩
def insS (Y : Matrix (Fin b) (Fin (a + b)) R) (r : Fin (a + (b + 2)) → R) (c : Fin b → R) (l : R) :
    Matrix (Fin (b + 2)) (Fin (a + (b + 2))) R := fun i j =>
  if i0 : i.1 = 0 then (if j.1 = a + b + 1 then l else 0) else if i1 : i.1 = b + 1 then r j else
    if h₁ : j.1 < a then Y ⟨i.1 - 1, by have := i.2; omega⟩ ⟨j.1, by omega⟩ else if h₂ : j.1 = a then 0 else
      if h₃ : j.1 = a + b + 1 then c ⟨i.1 - 1, by have := i.2; omega⟩ else
        Y ⟨i.1 - 1, by have := i.2; omega⟩ ⟨j.1 - 1, by have := j.2; omega⟩
end Ins
def intInd (v : Pl F) {p r : ℕ} : Matrix (Fin p) (Fin r) (Fv F v) → ℂ :=
  Set.indicator {Y | ∀ i j, Y i j ∈ v.adicCompletionIntegers F} 1
def intPC (v : Pl F) : TopologicalSpace.PositiveCompacts (Fv F v) :=
  ⟨⟨v.adicCompletionIntegers F, isCompact_iff_compactSpace.2 (GlobalTheory.AdelicUnitaryTop.compactSpace_adicCompletionIntegers F v)⟩,
    ⟨0, mem_interior_iff_mem_nhds.2 ((Valued.isOpen_valuationSubring _).mem_nhds (zero_mem _))⟩⟩
def haarO (v : Pl F) : MeasureTheory.Measure (Fv F v) := MeasureTheory.Measure.addHaarMeasure (intPC v)
def haarVec (v : Pl F) (p : ℕ) : MeasureTheory.Measure (Fin p → Fv F v) := MeasureTheory.Measure.pi fun _ => haarO v
end GlobalTheory.StdPairLoc
end


