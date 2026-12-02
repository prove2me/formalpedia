-- Prove2me | Definitions.hex_94.hex_23.Def_APFK1_FiniteRecordScore
-- name    : APFK1_FiniteRecordScore
-- status  : Definition
-- author  : @FiniteUniverse
-- created : 2026-12-02T03:30:01.347394+00:00
-- url     : https://prove2.me/theorems/94237a76-0851-5900-a7aa-1689bac912a2
-- title:
--   The finite score of shared records
-- statement:
--   For a selected finite family of distinctions, a record is needed by a subfamily when every original protocol serving it keeps that record. A distinction is party to a record when adding the distinction to some subfamily makes that record newly needed. On a supplied finite set of kept records, the score of two distinctions is the sum of the weights of records to which both are party. The module defines the resulting finite table, its bilinear extension on coefficients, and the tests for positivity and faithfulness.
-- source:
--   Foundation Inputs 2026-11-28.1, SHA256 4ef699503e98598357e5f143f7d0022e40121941678b9cd24052d47010709f80. Paper 5 Quantum Structure Supplement v7.33, finite ledger and bilinear score, lines 255–320 and 353–391. Source predicates and finite incidence form from RecordK1 and the November 21 original occupancy assembly. The coefficient vectors are mathematical arguments of the form.

import Definitions.hex_da.hex_89.Def_APFB06_ExtensionalJoint
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic

/-! Finite support and the incidence Gram form on the original protocol's record needs. -/
namespace APFOccupantScore
section
set_option autoImplicit false

namespace APFPaper5.K1

variable {ι : Type*} [DecidableEq ι]

def markClass (i : ι) : ι → ℝ := fun k => if k = i then 1 else 0

end APFPaper5.K1
end

section
set_option autoImplicit false

namespace APFPaper5.K1

variable {VP VE : Type*} [AddCommGroup VP] [Module ℝ VP] [AddCommGroup VE] [Module ℝ VE]

def IsBilinear (C : VE → VP → ℝ) : Prop :=
  (∀ e e' p, C (e + e') p = C e p + C e' p) ∧ (∀ (r : ℝ) e p, C (r • e) p = r * C e p) ∧
  (∀ e p p', C e (p + p') = C e p + C e p') ∧ (∀ (r : ℝ) e p, C e (r • p) = r * C e p)

def IsNondegenerate (C : VE → VP → ℝ) : Prop :=
  (∀ e, (∀ p, C e p = 0) → e = 0) ∧ (∀ p, (∀ e, C e p = 0) → p = 0)

def Linearizes {P E : Type*} (s : E → P → ℝ) (prepClass : P → VP) (testClass : E → VE)
    (C : VE → VP → ℝ) : Prop :=
  ∀ e p, C (testClass e) (prepClass p) = s e p

def FaithfulNonnegDiagonal (C : VE → VP → ℝ) (theta : VP ≃ₗ[ℝ] VE) : Prop :=
  (∀ x, 0 ≤ C (theta x) x) ∧ (∀ x, C (theta x) x = 0 → x = 0)

noncomputable def ledgerForm (C : VE → VP → ℝ) (theta : VP ≃ₗ[ℝ] VE) (x y : VP) : ℝ :=
  (C (theta x) y + C (theta y) x) / 2

noncomputable def orientationForm (C : VE → VP → ℝ) (theta : VP ≃ₗ[ℝ] VE) (x y : VP) : ℝ :=
  (C (theta x) y - C (theta y) x) / 2

end APFPaper5.K1
end

section
set_option autoImplicit false

namespace APFPaper5.K1

universe u v

variable {ι : Type u} [Fintype ι] {W : Type v} [Fintype W]

def tableForm (G : ι → ι → ℝ) (x y : ι → ℝ) : ℝ := ∑ i, ∑ j, x i * G i j * y j

def ind (b : Bool) : ℝ := if b then 1 else 0

def atomTable (w : W → ℝ) (mark : ι → W → Bool) (i j : ι) : ℝ :=
  ∑ a, w a * (ind (mark i a) * ind (mark j a))

end APFPaper5.K1
end

section
set_option autoImplicit false

namespace APFPaper5.K1

universe u v

variable {D : Type u} {W : Type v}

def PartyTo [DecidableEq D] (keeps : Finset D → W → Bool) (d : D) (a : W) : Prop :=
  ∃ S : Finset D, keeps (insert d S) a = true ∧ keeps S a = false

noncomputable def partyMark [DecidableEq D] (keeps : Finset D → W → Bool) (d : D) (a : W) : Bool :=
  @decide (PartyTo keeps d a) (Classical.propDecidable _)

noncomputable def partyScore [Fintype D] [DecidableEq D] [Fintype W] (w : W → ℝ)
    (keeps : Finset D → W → Bool) (i j : D) : ℝ :=
  atomTable w (partyMark keeps) i j

end APFPaper5.K1
end

section
set_option autoImplicit false

namespace APFPaper5.K1

variable {D P R Record : Type*}

def SourceServes (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
    (usesToRealize : P → D → Set Record → Prop) (p : P) (S : Finset D) : Prop :=
  APFB06.Serves maintained sufficient usesToRealize p S

def sourceNeeds (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
    (usesToRealize : P → D → Set Record → Prop) (S : Finset D) : Set Record :=
  {a | ∀ p : P, SourceServes maintained sufficient usesToRealize p S → a ∈ maintained p}

noncomputable def sourceKeeps {ι : Type*} [DecidableEq D] (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (dist : ι → D) (S : Finset ι) (a : Record) : Bool :=
  @decide (a ∈ sourceNeeds maintained sufficient usesToRealize (S.image dist))
    (Classical.propDecidable _)

end APFPaper5.K1
end

section
set_option autoImplicit false

open APFPaper5.K1

namespace APFPaper1.Source

section

variable {D P Record : Type*}

variable (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
  (usesToRealize : P → D → Set Record → Prop)

def DrawsExactly (tested : D → Prop) (p : P) (S : Finset D) : Prop :=
  SourceServes maintained sufficient usesToRealize p S ∧
    ∀ d : D, tested d →
      (∃ sigma : Set Record,
        sigma ⊆ maintained p ∧ sufficient p sigma d ∧ usesToRealize p d sigma) → d ∈ S

def EveryPartDrawnAlone (tested : D → Prop) (S0 : Finset D) : Prop :=
  ∀ S : Finset D, S ⊆ S0 →
    ∃ q : P, DrawsExactly maintained sufficient usesToRealize tested q S

end

end APFPaper1.Source
end

section
set_option autoImplicit false

open _root_.APFOccupantScore.APFPaper1.Source APFPaper5.K1

namespace APFLoFAshby.RecordKernel

variable {D P Record ι : Type*} [DecidableEq D] [Fintype ι] [DecidableEq ι]

noncomputable def scopedKeeping (K : Finset Record)
    (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
    (uses : P → D → Set Record → Prop) (dist : ι → D) :
    Finset ι → ↥K → Bool :=
  fun S a => sourceKeeps maintained sufficient uses dist S a.val

noncomputable def scopedScore (K : Finset Record) (w : Record → ℝ)
    (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
    (uses : P → D → Set Record → Prop) (dist : ι → D) : ι → ι → ℝ :=
  partyScore (fun a : ↥K => w a.val) (scopedKeeping K maintained sufficient uses dist)

end APFLoFAshby.RecordKernel
end

end APFOccupantScore


