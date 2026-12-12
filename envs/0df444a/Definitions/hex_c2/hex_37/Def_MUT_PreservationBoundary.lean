-- Prove2me | Definitions.hex_c2.hex_37.Def_MUT_PreservationBoundary
-- name    : MUT_PreservationBoundary
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:46:11.19191+00:00
-- url     : https://prove2.me/theorems/c2371a9e-8321-56a1-b95d-b4c73c754704
-- title:
--   Finite task risks and preservation boundaries
-- statement:
--   A finite candidate boundary determines an observation of the same world. The task-specific Bayes risk is the infimum over every deterministic decoder; cell risk separately minimizes each observation fiber. Robust risk is the supremum over the declared tasks. Optimality minimizes nonnegative declared cost subject to that robust risk. Probability, nonempty finite alphabets and nonnegative losses are explicit theorem hypotheses. A two-world example compares internal-only constant observations with access to one external bit. A resource-boundary constructor explicitly retains the internal coordinate X and chooses a candidate-dependent readout of the separate external coordinate Z.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, 2026-11-30, C06. Explicit finite-model specialization authorized on 2026-12-02. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Prod
import Definitions.hex_45.hex_9c.Def_MUT_FiniteLaws
open scoped BigOperators
noncomputable section
namespace MindUploadingTheory
structure MUTBoundaryModel (B Q W O A : Type) where
  mass : Q → W → ℝ
  observe : B → W → O
  loss : Q → W → A → ℝ
  cost : B → ℝ
def mutResourceBoundary {B Q X Z T A : Type}
    (mass : Q → X × Z → ℝ) (readExternal : B → Z → T)
    (loss : Q → X × Z → A → ℝ) (cost : B → ℝ) :
    MUTBoundaryModel B Q (X × Z) (X × T) A where
  mass := mass
  observe := fun b w => (w.1, readExternal b w.2)
  loss := loss
  cost := cost
def mutBoundaryExpected {B Q W O A : Type} [Fintype W]
    (m : MUTBoundaryModel B Q W O A) (b : B) (q : Q) (d : O → A) : ℝ :=
  ∑ w, m.mass q w * m.loss q w (d (m.observe b w))
def mutBoundaryCell {B Q W O A : Type} [Fintype W] [DecidableEq O]
    (m : MUTBoundaryModel B Q W O A) (b : B) (q : Q) (o : O) (a : A) : ℝ :=
  ∑ w, if m.observe b w = o then m.mass q w * m.loss q w a else 0
def mutBoundaryBayes {B Q W O A : Type} [Fintype W]
    (m : MUTBoundaryModel B Q W O A) (b : B) (q : Q) : ℝ :=
  sInf (Set.range (mutBoundaryExpected m b q))
def mutBoundaryCellRisk {B Q W O A : Type} [Fintype W] [Fintype O] [DecidableEq O]
    (m : MUTBoundaryModel B Q W O A) (b : B) (q : Q) : ℝ :=
  ∑ o, sInf (Set.range (mutBoundaryCell m b q o))
def mutBoundaryRisk {B Q W O A : Type} [Fintype W]
    (m : MUTBoundaryModel B Q W O A) (b : B) : ℝ :=
  sSup (Set.range (mutBoundaryBayes m b))
def mutBoundaryOptimal {B Q W O A : Type} [Fintype W]
    (m : MUTBoundaryModel B Q W O A) (ε : ℝ) (b : B) : Prop :=
  mutBoundaryRisk m b ≤ ε ∧
    ∀ c, mutBoundaryRisk m c ≤ ε → m.cost b ≤ m.cost c
def mutBinaryBoundary : MUTBoundaryModel Bool Unit Bool Bool Bool where
  mass := fun _ _ => 1 / 2
  observe := fun b w => if b then w else false
  loss := fun _ w a => if a = w then 0 else 1
  cost := fun b => if b then 1 else 0
end MindUploadingTheory


