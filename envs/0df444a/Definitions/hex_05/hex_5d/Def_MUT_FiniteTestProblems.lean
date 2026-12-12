-- Prove2me | Definitions.hex_05.hex_5d.Def_MUT_FiniteTestProblems
-- name    : MUT_FiniteTestProblems
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:19:17.248101+00:00
-- url     : https://prove2.me/theorems/055ddf64-2949-58fc-bd3c-f5aa2158a9eb
-- title:
--   Explicit rational test models and finite controllers
-- statement:
--   A rational transition table, deterministic observation map, initial state, alarm labels, unary horizon and rational threshold define a finite comparison experiment. Observation-history policies choose actions after seeing the current observation. The alarm includes time zero and every state up to the horizon. A fixed finite controller supplies action and memory-update tables. Invalid encodings are rejected by each language's validity condition.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), explicitly specified model for the remaining questions, 2026-12-02. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU A05: the joint original/replica/monitor state is the explicitly supplied model. Coupling and monitor adequacy remain modeling obligations.

import Definitions.hex_93.hex_94.Def_MUT_TestResources
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
noncomputable section
namespace MindUploadingTheory

def testRatCode (q : ℚ) : List Bool :=
  [decide (q.num < 0)] ++ testNatCode q.num.natAbs ++ testNatCode q.den
def testRatListCode (xs : List ℚ) : List Bool :=
  testNatCode xs.length ++ xs.flatMap testRatCode

structure FiniteTestData where
  states : ℕ
  actions : ℕ
  observations : ℕ
  initial : ℕ
  obs : List ℕ
  alarm : List Bool
  transition : List ℚ
  horizon : ℕ
  threshold : ℚ

def finiteTestProbability (d : FiniteTestData) (s a t : ℕ) : ℚ :=
  d.transition.getD ((s * d.actions + a) * d.states + t) 0

def ValidFiniteTest (d : FiniteTestData) : Prop :=
  0 < d.states ∧ 0 < d.actions ∧ 0 < d.observations ∧
  d.initial < d.states ∧ d.obs.length = d.states ∧
  (∀ z ∈ d.obs, z < d.observations) ∧ d.alarm.length = d.states ∧
  d.transition.length = d.states * d.actions * d.states ∧
  (∀ q ∈ d.transition, 0 ≤ q) ∧
  (∀ s : Fin d.states, ∀ a : Fin d.actions,
    ∑ t : Fin d.states, finiteTestProbability d s.val a.val t.val = 1) ∧
  0 ≤ d.threshold ∧ d.threshold ≤ 1

def finiteTestCode (d : FiniteTestData) : List Bool :=
  testNatListCode [d.states,d.actions,d.observations,d.initial] ++
  testNatListCode d.obs ++ testBoolListCode d.alarm ++
  testRatListCode d.transition ++
  List.replicate d.horizon true ++ [false] ++ testRatCode d.threshold

abbrev FiniteTestPolicy (d : FiniteTestData) :=
  List ℕ → Fin d.actions

def finiteTestValue (d : FiniteTestData) (π : FiniteTestPolicy d) :
    ℕ → List ℕ → Fin d.states → ℚ
  | 0, _, s => if d.alarm.getD s.val false then 1 else 0
  | n+1, h, s =>
    if d.alarm.getD s.val false then 1 else
      let h' := h ++ [d.obs.getD s.val 0]
      ∑ t : Fin d.states,
        finiteTestProbability d s.val (π h').val t.val *
          finiteTestValue d π n h' t

def finiteTestInitialValue (d : FiniteTestData) (π : FiniteTestPolicy d) : ℚ :=
  if h : d.initial < d.states then
    finiteTestValue d π d.horizon [] ⟨d.initial,h⟩
  else 0

def PartialObservationTest : TestLanguage := fun w =>
  ∃ d : FiniteTestData, finiteTestCode d = w ∧ ValidFiniteTest d ∧
    ∃ π : FiniteTestPolicy d, d.threshold ≤ finiteTestInitialValue d π

def FullObservationTest : TestLanguage := fun w =>
  ∃ d : FiniteTestData, finiteTestCode d = w ∧ ValidFiniteTest d ∧
    d.observations = d.states ∧
    (∀ s : Fin d.states, d.obs.getD s.val 0 = s.val) ∧
    ∃ π : FiniteTestPolicy d, d.threshold ≤ finiteTestInitialValue d π

structure TestController where
  data : FiniteTestData
  memory : ℕ
  initialMemory : ℕ
  actionTable : List ℕ
  memoryTable : List ℕ

def ValidTestController (c : TestController) : Prop :=
  ValidFiniteTest c.data ∧ 0 < c.memory ∧ c.initialMemory < c.memory ∧
  c.actionTable.length = c.memory * c.data.observations ∧
  c.memoryTable.length = c.memory * c.data.observations ∧
  (∀ a ∈ c.actionTable, a < c.data.actions) ∧
  (∀ m ∈ c.memoryTable, m < c.memory)

def controllerTestValue (c : TestController) : ℕ → ℕ → Fin c.data.states → ℚ
  | 0, _, s => if c.data.alarm.getD s.val false then 1 else 0
  | n+1, m, s =>
    if c.data.alarm.getD s.val false then 1 else
      let j := m * c.data.observations + c.data.obs.getD s.val 0
      ∑ t : Fin c.data.states,
        finiteTestProbability c.data s.val (c.actionTable.getD j 0) t.val *
          controllerTestValue c n (c.memoryTable.getD j 0) t

def controllerTestInitialValue (c : TestController) : ℚ :=
  if h : c.data.initial < c.data.states then
    controllerTestValue c c.data.horizon c.initialMemory ⟨c.data.initial,h⟩
  else 0

def controllerTestCode (c : TestController) : List Bool :=
  testBoolListCode (finiteTestCode c.data) ++
  testNatListCode [c.memory,c.initialMemory] ++
  testNatListCode c.actionTable ++ testNatListCode c.memoryTable

def FixedControllerTest : TestLanguage := fun w =>
  ∃ c : TestController, controllerTestCode c = w ∧ ValidTestController c ∧
    c.data.threshold ≤ controllerTestInitialValue c

abbrev RandomizedFiniteTestPolicy (d : FiniteTestData) :=
  List ℕ → Fin d.actions → ℚ

def ValidRandomizedFiniteTestPolicy (d : FiniteTestData)
    (π : RandomizedFiniteTestPolicy d) : Prop :=
  (∀ h a, 0 ≤ π h a) ∧ ∀ h, ∑ a, π h a = 1

def randomizedFiniteTestValue (d : FiniteTestData)
    (π : RandomizedFiniteTestPolicy d) : ℕ → List ℕ → Fin d.states → ℚ
  | 0, _, s => if d.alarm.getD s.val false then 1 else 0
  | n+1, h, s =>
    if d.alarm.getD s.val false then 1 else
      let h' := h ++ [d.obs.getD s.val 0]
      ∑ a : Fin d.actions, ∑ t : Fin d.states,
        π h' a * finiteTestProbability d s.val a.val t.val *
          randomizedFiniteTestValue d π n h' t

def randomizedFiniteTestInitialValue (d : FiniteTestData)
    (π : RandomizedFiniteTestPolicy d) : ℚ :=
  if h : d.initial < d.states then
    randomizedFiniteTestValue d π d.horizon [] ⟨d.initial,h⟩
  else 0

end MindUploadingTheory


