-- Prove2me | Definitions.hex_ff.hex_b0.Def_DynStrings_Supplement_MachineAudit
-- name    : DynStrings_Supplement_MachineAudit
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-04T15:22:28.627458+00:00
-- url     : https://prove2.me/theorems/ffb039fd-78fd-56d8-9fdb-d2f7d66fba8e
-- title:
--   Word-RAM audit of persistent grammar space and operation costs
-- statement:
--   At each fixed snapshot, a machine audit chooses a total order extending the live parse order. It records correctness, random order laws, resident allocation charged to handles, grammar slots and order entries, and operation costs. The deletion ledger counts released grammar slots, retired order entries, and terminal dictionary calls. The relation between execution charges and ideal static charges is a parameter.
-- source:
--   Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space, Sections 7 and 11.2. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf

import Definitions.hex_83.hex_91.Def_DynStrings_Supplement_DynOps
import Definitions.hex_b3.hex_15.Def_DynStrings_Novelty
import Definitions.hex_d9.hex_68.Def_DynStrings_Supplement_NeededPairs

open DynStrings MeasureTheory ProbabilityTheory

namespace DynStrings.Supplement

/-- A total extension of the orders present in a particular execution snapshot.
It may depend on the execution prefix and changes when fresh gaps are drawn. -/
abbrev SnapshotOrders :=
  (w : ℕ) → (ℕ → ℕ → BitVec w) → List Op → ℕ → Coins →
    ℕ → StrSym ℕ → StrSym ℕ → Prop

noncomputable def snapshotGrammarWeight (ord : SnapshotOrders) (w : ℕ)
    (junk : ℕ → ℕ → BitVec w) (σ : List Op) (s : ℕ) (ω : Coins) : ℕ :=
  ∑ A ∈ (coll σ s).toFinset.biUnion (fun X => grammar (ord w junk σ s ω) X), A.weight

noncomputable def snapshotRelease (ord : SnapshotOrders) (w : ℕ)
    (junk : ℕ → ℕ → BitVec w) (σ : List Op) (s : ℕ) (x : HRef) (ω : Coins) : ℕ :=
  Grel (ord w junk σ s ω) (str σ x) (coll σ (s + 1))

noncomputable def removedOrderEntries (ord : SnapshotOrders) (w : ℕ)
    (junk : ℕ → ℕ → BitVec w) (σ : List Op) (s : ℕ) (x : HRef) (ω : Coins) : ℕ :=
  let lt := ord w junk σ s ω
  (neededPairs lt (str σ x ::ₘ coll σ (s + 1)) \ neededPairs lt (coll σ (s + 1))).ncard

/-- The numeric ledger before the substring bounds. Resident space is charged to handles,
grammar slots and needed order entries. Deletion is charged to exclusive slots, removed order
entries and terminal dictionary calls. The other operations have their own operation bounds. -/
structure MachineAudit (D : DataStructure)
    (chargeLaw : (Coins → ENNReal) → (Coins → ENNReal) → Prop :=
      fun f g => IdentDistrib f g coinLaw coinLaw) where
  ord : SnapshotOrders
  valid : ∀ w (junk : ℕ → ℕ → BitVec w) σ s ω, IsOrderFamily (ord w junk σ s ω)
  correct :
    ∀ w : ℕ, 2 ≤ w → ∀ (junk : ℕ → ℕ → BitVec w) (σ : List Op), WellFormed σ →
      Admissible w σ → ∀ ω : Coins,
        (initState D junk ω).isSome ∧
        ∀ (s : ℕ) (o : Op), σ[s]? = some o →
          ∃ r, opResult D junk σ ω s = some r ∧ AnswerOK D σ r o
  staticOrders : IsRandomOrders coinLaw (fun k ω => D.orders ω k)
  unionLaw :
    ∀ w : ℕ, 2 ≤ w → ∀ (junk : ℕ → ℕ → BitVec w) (σ : List Op), WellFormed σ →
      Admissible w σ → ∀ s ≤ σ.length,
        chargeLaw (fun ω => (snapshotGrammarWeight ord w junk σ s ω : ENNReal))
          (fun ω => (unionSize D σ s ω : ENNReal))
  releaseLaw :
    ∀ w : ℕ, 2 ≤ w → ∀ (junk : ℕ → ℕ → BitVec w) (σ : List Op), WellFormed σ →
      Admissible w σ → ∀ s x, σ[s]? = some (.delete x) →
        chargeLaw (fun ω => (snapshotRelease ord w junk σ s x ω : ENNReal))
          (fun ω => (Grel (D.orders ω) (str σ x) (coll σ (s + 1)) : ENNReal))
  residentSlots :
    ∃ A : ℝ, 0 < A ∧ ∀ w : ℕ, 2 ≤ w →
      ∀ (junk : ℕ → ℕ → BitVec w) (σ : List Op), WellFormed σ →
      Admissible w σ → ∀ s ≤ σ.length, ∀ ω,
        resident D junk σ ω s ≤ ENNReal.ofReal A *
          (1 + ((coll σ s).card : ENNReal) +
            ((neededPairs (ord w junk σ s ω) (coll σ s)).ncard : ENNReal) +
            (snapshotGrammarWeight ord w junk σ s ω : ENNReal))
  operationCosts :
    ∀ C : ℝ, 1 ≤ C → ∃ M : ℝ, 0 < M ∧
      ∀ w : ℕ, 2 ≤ w → ∀ (junk : ℕ → ℕ → BitVec w) (σ : List Op), WellFormed σ →
        Admissible w σ → ∀ η : ℝ, (2 : ℝ) ^ (-((w : ℝ) ^ C)) ≤ η → η < 1 →
          ∀ (s : ℕ) (o : Op), σ[s]? = some o →
            ((∀ x, o = .delete x →
              coinLaw {ω | ENNReal.ofReal (M * (1 + (removedOrderEntries ord w junk σ s x ω : ℝ) +
                  (enov 1 (str σ x) (coll σ (s + 1)) : ℝ) * tau 1 η)) +
                  ENNReal.ofReal M * (snapshotRelease ord w junk σ s x ω : ENNReal) <
                max (opTime D junk σ ω s) (opTransient D junk σ ω s)} ≤ ENNReal.ofReal (η / 2)) ∧
            ((∀ x, o ≠ .delete x) →
              coinLaw {ω | ENNReal.ofReal (M * timeBound σ s η o) <
                max (opTime D junk σ ω s) (opTransient D junk σ ω s)} ≤ ENNReal.ofReal η) ∧
            (∀ x, o = .get x → ∀ ω,
              opTime D junk σ ω s ≤ ENNReal.ofReal (M * (1 + (str σ x).length)) ∧
              opTransient D junk σ ω s ≤ ENNReal.ofReal (M * lg (str σ x).length)) ∧
            (∀ x y, o = .equal x y → ∀ ω,
              opTime D junk σ ω s ≤ ENNReal.ofReal M ∧
              opTransient D junk σ ω s ≤ ENNReal.ofReal M))

end DynStrings.Supplement


