-- Prove2me | Definitions.hex_36.hex_54.Def_MixedEFM_Algorithm7Output
-- name    : MixedEFM_Algorithm7Output
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:01:27.678256+00:00
-- url     : https://prove2.me/theorems/36546836-2fa4-5324-ab76-83f68456ac10
-- title:
--   Algorithm 7 — greedy expansion of meta-chores and the Case-II.2 allocation
-- statement:
--   A matching is an injection assigning every real meta-chore to a distinct agent. Algorithm 7 jointly maximizes matching value plus the selected recipient's non-negative residual value, breaks primary ties toward larger $|R_i^+|$, attaches all of that recipient's non-negative residual meta-goods, and repeats; it terminates when the pair chosen with this tie-break has $R_r^+=\emptyset$. Its Case-II.2 input is built from an Algorithm 6 output ($\widehat Z$ enumerated without repetition, $P$ the meta-goods and singleton loose goods). The Case-II.2 allocation assigns chore bundles according to the output matching and runs IMWM only on the unmatched-agent subtype for the residual meta-goods.
-- source:
--   arXiv:2511.04891v2, Algorithm 7, Figures 2, pp. 25-28, and Appendix A, pp. 33-35

import Definitions.hex_26.hex_f8.Def_MixedEFM_Algorithm2Output

noncomputable section

namespace MixedEFM

attribute [local instance] Classical.propDecidable

variable {Agent Item : Type} [Fintype Agent] [Nonempty Agent] [DecidableEq Agent]
  [Fintype Item] [DecidableEq Item]

/-- A matching covering all `k` real meta-chores, represented as their injective recipient map. -/
structure CoverMatching (k : ℕ) (Agent : Type) where
  recipient : Fin k → Agent
  injective_recipient : Function.Injective recipient

def matchingValue {k : ℕ} (w : Agent → Fin k → ℝ) (F : CoverMatching k Agent) : ℝ :=
  ∑ q, w (F.recipient q) q

def IsMaximumMatching {k : ℕ} (w : Agent → Fin k → ℝ)
    (F : CoverMatching k Agent) : Prop :=
  ∀ G : CoverMatching k Agent, matchingValue w G ≤ matchingValue w F

/-- `OPT(w)` of p.26.  All uses bind existence of a covering matching; the value set is finite
and therefore bounded. -/
def OPT {k : ℕ} (w : Agent → Fin k → ℝ) : ℝ :=
  sSup {x | ∃ F : CoverMatching k Agent, x = matchingValue w F}

/-- `V(w,v)` of p.26. -/
def V {k : ℕ} (w : Agent → Fin k → ℝ) (v : Agent → ℝ) : ℝ :=
  sSup {x | ∃ (F : CoverMatching k Agent) (q : Fin k),
    x = matchingValue w F + v (F.recipient q)}

structure ExpansionInput (Agent Item : Type) where
  k : ℕ
  chore : Fin k → Item
  P : Finset (Finset Item)

structure ExpansionState (Agent Item : Type) (D : ExpansionInput Agent Item) where
  attached : Fin D.k → Finset (Finset Item)
  residual : Finset (Finset Item)

namespace ExpansionState

def bundle (D : ExpansionInput Agent Item) (s : ExpansionState Agent Item D) (q : Fin D.k) : Finset Item :=
  insert (D.chore q) ((s.attached q).biUnion id)

def weights (I : Model Agent Item) (D : ExpansionInput Agent Item)
    (s : ExpansionState Agent Item D) : Agent → Fin D.k → ℝ :=
  fun i q => I.utility i (s.bundle D q)

def Rplus {D : ExpansionInput Agent Item} (I : Model Agent Item)
    (s : ExpansionState Agent Item D) (i : Agent) : Finset (Finset Item) :=
  s.residual.filter fun h => 0 ≤ I.utility i h

def residualValue {D : ExpansionInput Agent Item} (I : Model Agent Item)
    (s : ExpansionState Agent Item D) (i : Agent) : ℝ :=
  ∑ h ∈ s.Rplus I i, I.utility i h

end ExpansionState

/-- One iteration of Algorithm 7, including the primary score and the `|R⁺_r|` tie-break of
Equation (3). -/
def ExpansionStep (I : Model Agent Item) (D : ExpansionInput Agent Item)
    (s t : ExpansionState Agent Item D) : Prop :=
  ∃ (F : CoverMatching D.k Agent) (q : Fin D.k),
    (∀ (G : CoverMatching D.k Agent) (p : Fin D.k),
      matchingValue (s.weights I D) G + s.residualValue I (G.recipient p) ≤
        matchingValue (s.weights I D) F + s.residualValue I (F.recipient q)) ∧
    (∀ (G : CoverMatching D.k Agent) (p : Fin D.k),
      matchingValue (s.weights I D) G + s.residualValue I (G.recipient p) =
          matchingValue (s.weights I D) F + s.residualValue I (F.recipient q) →
      (s.Rplus I (G.recipient p)).card ≤ (s.Rplus I (F.recipient q)).card) ∧
    (s.Rplus I (F.recipient q)).Nonempty ∧
    t.attached = Function.update s.attached q
      (s.attached q ∪ s.Rplus I (F.recipient q)) ∧
    t.residual = s.residual \ s.Rplus I (F.recipient q)

/-- Line 10 of Algorithm 7: the pair `(F, r)` chosen by Equation (3) — maximum primary score,
ties broken toward larger `|R⁺_r|` — has `R⁺_r = ∅`, and `(S_1, …, S_k, F)` is returned. -/
def ExpansionTerminal (I : Model Agent Item) (D : ExpansionInput Agent Item)
    (s : ExpansionState Agent Item D) (F : CoverMatching D.k Agent) : Prop :=
  ∃ q : Fin D.k,
    (∀ (G : CoverMatching D.k Agent) (p : Fin D.k),
      matchingValue (s.weights I D) G + s.residualValue I (G.recipient p) ≤
        matchingValue (s.weights I D) F + s.residualValue I (F.recipient q)) ∧
    (∀ (G : CoverMatching D.k Agent) (p : Fin D.k),
      matchingValue (s.weights I D) G + s.residualValue I (G.recipient p) =
          matchingValue (s.weights I D) F + s.residualValue I (F.recipient q) →
      (s.Rplus I (G.recipient p)).card ≤ (s.Rplus I (F.recipient q)).card) ∧
    (s.Rplus I (F.recipient q)).card = 0

/-- An arbitrary execution of Algorithm 7 from empty attachments to its terminating matching. -/
def Algorithm7Output (I : Model Agent Item) (D : ExpansionInput Agent Item)
    (out : ExpansionState Agent Item D) (F : CoverMatching D.k Agent) : Prop :=
  Relation.ReflTransGen (ExpansionStep I D)
      (⟨fun _ => ∅, D.P⟩ : ExpansionState Agent Item D) out ∧
    ExpansionTerminal I D out F

/-- Algorithm 7's input built from Algorithm 6's output (p.25): `Ẑ = {c_1, …, c_k}` enumerated
without repetition, and `P = {g_1, …, g_s, M_1, …, M_ℓ̂}` with each loose good a singleton
meta-good. -/
def ExpansionInputOf (out : RefineState Item) (D : ExpansionInput Agent Item) : Prop :=
  D.k = out.chores.card ∧ Function.Injective D.chore ∧ (∀ q, D.chore q ∈ out.chores) ∧
    D.P = out.blocks ∪ out.looseGoods.image (fun g => {g})

/-- Case II.2 with non-empty `Ẑ` (pp.23--25): `D` is built from an output of Algorithm 6 run on an
output of Algorithm 2 with `1 ≤ |Z| ≤ n − 1`, and the updated chore set `Ẑ` is non-empty. -/
def CaseIIInput (I : Model Agent Item) (D : ExpansionInput Agent Item) : Prop :=
  ∃ (input : BundleState Item) (out : RefineState Item),
    Algorithm2Output I input ∧ 1 ≤ input.chores.card ∧
    input.chores.card < Fintype.card Agent ∧ Algorithm6Output I input out ∧
    out.chores.Nonempty ∧ ExpansionInputOf out D

/-- The Case-II.2 allocation described on p.28: matched agents receive the chore and attachment
set, and all residual meta-goods are assigned to unmatched agents by IMWM. -/
def CaseIIAllocation (I : Model Agent Item) (D : ExpansionInput Agent Item)
    (s : ExpansionState Agent Item D) (F : CoverMatching D.k Agent)
    (A : Allocation Agent Item) : Prop :=
  (∀ q g, g ∈ s.bundle D q → A.owner g = F.recipient q) ∧
  let Nd := {i : Agent // ∀ q, i ≠ F.recipient q}
  let INd : Model Nd Item := ⟨fun i g => I.value i.1 g⟩
  ∃ residualAlloc : Allocation Nd Item,
    IsIMWMOutput INd s.residual residualAlloc ∧
    ∀ h ∈ s.residual, ∀ g ∈ h, A.owner g = (residualAlloc.owner g).1

end MixedEFM


