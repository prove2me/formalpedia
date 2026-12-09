-- Prove2me | Definitions.hex_b5.hex_5d.Def_DynApproxIdx_Main_AnchorRAM
-- name    : DynApproxIdx_Main_AnchorRAM
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T13:42:23.454592+00:00
-- url     : https://prove2.me/theorems/b55d1183-38da-52fb-96cf-059a8111c527
-- title:
--   Split-record query transcripts and their fixed-scale word-RAM interface
-- statement:
--   Anchor records are identified by split slot, parse-tree level, and right-position. Each record has an assigned occurrence and a local search window. The transcript counts records, window results, marked blocks and extended-block results before charging them to occurrences. A single fixed-scale RAM supplies these observations on all hard queries. Its costs on a common good event are expressed in terms of actual transcript work, a per-item cost, and the geometric fanout. Easy queries, updates, termination, and stepwise space use retain their direct machine obligations.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3.2 and 9, pp. 15–16 and 46–48 (PDF pp. 17–18 and 48–50), and Appendix B. Formal transcript interface for the proof of Theorem 1.1 at a fixed scale.

import Definitions.hex_17.hex_58.Def_DynApproxIdx_Main_AnchorRecovery

namespace DynApproxIdx.Main

/-- An active split slot, a signature-parse level, and the text's anchor
right-position. For a fixed slot and level a right-position identifies an anchor. -/
abbrev SplitRecord := ℕ × ℕ × ℕ

/-- Ghost transcript of split records and of the distinct candidate starts obtained
in the short window around each record. A one-occurrence lookup can stop at its
first successful record without materializing the rest of the ghost transcript. -/
structure AnchorTrace where
  slots : ℕ
  levels : ℕ
  splitPos : ℕ → ℕ
  records : Finset SplitRecord
  owner : SplitRecord → ℕ
  hits : SplitRecord → Finset ℕ
  raw : ℕ → Finset ℕ

def AnchorTrace.seeds (a : AnchorTrace) : Finset ℕ := a.records.biUnion a.hits

/-- The factor obtained by charging records, their hits, block visits and block hits
to actual occurrences. -/
def AnchorTrace.fanout (a : AnchorTrace) (k : ℕ) : ℕ :=
  a.slots*a.levels*(2*k+1)*(4*k+2)+5

/-- Output-dependent operations, counted before charging them to occurrence positions. -/
def AnchorTrace.work (a : AnchorTrace) (t m : ℕ) : ℕ :=
  a.records.card + (∑ r ∈ a.records, (a.hits r).card) +
    (recoveryOrder t m a.seeds a.raw).length +
    ∑ i ∈ (recoveryOrder t m a.seeds a.raw).toFinset, (a.raw i).card

/-- Local geometry and packing of an anchored pair query in §9. A returned
record is anchored within k of the indicated pattern split at an actual start.
A local window has at most 4k+1 starts. -/
structure AnchorGeometry (k : ℕ) (A : Finset ℕ) (a : AnchorTrace) : Prop where
  slots_bound : ∀ r ∈ a.records, r.1 < a.slots
  levels_bound : ∀ r ∈ a.records, r.2.1 < a.levels
  owned : ∀ r ∈ a.records, a.owner r ∈ A
  near_left : ∀ r ∈ a.records, a.owner r + a.splitPos r.1 ≤ r.2.2 + k
  near_right : ∀ r ∈ a.records, r.2.2 ≤ a.owner r + a.splitPos r.1 + k
  window_size : ∀ r ∈ a.records, (a.hits r).card ≤ 4*k+1

def queryPositions (k : ℕ) (P T : List ℕ) : QKind → Set ℕ
  | .oneH | .allH => OccH k P T
  | .oneE | .allE => PMEdits.Main.Occ k P T

def reportingKind : QKind → Bool
  | .allH | .allE => true
  | _ => false

def hitMultiplier (k : ℕ) : QKind → ℝ
  | .allE => (3 : ℝ)^k
  | _ => 1

/-- Physical reporting can use any order. A one-occurrence query only chooses
one successful short-window start, or reports an empty answer if there is none. -/
def TraceOutput (t m : ℕ) (κ : QKind) (a : AnchorTrace) (out : List ℕ) : Prop :=
  if reportingKind κ then out.Perm (recoveryOutput t m a.seeds a.raw)
  else (out = [] ∧ a.seeds = ∅) ∨ ∃ x ∈ a.seeds, out = [x]

/-- Word-RAM operation contract for a hard query (k < |P| ≤ |T|). On all tapes
the observations agree with pair and short-window searches. On successful tapes
the running time is charged to their recorded work. The product of per-hit
time and geometric fanout absorbs the polylogarithmic factors of §9; edit
reporting allows the paper's additional factor of 3^k. -/
def HardAnchorRun (R : DynBrooks.Program) {w : ℕ} (ω : ℕ → BitVec w)
    (k s : ℕ) (σ : List Op) (i : ℕ) (κ : QKind) (P : List ℕ)
    (success : Prop) (K F Lpow S : ℝ) : Prop :=
  let T := textAt σ i
  let ops := σ.map Op.words
  ∃ (A : Finset ℕ) (a : AnchorTrace),
    (A : Set ℕ) = queryPositions k P T κ ∧ AnchorGeometry k A a ∧
    RecoveryGeometry T.length P.length A a.seeds a.raw ∧
    (∀ out, opOutput R ω [k,s] ops (i+1) = some out → TraceOutput T.length P.length κ a out) ∧
    (success → ∃ unit : ℝ, 0 ≤ unit ∧
      unit * (a.fanout k : ℝ) ≤ K * hitMultiplier k κ * Lpow ∧
      WithinBounds R ω [k,s] ops (i+1)
        (K*(F+P.length)*Lpow +
          if reportingKind κ then unit*(a.work T.length P.length : ℝ) else 0) S)

/-- The single fixed-scale RAM to be constructed in §§3.2, 8–9 and Appendix B.
The elementary ranges and updates have their usual direct costs. Hard queries
provide the local split/window observations and a measured cost per reported
record, candidate, or block. One lifetime event suffices for all operations. -/
def FixedScaleAnchorRAM (c : ℝ) (e : ℕ) (b : ℝ) (R : DynBrooks.Program) (K : ℝ) (d : ℕ) : Prop :=
  0 < K ∧ ∀ k : ℕ, 1 ≤ k → ∀ s σ, RestrictedSeq k s σ →
    ∀ w : ℕ, d * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w →
      let L := Real.logb 2 s
      let F := c^k * L^k / (Nat.factorial k : ℝ)
      let S := K * s * F * L^e
      let ops := σ.map Op.words
      ∃ good : Set (ℕ → BitVec w),
        DynBrooks.coinMeasure w goodᶜ ≤ ENNReal.ofReal ((s : ℝ)^(-b)) ∧
        (∀ᵐ ω ∂(DynBrooks.coinMeasure w), ∀ j ≤ σ.length, opTime R ω [k,s] ops j ≠ ⊤) ∧
        (∀ (ω : ℕ → BitVec w) (j : ℕ), j ≤ σ.length → ∀ state,
          opStart R ω [k,s] ops j = some state → ∀ t : ℕ, (t : ℕ∞) ≤ DynBrooks.time R ω state →
          LeReal (usedCells (DynBrooks.run R ω state t)) S) ∧
        (∀ ω ∈ good, WithinBounds R ω [k,s] ops 0 (K*s) S) ∧
        (∀ (ω : ℕ → BitVec w) (i : ℕ), i < σ.length →
          match σ[i]? with
          | some (.qry κ P) =>
            if k < P.length ∧ P.length ≤ (textAt σ i).length then
              HardAnchorRun R ω k s σ i κ P (ω ∈ good) K F (L^e) S
            else (∀ out, opOutput R ω [k,s] ops (i+1) = some out →
                    AnswerOK k P (textAt σ i) out κ) ∧
                 (ω ∈ good → WithinBounds R ω [k,s] ops (i+1) (K*(F+queryCharge k σ i)*L^e) S)
          | _ => ω ∈ good → WithinBounds R ω [k,s] ops (i+1) (K*F*L^e) S)

end DynApproxIdx.Main


