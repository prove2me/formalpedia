-- Prove2me | Definitions.hex_ad.hex_26.Def_DynApproxIdx_Main_ReplayWork
-- name    : DynApproxIdx_Main_ReplayWork
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T12:27:47.509573+00:00
-- url     : https://prove2.me/theorems/ad26160a-def7-5324-aca5-195fd40538cf
-- title:
--   Service rounds, scale-specific operating costs, and numbered virtual tapes for replay
-- statement:
--   At scale $s$, a phase lasts $q=\lceil s/8\rceil$ rounds. The background queue begins with snapshot and padding work. Each round adds at most one edit; from round $\lceil q/2\rceil$ onward, at most a fixed quota of pending jobs is served after the arrival.
--
--   Write $L=\log_2 n$ for the current text-size parameter and $W(s)=c^k(\log_2 s)^{k+e}/k!$ for the update cost of a scale-$s$ copy. The two-copy time charge includes the scale-specific update costs and the external query's pattern and reporting costs at the live scale. Initialization multiplies the update terms by $2^k$ for loading and unpadding. The space charge includes the snapshot size and the two terms $sW(s)$ and $tW(t)$. A common factor $DL^p$ allows for the cost of the word-RAM implementation.
--
--   A scheduled copy records its fixed history, active boundaries, width requirement, and a numbered virtual tape. Coin $r$ of lane $h$ has address $\mathrm{pair}(h,r)$. For a given error budget and width, the termination condition requires every finite admissible restricted history to finish on every numbered lane.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF 58–59), proof of Lemma 3.4. Rebuilding and Scheduling, lines 2240–2269; Time and success probability, lines 2286–2303; §3.2, pp. 15–16, for space.

import Definitions.hex_a3.hex_46.Def_DynApproxIdx_Main_PhaseReplay
import Definitions.hex_c1.hex_7a.Def_DynBrooks_AdaptiveCoinRouting

namespace DynApproxIdx.Main

/-- Pending background updates after r rounds. At most one edit arrives per round.
Service starts in round ceil(q/2), counting the first round as one. -/
def replayBacklog (q cap initial : ℕ) (edits : ℕ → Bool) : ℕ → ℕ
  | 0 => initial
  | r+1 => replayBacklog q cap initial edits r + (if edits r then 1 else 0) -
      (if (q+1)/2 ≤ r+1 then cap else 0)

/-- Scale-specific update cost without the multiplicative constant of the index. -/
noncomputable def scaleWork (c : ℝ) (e k s : ℕ) : ℝ :=
  (c ^ k * Real.logb 2 s ^ k / (Nat.factorial k : ℝ)) * Real.logb 2 s ^ e

/-- Work charged to the two instances, before their scales are compared with the
external size. Initialization builds and unpads the first index at scale 2^k. -/
noncomputable def replayTime (c : ℝ) (e p : ℕ) (D : ℝ) (k : ℕ) (σ : List Op) (j s t : ℕ) : ℝ :=
  let Q := match j with | 0 => 0 | i+1 => queryCharge k σ i
  let M : ℝ := if j = 0 then 2 ^ k else 1
  D * logN k σ j ^ p *
    (1 + M * (scaleWork c e k s + scaleWork c e k t) + Q * Real.logb 2 s ^ e)

/-- Snapshot storage plus the two scale-specific index spaces, with bookkeeping overhead. -/
noncomputable def replaySpace (c : ℝ) (e p : ℕ) (D : ℝ) (k : ℕ) (σ : List Op) (j s t : ℕ) : ℝ :=
  D * logN k σ j ^ p * (1 + (nAt k σ j : ℝ) +
    s * scaleWork c e k s + t * scaleWork c e k t)

/-- Lane tag in a virtual bank: the r-th coin for tag h has address Nat.pair h r. -/
def laneWords {w : ℕ} (h : ℕ) (v : ℕ → BitVec w) (r : ℕ) : BitVec w := v (Nat.pair h r)

/-- All finite admissible histories finish on the numbered virtual lanes. -/
def lanesFinish (R : DynBrooks.Program) (k d w : ℕ) (v : ℕ → BitVec w) : Prop :=
  ∀ (h s : ℕ) (τ : List Op), RestrictedSeq k s τ →
    d * Nat.clog 2 (s + maxLen k τ + maxWord τ + 3) ≤ w →
      ∀ j ≤ τ.length, opTime R (laneWords h v) [k,s] (τ.map Op.words) j ≠ ⊤

/-- A scheduled instance before the sequential machine's coins are coupled to virtual lanes.
The copy simulates words at the host width and has a fixed tag for this history. -/
structure ScheduledCopy (k : ℕ) (σ : List Op) (d w i : ℕ) where
  start : ℕ
  pivot : ℕ
  history : List Op
  schedule : PhaseHistory k σ start pivot history
  activeFrom : start ≤ i
  activeUntil : i ≤ pivot + phaseLength (prefixSize k σ pivot)
  width : d * Nat.clog 2 (prefixSize k σ start + maxLen k history + maxWord history + 3) ≤ w
  tag : ℕ

end DynApproxIdx.Main


