-- Prove2me | Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP
-- name    : PhoenixPeakSensitivityV2_9AGVKP
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-10T07:40:25.351098+00:00
-- url     : https://prove2.me/theorems/bb55e0d1-e50e-5fa2-b9be-41fd075be255
-- title:
--   Core Lean 4 Definitions for How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial** (`ARR-2026-719P30AK2R9AGVKP`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/PhoenixPeakSensitivityV2.lean` ([AIRR.SCIENCE record `ARR-2026-719P30AK2R9AGVKP`](https://airr.science/papers/ARR-2026-719P30AK2R9AGVKP/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial", AIRR.SCIENCE record ARR-2026-719P30AK2R9AGVKP, https://airr.science/papers/ARR-2026-719P30AK2R9AGVKP/ (DOI: 10.5281/zenodo.24658564) — src/lean/PhoenixPeakSensitivityV2.lean (definitions)

/-
  PhoenixPeakSensitivityV2.lean — Standalone Mathlib-Free Lean 4.36.0 Formalization
  for AIRR Record ARR-2026-719P30AK2R9AGVKP v2:
    "Exact Timestamp-Offset Sensitivity, Clock-Calendar Aliasing, Manski Partial-Identification
     Bounds, and Full May 2025 Verification for the Phoenix AI-Cluster Grid-Peak Trial"

  Zero Mathlib, compiled with `-DwarningAsError=true`, zero `sorry`, zero `native_decide`,
  zero custom axioms.
-/

namespace PhoenixPeakSensitivityV2

/-! ## Section 1: Exact Rational Type `Q` and Basic Integer Helpers -/

structure Q where
  num : Int
  den : Nat
  hden : 0 < den
deriving Repr

def qAdd (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def qNeg (a : Q) : Q := ⟨-a.num, a.den, a.hden⟩
def qSub (a b : Q) : Q := qAdd a (qNeg b)

def qLe (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def qLt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

instance (a b : Q) : Decidable (qLe a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))
instance (a b : Q) : Decidable (qLt a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

def iabs (x : Int) : Int := if 0 ≤ x then x else -x

/-! ## Section 2: General Coincident-Peak Window Sums, Telescoping & Sharp Sensitivity Bounds -/

/-- Exact window sum of `W` consecutive discrete meter observations starting at index `t`. -/
def windowSum (p : Nat → Int) (t : Nat) : Nat → Int
  | 0 => 0
  | W + 1 => windowSum p t W + p (t + W)

/-- Exact window sum on a signed-integer timeline `p : Int → Int`, supporting signed offsets
    such as `-60` minutes (Arizona MST vs. MDT DST offset). -/
def windowSumInt (p : Int → Int) (t : Int) : Nat → Int
  | 0 => 0
  | W + 1 => windowSumInt p t W + p (t + (W : Int))

/-- Exact total variation of a discrete trace `p` on `[t, t + L]`. -/
def pathTV (p : Nat → Int) (t : Nat) : Nat → Int
  | 0 => 0
  | L + 1 => pathTV p t L + iabs (p (t + L + 1) - p (t + L))

/-- Exact sum of absolute `k`-step pointwise differences over a window of length `W`. -/
def localShiftDiffSum (p : Nat → Int) (t k : Nat) : Nat → Int
  | 0 => 0
  | W + 1 => localShiftDiffSum p t k W + iabs (p (t + W + k) - p (t + W))

/-! ## Section 3: Exact Rectangular Curtailment-Masking Law & Zero-Distortion Plateau -/

/-! ## Section 4: Signed Clock-Calendar Aliasing & Observational-Equivalence Impossibility -/

/-- Window sum joined at signed calendar peak index `peakStart : Int` plus signed clock offset
    `tau : Int` (supporting negative offsets such as `-60` min for MST vs. MDT). -/
def coincidentWindowSumInt (p : Int → Int) (W : Nat) (peakStart tau : Int) : Int :=
  windowSumInt p (peakStart + tau) W

/-- Formal telemetry world capturing the exact Phoenix export structure:
    the power trace, BOTH exported (potentially conflicting) calendar labels `exportDateCSV`
    and `exportDateXLSX`, the authors' grid series, the balancing-authority EIA series,
    the latent true physical trial date `physDate`, and the latent signed clock offset `clockOffset`. -/
structure TrialWorld where
  trace : Int → Int
  exportDateCSV : Int
  exportDateXLSX : Int
  gridAuthor : Nat → Int
  gridEIA : Int → Nat → Int
  physDate : Int
  clockOffset : Int

/-- Complete observable export package when no external cross-boundary meter-clock anchor exists. -/
structure ExportedPackage where
  trace : Int → Int
  exportDateCSV : Int
  exportDateXLSX : Int
  gridAuthor : Nat → Int
  gridEIA : Int → Nat → Int

def exportedTelemetry (w : TrialWorld) : ExportedPackage :=
  ⟨w.trace, w.exportDateCSV, w.exportDateXLSX, w.gridAuthor, w.gridEIA⟩

/-- True physical coincident-peak window sum under world `w`. -/
def trueCoincidentDraw (peakStart : Int → Int) (W : Nat) (w : TrialWorld) : Int :=
  coincidentWindowSumInt w.trace W (peakStart w.physDate) w.clockOffset

/-! ## Section 5: Structurally Coupled Manski Partial-Identification Bounds & Radius Monotonicity -/

/-- Exact maximum window sum over discrete shifts in `[t0 - Δ, t0 + Δ]`, defined recursively in `Δ`. -/
def windowMaxOverRadius (p : Nat → Int) (t0 W : Nat) : Nat → Int
  | 0 => windowSum p t0 W
  | Δ + 1 => max (windowMaxOverRadius p t0 W Δ)
                 (max (windowSum p (t0 - (Δ + 1)) W) (windowSum p (t0 + (Δ + 1)) W))

/-- Exact minimum window sum over discrete shifts in `[t0 - Δ, t0 + Δ]`, defined recursively in `Δ`. -/
def windowMinOverRadius (p : Nat → Int) (t0 W : Nat) : Nat → Int
  | 0 => windowSum p t0 W
  | Δ + 1 => min (windowMinOverRadius p t0 W Δ)
                 (min (windowSum p (t0 - (Δ + 1)) W) (windowSum p (t0 + (Δ + 1)) W))

/-! ## Section 6: Exact Rational Verification of Phoenix Summaries Extracted from `verify_phoenix_v2.py` (Zero Axioms)
    Trust boundary: the 15 exact `Q` literals below are produced by the AST-audited zero-float
    Python verifier `verify_phoenix_v2.py` directly from the SHA-256-pinned datasets; Lean 4
    machine-checks all derived inequalities and brackets with zero axioms via `decide`. -/

def qRefMean       : Q := ⟨18811849773669693, 200000000000, by decide⟩
def qRatioHE16S    : Q := ⟨55862684328836804, 56435549321009079, by decide⟩
def qRatioHE16E    : Q := ⟨6205785694308256, 6270616591223231, by decide⟩
def qRatioHE17S    : Q := ⟨42796081694499475, 56435549321009079, by decide⟩
def qRatioHE17E    : Q := ⟨42519128593645309, 56435549321009079, by decide⟩
def qRatioHE18S    : Q := ⟨38795587902304669, 56435549321009079, by decide⟩
def qRatioHE18E    : Q := ⟨4310672715672741, 6270616591223231, by decide⟩
def qRatioHE19S    : Q := ⟨37604777675126146, 56435549321009079, by decide⟩
def qRatioHE19E    : Q := ⟨4177227088226372, 6270616591223231, by decide⟩
def qRatioHE20S    : Q := ⟨4912967030937913, 6270616591223231, by decide⟩
def qRatioHE21S    : Q := ⟨17965264217677085, 18811849773669693, by decide⟩
def qDirectStart   : Q := ⟨42796081694499475, 55862684328836804, by decide⟩
def qDirectEnd     : Q := ⟨42519128593645309, 55852071248774304, by decide⟩
def qMaxEpDiff     : Q := ⟨284978684674679, 600000000000, by decide⟩
def qEpCeiling     : Q := ⟨160394948009887, 200000000000, by decide⟩

end PhoenixPeakSensitivityV2


