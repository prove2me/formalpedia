-- Prove2me | Definitions.hex_80.hex_b5.Def_DynThreshRD_SparseDesign
-- name    : DynThreshRD_SparseDesign
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T23:48:13.157631+00:00
-- url     : https://prove2.me/theorems/80b56fbf-2fe2-538a-866a-91d529aadc26
-- title:
--   A dynamic threshold model with one scheduled visit per unit
-- statement:
--   In the counterexample to the infinite-horizon bias expansion, let $J$ be a geometric label with success probability one half. For each active period $t$, labels $2t$ and $2t+1$ attend that period. The even label has a flat density near zero and outcome $2^t$. The odd label has zero outcome and a smooth running density supported between $2^{-t}/8$ and $2^{-t}/4$, with remaining mass at minus infinity. Other labels attend a regular period with zero outcome. The initial observation records $J$; all other periods outside the scheduled visit carry no finite running variable.
--
--   The space between active periods ensures that a sample with bandwidth $2^{-t}$ can observe $t$ while excluding the next active period. The kernel is triangular and the discount is one half.
-- source:
--   Counterexample to Ghosh and Wager, https://arxiv.org/pdf/2512.15244v2, Lemma C.5, (C.32), pp. 50–52. Single-visit variant of mission discussion 4610326a-2174-43c5-9bb7-5f41956ab46c.

import Definitions.hex_04.hex_0a.Def_DynThreshRD_Conditions_v2

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DynThreshRD.SparseDesign

/-- Active periods are far enough apart that the sample of size 2^(5t) observes only
the current and earlier active periods, even if its observed horizon equals its size. -/
def epoch : ℕ → ℕ
  | 0 => 10
  | k+1 => 2 ^ (6 * epoch k)
def active (t : ℕ) : Prop := t ∈ Set.range epoch
def width (t : ℕ) : ℝ := (1/2 : ℝ)^t
/-- The initial outcome is an integer label. Two consecutive labels are used per
active period. All other units attend the regular period 1. -/
def slot (j : ℕ) : ℕ := by classical exact if active (j/2) then j/2 else 1
def signal (j : ℕ) : ℝ := by classical exact if active (j/2) ∧ j % 2 = 0 then (width (j/2))⁻¹ else 0
def ret (t j : ℕ) : ℝ := if t = slot j then signal j else 0

/-- Smooth bump, supported in [1/8,1/4]. -/
def bump (x : ℝ) : ℝ := Real.smoothTransition (8*x-1) * Real.smoothTransition (2-8*x)

def base : Measure ℝ := volume.restrict (Ioc (-(1/2):ℝ) (1/2))
def geom : Measure ℕ := geometricMeasure ⟨1/2, by constructor <;> norm_num⟩
def latent : Measure ℝ := geom.map Nat.cast

instance : IsProbabilityMeasure base := ⟨by simp [base,Real.volume_Ioc]; norm_num⟩
instance : IsProbabilityMeasure geom := by unfold geom; infer_instance
instance : IsProbabilityMeasure latent := Measure.isProbabilityMeasure_map (Measurable.of_discrete.aemeasurable)

def weight (t : ℕ) (z : ℝ) : ℝ≥0∞ := ENNReal.ofReal (bump (z / width t))
def ordinary (t : ℕ) := base.withDensity (weight t)
def extendBottom (ν : Measure ℝ) : Measure EReal :=
  ν.map (fun x : ℝ => (x : EReal)) + (1 - ν univ) • Measure.dirac ⊥

lemma bump_le_one (x : ℝ) : bump x ≤ 1 := by
  simpa [bump] using mul_le_mul (Real.smoothTransition.le_one (8*x-1)) (Real.smoothTransition.le_one (2-8*x))
    (Real.smoothTransition.nonneg _) zero_le_one

lemma ordinary_mass_le (t : ℕ) : ordinary t univ ≤ 1 := by
  rw [ordinary, withDensity_apply _ .univ,Measure.restrict_univ]
  calc
    _ ≤ ∫⁻ _ : ℝ, 1 ∂base := lintegral_mono fun z => by
      simpa [weight] using ENNReal.ofReal_le_ofReal (bump_le_one (z/width t))
    _ = 1 := by simp

lemma prob_extend {ν : Measure ℝ} (hν : ν univ ≤ 1) : IsProbabilityMeasure (extendBottom ν) := by
  constructor
  simp [extendBottom,Measure.map_apply measurable_coe_real_ereal,add_tsub_cancel_of_le hν]

lemma noTop_extend (ν : Measure ℝ) : extendBottom ν {⊤} = 0 := by
  have he : (fun x : ℝ => (x : EReal)) ⁻¹' {⊤} = ∅ := by ext; simp
  simp [extendBottom,Measure.map_apply measurable_coe_real_ereal,he,Measure.dirac_apply' _ (measurableSet_singleton _)]

def first {t : ℕ} (s : PHist (t+1)) := (s 0).2.2
lemma mfirst {t : ℕ} : Measurable (@first t) := measurable_snd.snd.comp (measurable_pi_apply 0)

def scheduled (j : ℕ) : Measure EReal := by
  classical
  exact if active (j/2) ∧ j % 2 = 1 then extendBottom (ordinary (j/2)) else extendBottom base
def run (t j : ℕ) : Measure EReal := if t = slot j then scheduled j else Measure.dirac ⊥

instance (j : ℕ) : IsProbabilityMeasure (scheduled j) := by
  classical
  unfold scheduled
  split_ifs
  · exact prob_extend (ordinary_mass_le _)
  · exact prob_extend (by simp)

instance (t j : ℕ) : IsProbabilityMeasure (run t j) := by unfold run; split_ifs <;> infer_instance

def zKernel : (t : ℕ) → Kernel (PHist t) EReal
  | 0 => Kernel.const _ (Measure.dirac ⊥)
  | t+1 => (⟨run (t+1), Measurable.of_discrete⟩ : Kernel ℕ EReal).comap
      (fun s => ⌊first s⌋₊) (mfirst.nat_floor)
def yKernel : (t : ℕ) → Kernel (PHist t × EReal × Bool) ℝ
  | 0 => Kernel.const _ latent
  | t+1 => Kernel.deterministic (fun p => ret (t+1) ⌊first p.1⌋₊)
      ((Measurable.of_discrete (f := ret (t+1))).comp (mfirst.comp measurable_fst).nat_floor)

def model : Model where
  kZ := zKernel
  kY := yKernel
  markovZ := by
    intro t; cases t with
    | zero => unfold zKernel; infer_instance
    | succ t => exact ⟨fun s => inferInstanceAs (IsProbabilityMeasure (run (t+1) ⌊first s⌋₊))⟩
  markovY := by intro t; cases t <;> unfold yKernel <;> infer_instance
  noTop := by
    classical
    intro t
    cases t with
    | zero => simp [zKernel,Measure.dirac_apply' _ (measurableSet_singleton _)]
    | succ t =>
      intro s
      change run (t+1) ⌊first s⌋₊ {⊤} = 0
      unfold run scheduled
      split_ifs <;> first | exact noTop_extend _ | simp [Measure.dirac_apply' _ (measurableSet_singleton _)]

def flat (z : ℝ) : ℝ := (Ioc (-(1/2):ℝ) (1/2)).indicator 1 z
def density (t : ℕ) (s : PHist t) (z : ℝ) : ℝ := by
  classical
  cases t with
  | zero => exact 0
  | succ t =>
    let j := ⌊first s⌋₊
    exact if t+1 = slot j then flat z * (if active (j/2) ∧ j % 2 = 1 then bump (z / width (j/2)) else 1) else 0

def triangle (u : ℝ) : ℝ := max 0 (1 - |u|)
def bandwidth (n : ℕ) : ℝ := if n = 0 then 1 else (n:ℝ)^(-(1:ℝ)/5)
def size (k : ℕ) : ℕ := 2 ^ (5 * epoch k)

end DynThreshRD.SparseDesign


