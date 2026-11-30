-- Prove2me | Definitions.hex_85.hex_6b.Def_V7_ControllerStatements
-- name    : V7_ControllerStatements
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:58:01.595077+00:00
-- url     : https://prove2.me/theorems/856bd4d0-1c8f-4eb2-b948-8e8261e7455f
-- title:
--   Controller Statements
-- statement:
--   Definitions and structural lemmas for Controller Statements, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/ControllerStatements.lean

import Definitions.hex_2b.hex_df.Def_V7_EuclideanStatements
import Definitions.hex_72.hex_f8.Def_V7_AboveTwoStatements
set_option autoImplicit true
namespace V7
structure AnchorRunData (d : ℕ) where
  acceptedIndex : ℕ
  M : ℕ → ℝ
  D : ℕ → ℝ
  y : ℕ → Point d
  trace : List (Observation d)
noncomputable def normingDirection (q : ℝ) (g : Point d) : Point d :=
  fun i => ((SignType.sign (g i) : ℝ) * |g i| ^ (q - 1)) /
    (lpNorm q g) ^ (q - 1)
noncomputable def NormingDirectionStatement : Prop :=
  ∀ (p : ℝ), 1 < p → ∀ (d : ℕ) (g : Point d),
    0 < lpNorm (conjugateExponent p) g →
    lpNorm p (normingDirection (conjugateExponent p) g) = 1 ∧
    pairing g (normingDirection (conjugateExponent p) g) =
      lpNorm (conjugateExponent p) g
def AnchorTest (oracle : PairOracle d) (x0 : Point d) (G D : ℝ)
    (y : Point d) : Prop :=
  oracle.value y ≤ oracle.value x0 - G * D / 2
def AnchorExecution (p : ℝ) (input : MethodInput d) (oracle : PairOracle d)
    (cached : CachedPair d) (run : AnchorRunData d) : Prop :=
  let G := lpNorm (conjugateExponent p) cached.observation.gradient
  (∀ k, run.M k = (2 : ℝ) ^ k * input.M0) ∧
  (∀ k, run.D k = G / run.M k) ∧
  (∀ k, run.y k = input.x0 - run.D k •
    normingDirection (conjugateExponent p) cached.observation.gradient) ∧
  run.trace.length = run.acceptedIndex + 1 ∧
  (∀ k < run.trace.length, ∃ obs,
    (run.trace.drop k).head? = some obs ∧
    obs = oracle.observe (run.y k)) ∧
  (∀ k < run.acceptedIndex,
    ¬ AnchorTest oracle input.x0 G (run.D k) (run.y k)) ∧
  AnchorTest oracle input.x0 G (run.D run.acceptedIndex)
    (run.y run.acceptedIndex)
noncomputable def AnchorStatement : Prop :=
  ∀ (p : ℝ), 1 < p → ∀ (d : ℕ) (input : MethodInput d)
    (inst : PositiveInstance p d input.x0),
    input.p = p → 0 < input.eps → SecantInitialization input inst.oracle →
    input.M0 ≤ inst.L →
    ∀ cached : CachedPair d,
      cached.observation = inst.oracle.observe input.x0 →
      input.eps < lpNorm (conjugateExponent p) (inst.oracle.gradient input.x0) →
      ∃ run : AnchorRunData d,
        AnchorExecution p input inst.oracle cached run ∧
        let Ma := run.M run.acceptedIndex
        let Da := run.D run.acceptedIndex
        0 < Ma ∧ Da = lpNorm (conjugateExponent p) (inst.oracle.gradient input.x0) / Ma ∧
        Ma < 2 * inst.L ∧ Da ≤ 2 * inst.R ∧
        TraceExact inst.oracle run.trace ∧
        (run.trace.length : ℝ) ≤
          1 + ⌈Real.log (inst.L / input.M0) / Real.log 2⌉
structure ControllerVisit where
  M : ℝ
  D : ℝ
def VisitAt (visits : List ControllerVisit) (i : ℕ)
    (visit : ControllerVisit) : Prop :=
  (visits.drop i).head? = some visit
def ReportAt (reports : List (TrialReport d)) (i : ℕ)
    (report : TrialReport d) : Prop :=
  (reports.drop i).head? = some report
def ControllerPath (G Ma Da : ℝ) (visits : List ControllerVisit)
    (reports : List (TrialReport d)) : Prop :=
  visits.length = reports.length ∧
  visits.head? = some ⟨Ma, Da⟩ ∧
  ∀ i current next report,
    i + 1 < visits.length → VisitAt visits i current →
    VisitAt visits (i + 1) next → ReportAt reports i report →
    match report.outcome with
    | .success _ => False
    | .radius _ => next.M = current.M ∧ next.D = 2 * current.D
    | .scale _ => next.M = 2 * current.M ∧ next.D = G / next.M
def RealizedPathGeometricallyDominated (eps G Ma R : ℝ)
    (visits : List ControllerVisit) : Prop :=
  ∃ (S : ℕ) (lastRadius : ℕ → ℕ),
    let Ms : ℕ → ℝ := fun s => (2 : ℝ) ^ s * Ma
    let Dsj : ℕ → ℕ → ℝ := fun s j => (2 : ℝ) ^ j * G / Ms s
    let kappa : ℕ → ℕ → ℝ := fun s j => Ms s * Dsj s j / eps
    visits = (List.range (S + 1)).flatMap (fun s =>
      (List.range (lastRadius s + 1)).map (fun j =>
        { M := Ms s, D := Dsj s j : ControllerVisit })) ∧
    ∀ a : ℝ, 0 < a →
      (∀ s ≤ S,
        ∑ j ∈ Finset.range (lastRadius s + 1), (kappa s j) ^ a ≤
          (kappa s (lastRadius s)) ^ a / (1 - (2 : ℝ) ^ (-a))) ∧
      (∑ s ∈ Finset.range (S + 1), (Ms s * R / eps) ^ a ≤
        (Ms S * R / eps) ^ a / (1 - (2 : ℝ) ^ (-a)))
def GuardAllowedInRegime (p : ℝ) (kind : ObservableGuardKind) : Prop :=
  if p = 2 then
    kind = .upperModel ∨ kind = .interpolation ∨ kind = .terminalDescent
  else
    kind = .upperModel ∨ kind = .gradient ∨ kind = .cocoercivity
def GuardLedgerComplete (p : ℝ) (report : TrialReport d)
    (schedule : List (ObservableGuardCheck d)) : Prop :=
  report.checkedGuards <+: schedule ∧
  (∀ check ∈ schedule, GuardAllowedInRegime p check.kind) ∧
  ∀ terminal, report.outcome = .radius terminal →
    report.checkedGuards = schedule
noncomputable def TrialOutcomeCertificationStatement : Prop :=
  ∀ (p : ℝ), 1 < p → ∀ (d : ℕ) (eps G Ma Da L R : ℝ),
    0 < eps → 0 < G → 0 < Ma → 0 < Da →
    Da = G / Ma → Ma < 2 * L → Da ≤ 2 * R →
    ∀ (cached : CachedPair d) (oracle : PairOracle d)
      (visits : List ControllerVisit)
      (reports : List (TrialReport d))
      (schedules : List (List (ObservableGuardCheck d))),
      ControllerPath G Ma Da visits reports →
      schedules.length = reports.length →
      (∀ i < reports.length, ∃ visit report schedule,
        VisitAt visits i visit ∧ ReportAt reports i report ∧
        (schedules.drop i).head? = some schedule ∧
        GuardLedgerComplete p report schedule ∧
        visit.D ≥ G / visit.M ∧
        TrialCertificate eps p visit.M visit.D L R cached oracle report) →
      (∀ visit ∈ visits, visit.M < 2 * L) ∧
      (∀ visit ∈ visits, visit.D ≤ 2 * R) ∧
      RealizedPathGeometricallyDominated eps G Ma R visits
noncomputable def localCostExponent (p : ℝ) : ℝ :=
  if p ≤ 2 then 1 / 2 else p / (p + 2)
noncomputable def GeometricTrialAmortizationStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (p : ℝ), 1 < p →
  ∃ Cp : ℝ, 0 < Cp ∧ ∀ (eps G L R Ma Da : ℝ),
    0 < eps → eps < G → 0 < L → 0 < R →
    0 < Ma →
    Ma < 2 * L → Da = G / Ma → Da ≤ 2 * R →
    ∀ (S : ℕ) (lastRadius : ℕ → ℕ) (d : ℕ)
      (visits : List ControllerVisit) (reports : List (TrialReport d)),
      let Ms : ℕ → ℝ := fun s => (2 : ℝ) ^ s * Ma
      let Dsj : ℕ → ℕ → ℝ := fun s j => (2 : ℝ) ^ j * G / Ms s
      let kappa : ℕ → ℕ → ℝ := fun s j => Ms s * Dsj s j / eps
      ControllerPath G Ma Da visits reports →
      visits = (List.range (S + 1)).flatMap (fun s =>
        (List.range (lastRadius s + 1)).map (fun j =>
          { M := Ms s, D := Dsj s j : ControllerVisit })) →
      (∀ s ≤ S, Ms s < 2 * L) →
      (∀ s ≤ S, ∀ j ≤ lastRadius s, Dsj s j ≤ 2 * R) →
      (∀ a : ℝ, 0 < a →
        (∀ s ≤ S,
          ∑ j ∈ Finset.range (lastRadius s + 1), (kappa s j) ^ a ≤
            (kappa s (lastRadius s)) ^ a / (1 - (2 : ℝ) ^ (-a))) ∧
        (∑ s ∈ Finset.range (S + 1),
          (Ms s * R / eps) ^ a ≤
            (Ms S * R / eps) ^ a / (1 - (2 : ℝ) ^ (-a)))) ∧
      let a := localCostExponent p
      ((∑ s ∈ Finset.range (S + 1),
        ∑ j ∈ Finset.range (lastRadius s + 1), (kappa s j) ^ a) ≤
        (if p = 2 then C else Cp) * (max 1 (L * R / eps)) ^ a) ∧
      ((∀ i < reports.length, ∃ visit report,
        VisitAt visits i visit ∧ ReportAt reports i report ∧
        (report.calls : ℝ) ≤ (if p = 2 then C else Cp) *
          (visit.M * visit.D / eps) ^ a) →
        (((reports.map (fun report => report.calls)).sum : ℕ) : ℝ) ≤
          (if p = 2 then C else Cp) ^ (2 : ℕ) *
            (max 1 (L * R / eps)) ^ a)
end V7


