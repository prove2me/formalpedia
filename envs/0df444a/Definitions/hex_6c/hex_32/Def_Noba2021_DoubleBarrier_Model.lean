-- Prove2me | Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
-- name    : Noba2021_DoubleBarrier_Model
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-04T07:24:44.338588+00:00
-- url     : https://prove2.me/theorems/6c322a2c-bb28-5d33-82a4-eca13294b84f
-- title:
--   General Lévy risk model, double reflection and discounted bail-out control
-- statement:
--   The model consists of a real Lévy process starting at zero with compensated drift $\gamma$, Gaussian variance $\sigma^2$ and general jump measure $\nu$, together with its completed right-continuous natural filtration. Bounded variation means zero Gaussian variance and a finite first absolute moment of small jumps. The basic assumptions exclude monotone paths and require a finite unit-time absolute first moment. In unbounded variation, the two strict exit transforms must admit locally bounded, almost everywhere continuous densities in initial reserve.
--
--   A policy consists of two adapted nonnegative nondecreasing right-continuous cumulative paths $L,R$, initially zero immediately before time zero. The reserve is $x+X_t-L_t+R_t$. Admissibility requires nonnegative reserve at every time almost surely and a finite expected discounted capital injection. Discounted dividends and injections use the Stieltjes measures of the paths extended by zero to negative times, including time-zero atoms. The value in the extended reals subtracts injection cost $\beta$ times expected discounted injections from expected discounted dividends; the optimum is the supremum over all admissible policies.
--
--   A double-barrier policy keeps the reserve in $[0,a]$, with the dividend measure carried by the upper boundary and the injection measure carried by zero, and the two measures mutually singular. The canonical policy is chosen from this class when nonempty, and is the zero pair otherwise. Eligible barriers are positive, or zero in bounded variation. The expected regulator profiles are the real parts of their nonnegative expectations. The net barrier value is their difference weighted by injection cost. Strict upward and downward passage times are infima over positive times, with discount zero at infinity. The upper and lower one-sided reflected processes define the discounted exit and reflected-passage transforms. The candidate barrier is the infimum of positive barriers at which $\beta$ times the upper-reflected lower passage transform is at most one.
--
--   The generator uses the compensated jump integrand, a specified first density and a specified second density, with the triplet drift and variance. The test-function classes require continuity and linear growth, a locally bounded integral density on positive reserves, and in the second class a continuous first derivative with locally bounded integral density. The slope condition bounds every incremental slope between one and the injection cost.
-- source:
--   Noba (2021), arXiv:1908.05906, Sections 2–5 and Appendices A–C.

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_97.hex_ef.Def_Kyprianou_Ch03_ReflectedProcesses
import Definitions.hex_a2.hex_13.Def_AvramDividend_BailOut_BailOutProblem

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Noba2021
abbrev Policy := AvramDividend.BailOut.Policy
abbrev pathMeasure := AvramDividend.BailOut.pathMeasure
abbrev discountedIntegral := AvramDividend.BailOut.discountedIntegral

variable {Ω : Type} [mΩ : MeasurableSpace Ω]
variable {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}

structure Model (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) where
  X : ℝ≥0 → Ω → ℝ
  γ : ℝ
  σ2 : ℝ≥0
  ν : Measure ℝ
  levy : ProbabilityTheory.IsLevyProcess X P
  adapted : Adapted F X
  triplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X γ σ2 ν
  natural : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F
  rightContinuous : F.IsRightContinuous

def BV (M : Model P F) : Prop :=
  M.σ2 = 0 ∧ ∫⁻ z in {z : ℝ | |z| < 1}, ENNReal.ofReal |z| ∂M.ν < ⊤

def Nonmonotone (M : Model P F) : Prop :=
  ¬ (∀ᵐ ω ∂P, Monotone (fun t => M.X t ω)) ∧
  ¬ (∀ᵐ ω ∂P, Antitone (fun t => M.X t ω))

def Base (M : Model P F) : Prop :=
  Nonmonotone M ∧ Integrable (M.X 1) P

def reserve (M : Model P F) (x : ℝ) (π : Policy Ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x + M.X t ω - π.L t ω + π.R t ω

def IsPolicy (π : Policy Ω) : Prop :=
  Adapted F π.L ∧ Adapted F π.R ∧
  ∀ᵐ ω ∂P,
    Monotone (fun t => π.L t ω) ∧ Monotone (fun t => π.R t ω) ∧
    0 ≤ π.L 0 ω ∧ 0 ≤ π.R 0 ω ∧
    (∀ t : ℝ≥0, ContinuousWithinAt (fun s => π.L s ω) (Ici t) t) ∧
    (∀ t : ℝ≥0, ContinuousWithinAt (fun s => π.R s ω) (Ici t) t)

def dividendNPV (P : Measure Ω) (q : ℝ) (π : Policy Ω) : ℝ≥0∞ :=
  ∫⁻ ω, discountedIntegral q (fun t => π.L t ω) ∂P

def injectionNPV (P : Measure Ω) (q : ℝ) (π : Policy Ω) : ℝ≥0∞ :=
  ∫⁻ ω, discountedIntegral q (fun t => π.R t ω) ∂P

def Admissible (M : Model P F) (q x : ℝ) (π : Policy Ω) : Prop :=
  IsPolicy (P := P) (F := F) π ∧
  (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ reserve M x π t ω) ∧ injectionNPV P q π < ⊤

def value (P : Measure Ω) (q β : ℝ) (π : Policy Ω) : EReal :=
  AvramDividend.BailOut.policyValue P q β π

def optimalValue (M : Model P F) (q β x : ℝ) : EReal :=
  ⨆ π : {π : Policy Ω // Admissible M q x π}, value P q β π.1

def IsBarrier (M : Model P F) (a x : ℝ) (π : Policy Ω) : Prop :=
  IsPolicy (P := P) (F := F) π ∧ ∀ᵐ ω ∂P,
    (∀ t : ℝ≥0, reserve M x π t ω ∈ Icc 0 a) ∧
    pathMeasure (fun t => π.L t ω)
      {t : ℝ | 0 ≤ t ∧ reserve M x π t.toNNReal ω = a}ᶜ = 0 ∧
    pathMeasure (fun t => π.R t ω)
      {t : ℝ | 0 ≤ t ∧ reserve M x π t.toNNReal ω = 0}ᶜ = 0 ∧
    pathMeasure (fun t => π.L t ω) ⟂ₘ pathMeasure (fun t => π.R t ω)

open Classical in
def barrier (M : Model P F) (a x : ℝ) : Policy Ω :=
  if h : ∃ π : Policy Ω, IsBarrier M a x π then Classical.choose h
  else ⟨fun _ _ => 0, fun _ _ => 0⟩

def Eligible (M : Model P F) (a : ℝ) : Prop :=
  0 < a ∨ a = 0 ∧ BV M

def VL (M : Model P F) (q x a : ℝ) : ℝ :=
  (dividendNPV P q (barrier M a x)).toReal

def VR (M : Model P F) (q x a : ℝ) : ℝ :=
  (injectionNPV P q (barrier M a x)).toReal

def v (M : Model P F) (q β a x : ℝ) : ℝ :=
  VL M q x a - β * VR M q x a

def firstAbove (Y : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  sInf {t : WithTop ℝ≥0 | ∃ s : ℝ≥0, 0 < s ∧ a < Y s ω ∧ t = (s : WithTop ℝ≥0)}

def firstBelow (Y : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  sInf {t : WithTop ℝ≥0 | ∃ s : ℝ≥0, 0 < s ∧ Y s ω < a ∧ t = (s : WithTop ℝ≥0)}

def disc (q : ℝ) (t : WithTop ℝ≥0) : ℝ :=
  if t = ⊤ then 0 else Real.exp (-q * ((t.untopD 0 : ℝ≥0) : ℝ))

def upper (M : Model P F) (a x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  a - Kyprianou.Ch03.reflectedSup M.X (a-x) t ω

def lower (M : Model P F) (x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Kyprianou.Ch03.reflectedInf M.X x t ω

def phiUp (M : Model P F) (q a x : ℝ) : ℝ :=
  ∫ ω, if firstAbove (fun t w => x + M.X t w) a ω <
      firstBelow (fun t w => x + M.X t w) 0 ω
    then disc q (firstAbove (fun t w => x + M.X t w) a ω) else 0 ∂P

def phiDown (M : Model P F) (q a x : ℝ) : ℝ :=
  ∫ ω, if firstBelow (fun t w => x + M.X t w) 0 ω <
      firstAbove (fun t w => x + M.X t w) a ω
    then disc q (firstBelow (fun t w => x + M.X t w) 0 ω) else 0 ∂P

def nu (M : Model P F) (q a : ℝ) : ℝ :=
  ∫ ω, disc q (firstBelow (upper M a a) 0 ω) ∂P

def nuX (M : Model P F) (q x a : ℝ) : ℝ :=
  ∫ ω, disc q (firstAbove (lower M x) a ω) ∂P

def candidate (M : Model P F) (q β : ℝ) : ℝ :=
  sInf {a : ℝ | 0 < a ∧ β * nu M q a ≤ 1}

def LocBound (d : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, ∃ ε C : ℝ, 0 < ε ∧ ∀ y ∈ S ∩ Ioo (x-ε) (x+ε), |d y| ≤ C

def DensityOn (f d : ℝ → ℝ) (S : Set ℝ) : Prop :=
  Measurable d ∧ LocBound d S ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≤ y →
      IntervalIntegrable d volume x y ∧ f y - f x = ∫ u in x..y, d u

def ExitRegular (M : Model P F) (q : ℝ) : Prop :=
  ¬ BV M → ∀ a > 0, ∃ du dd : ℝ → ℝ,
    DensityOn (phiUp M q a) du (Ioo 0 a) ∧
    DensityOn (phiDown M q a) dd (Ioo 0 a) ∧
    (∀ᵐ x ∂volume.restrict (Ioo 0 a), ContinuousAt du x ∧ ContinuousAt dd x)

def Standing (M : Model P F) (q : ℝ) : Prop :=
  Base M ∧ ExitRegular M q

def Cline1 (f d : ℝ → ℝ) : Prop :=
  Continuous f ∧ DensityOn f d (Ioi 0) ∧
  ∃ b1 b2 : ℝ, 0 < b1 ∧ 0 < b2 ∧ ∀ x : ℝ, |f x| < b1 * |x| + b2

def Cline2 (f d e : ℝ → ℝ) : Prop :=
  Cline1 f d ∧ ContinuousOn d (Ioi 0) ∧
  (∀ x > 0, HasDerivAt f (d x) x) ∧ DensityOn d e (Ioi 0)

def jumpIntegrand (f d : ℝ → ℝ) (x z : ℝ) : ℝ :=
  f (x+z) - f x - (if |z| < 1 then d x*z else 0)

def generator (M : Model P F) (f d e : ℝ → ℝ) (x : ℝ) : ℝ :=
  M.γ*d x + (M.σ2 : ℝ)/2*e x + ∫ z, jumpIntegrand f d x z ∂M.ν

def Slopes (f : ℝ → ℝ) (β : ℝ) : Prop :=
  ∀ x y : ℝ, x ≤ y → y-x ≤ f y-f x ∧ f y-f x ≤ β*(y-x)

end Noba2021


