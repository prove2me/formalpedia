-- Prove2me | Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
-- name    : Mata2024_RegimeSwitching_Model
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-04T12:43:14.535867+00:00
-- url     : https://prove2.me/theorems/56ced440-e900-5902-8901-ba33b146901e
-- title:
--   Exponential-horizon Lévy control and finite-state Markov additive control
-- statement:
--   The single-regime model consists of a real Lévy process with compensated drift, Gaussian variance and jump measure on a probability space, adapted to its completed right-continuous natural filtration. Bounded variation has its usual triplet characterisation; the adjusted drift subtracts the signed small-jump first moment. The basic condition requires finite unit-time absolute first moment and excludes driftless compound Poisson processes, while allowing monotone drivers.
--
--   A policy uses the existing Avram pair of nondecreasing right-continuous adapted cumulative dividend and injection paths, with zero left limit at time zero. The reserve is the initial reserve plus the driver less dividends plus injections. Admissibility requires nonnegative reserve at all times almost surely and finite expected discounted injections. The Stieltjes measures include the initial atoms. Double reflection has the two boundary-support conditions, mutual singularity of the regulator measures, and an eligible upper barrier that is positive or zero in bounded variation. The selected policy is a choice from solutions of those conditions, with a zero fallback if no solution exists. Existence and uniqueness are formal milestones.
--
--   With discount $q>0$, independent exponential termination rate $r>0$, and cost $\beta>1$, the total discount is $\alpha=q+r$. The terminal payoff is continuous, concave and nondecreasing on nonnegative reserves, with finite initial right slope at most $\beta\alpha/r$ and limiting slope in $[0,\alpha/r)$. The payoff and continuation slope bounds also have incremental formulations to enforce finite slopes. Terminal values use the infinite-horizon payments with total discount and the signed discounted occupation reward multiplied by termination intensity, represented in extended reals before taking finite real profiles. The terminal optimum is the supremum over admissible policies. The independent-clock formulation uses the exponential survival law and independence from the entire Lévy coordinate path, with payments strictly before termination.
--
--   The upper and lower one-sided reflected paths use published running extrema. Strict and weak passage times include an infinite-time value, whose discount is zero. The upper-reflected killed resolvent is expected discounted occupation before strict passage below zero. For unbounded variation its density is required to be locally bounded and almost everywhere continuous on the positive interval including the upper endpoint. The candidate is the infimum of nonnegative barriers for which the criterion $g$ is strictly below one. The criterion is $\beta$ minus the killed upper-reflected occupation of the auxiliary function $\beta\alpha-rw'_+$. The mixed criterion interpolates the strict and weak lower passage times and the right and left payoff slopes, with one-sided endpoint convention at zero. Free two-sided exit transforms and occupation define the initial-reserve derivative formula. The test function classes impose continuity, linear growth, a continuous first derivative and, for unbounded variation, a locally bounded almost everywhere continuous real second density; the generator uses the usual compensated jump integrand. Global incremental slopes lie between one and the injection cost.
--
--   The switching model has a nonempty finite measurable state space. For each regime it has a single-regime Lévy driver law and a conditional law of the actual Markov additive path started in that regime. Positive state discount and exit intensities, nonnegative off-diagonal transition rates, probability jump laws and finite mean transition jump sizes are used. A discrete state sequence and positive holding times determine switching epochs, with epochs tending to infinity. The conditional law of the next holding time and next state given the finite past has exponential survival with the current exit intensity and transition probabilities proportional to off-diagonal rates. Independent families of Lévy segment paths and transition marks are independent of the chain. Segment paths start at zero and are càdlàg almost surely; their coordinate laws agree with the appropriate regime law. The actual additive process is their concatenation plus the switching marks, and the current state is the state of the current segment. Controls are adapted to the jointly generated completed right-continuous filtration. The standing hypotheses include single-regime resolvent regularity where needed. Discount is the exponential of minus the integrated current-regime discount rate. Admissibility and the actual modulated policy supremum use this discount and the actual controlled surplus. The modulated barrier policy has dividend support at the current upper barrier and injection support at zero, with mutually singular regulators.
--
--   The space of value families consists of continuous linear-growth functions of nonnegative reserve in each state. Their affine extension below zero charges the forced injection cost. The continuation operator averages this extension under the next-state distribution and switching jump laws. The continuation class requires concavity, nonnegative incremental slopes at most the injection cost and limiting slope at most one for each continuation component. Uniform distance is the extended nonnegative supremum of the absolute differences over nonnegative reserves and all regimes, which may be infinite. The contraction factor is the maximum across states of exit intensity divided by exit intensity plus discount. The maximisation operator is the actual single-regime terminal optimum with the continuation payoff; the fixed-barrier operator evaluates that same single-step problem at its designated barrier. Their relationship with the actual Markov additive control problem is asserted only by the corresponding theorem targets.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Sections 2–4 and Appendix A; DOI 10.1016/j.insmatheco.2024.08.007.

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_97.hex_ef.Def_Kyprianou_Ch03_ReflectedProcesses
import Definitions.hex_a2.hex_13.Def_AvramDividend_BailOut_BailOutProblem

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024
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

def adjustedDrift (M : Model P F) : ℝ :=
  M.γ - ∫ z in {z : ℝ | |z| < 1}, z ∂M.ν

def Base (M : Model P F) : Prop :=
  Integrable (M.X 1) P ∧
    (¬ BV M ∨ adjustedDrift M ≠ 0 ∨ M.ν univ = ⊤)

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

def LocBound (d : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, ∃ ε C : ℝ, 0 < ε ∧ ∀ y ∈ S ∩ Ioo (x-ε) (x+ε), |d y| ≤ C

def DensityOn (f d : ℝ → ℝ) (S : Set ℝ) : Prop :=
  Measurable d ∧ LocBound d S ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≤ y →
      IntervalIntegrable d volume x y ∧ f y - f x = ∫ u in x..y, d u

def Cline1 (f d : ℝ → ℝ) : Prop :=
  Continuous f ∧ ContinuousOn d (Ioi 0) ∧
  (∀ x > 0, HasDerivAt f (d x) x) ∧
  ∃ b1 b2 : ℝ, 0 < b1 ∧ 0 < b2 ∧ ∀ x : ℝ, |f x| < b1 * |x| + b2

def Cline2 (f d e : ℝ → ℝ) : Prop :=
  Cline1 f d ∧ ContinuousOn d (Ioi 0) ∧
  (∀ x > 0, HasDerivAt f (d x) x) ∧ DensityOn d e (Ioi 0) ∧
  ∀ᵐ x ∂volume.restrict (Ioi 0), ContinuousWithinAt e (Ioi 0) x

def jumpIntegrand (f d : ℝ → ℝ) (x z : ℝ) : ℝ :=
  f (x+z) - f x - (if |z| < 1 then d x*z else 0)

def generator (M : Model P F) (f d e : ℝ → ℝ) (x : ℝ) : ℝ :=
  M.γ*d x + (M.σ2 : ℝ)/2*e x + ∫ z, jumpIntegrand f d x z ∂M.ν

def Slopes (f : ℝ → ℝ) (β : ℝ) : Prop :=
  ∀ x y : ℝ, x ≤ y → y-x ≤ f y-f x ∧ f y-f x ≤ β*(y-x)


-- Exponential horizon and terminal-payoff quantities.
def strictBelow (Y : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  sInf {t : WithTop ℝ≥0 | ∃ s : ℝ≥0, Y s ω < a ∧ t = (s : WithTop ℝ≥0)}

def weakBelow (Y : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  sInf {t : WithTop ℝ≥0 | ∃ s : ℝ≥0, Y s ω ≤ a ∧ t = (s : WithTop ℝ≥0)}

def rightSlope (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun h => (w (x+h)-w x)/h)

def leftSlope (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun h => (w x-w (x-h))/h)

def Payoff (w : ℝ → ℝ) (α r β : ℝ) : Prop :=
  ContinuousOn w (Ici 0) ∧ MonotoneOn w (Ici 0) ∧ ConcaveOn ℝ (Ici 0) w ∧
  (∀ x ≥ 0, ∀ y ≥ x, 0 ≤ w y-w x ∧ w y-w x ≤ (β*α/r)*(y-x)) ∧
  rightSlope w 0 ≤ β*α/r ∧
  ∃ l : ℝ, 0 ≤ l ∧ l < α/r ∧ Tendsto (rightSlope w) atTop (𝓝 l)

def occupation (P : Measure Ω) (q : ℝ) (Y : ℝ≥0 → Ω → ℝ)
    (T : Ω → WithTop ℝ≥0) (w : ℝ → ℝ) : ℝ :=
  ∫ ω, ∫ t in Ici (0 : ℝ), if ((t.toNNReal : ℝ≥0) : WithTop ℝ≥0) < T ω
    then Real.exp (-q*t)*w (Y t.toNNReal ω) else 0 ∂volume ∂P

def fullOccupation (M : Model P F) (α x : ℝ) (π : Policy Ω) (w : ℝ → ℝ) : ℝ :=
  occupation P α (reserve M x π) (fun _ => ⊤) w

def terminalReward (M : Model P F) (α x : ℝ) (π : Policy Ω) (w : ℝ → ℝ) : EReal :=
  ((∫⁻ ω, ∫⁻ t in Ici (0 : ℝ),
      ENNReal.ofReal (Real.exp (-α*t) * w (reserve M x π t.toNNReal ω)) ∂volume ∂P) : EReal) -
  ((∫⁻ ω, ∫⁻ t in Ici (0 : ℝ),
      ENNReal.ofReal (-(Real.exp (-α*t) * w (reserve M x π t.toNNReal ω))) ∂volume ∂P) : EReal)

def terminalValue (M : Model P F) (q r β x : ℝ) (w : ℝ → ℝ) (π : Policy Ω) : EReal :=
  value P (q+r) β π + (r : EReal)*terminalReward M (q+r) x π w

def terminalOpt (M : Model P F) (q r β x : ℝ) (w : ℝ → ℝ) : EReal :=
  ⨆ π : {π : Policy Ω // Admissible M (q+r) x π}, terminalValue M q r β x w π.1

def barrierValue (M : Model P F) (q r β b x : ℝ) (w : ℝ → ℝ) : ℝ :=
  v M (q+r) β b x + r*fullOccupation M (q+r) x (barrier M b x) w

def Hres (M : Model P F) (θ b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  occupation P θ (upper M b x) (strictBelow (upper M b x) 0) f

def ResolventRegular (M : Model P F) : Prop :=
  ¬ BV M → ∀ (f : ℝ → ℝ), Measurable f → LocBound f univ →
    ∀ θ > 0, ∀ b > 0, ∃ d : ℝ → ℝ,
      DensityOn (Hres M θ b f) d (Ioc 0 b) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 b), ContinuousWithinAt d (Ioc 0 b) x

def g (M : Model P F) (α r β : ℝ) (w : ℝ → ℝ) (b : ℝ) : ℝ :=
  β - Hres M α b (fun y => β*α-r*rightSlope w y) b

def candidate (M : Model P F) (α r β : ℝ) (w : ℝ → ℝ) : ℝ :=
  sInf {b : ℝ | 0 ≤ b ∧ g M α r β w b < 1}

def downRegular (M : Model P F) : Prop :=
  ∀ᵐ ω ∂P, firstBelow M.X 0 ω = 0

def mixedSlope (w : ℝ → ℝ) (p y : ℝ) : ℝ :=
  if y ≤ 0 then rightSlope w 0 else (1-p)*rightSlope w y + p*leftSlope w y

def mixedG (M : Model P F) (α r β b p : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  let Y := upper M b x
  let l := fun y => β*α-r*mixedSlope w p y
  β - ((1-p)*occupation P α Y (strictBelow Y 0) l +
    p*occupation P α Y (weakBelow Y 0) l)

def exitOccupation (M : Model P F) (α b x : ℝ) (f : ℝ → ℝ) : ℝ :=
  let Y := fun t ω => x + M.X t ω
  occupation P α Y (fun ω => min (firstAbove Y b ω) (firstBelow Y 0 ω)) f

def IsClock (M : Model P F) (r : ℝ) (T : Ω → ℝ≥0) : Prop :=
  0 < r ∧ Measurable T ∧
  (∀ t : ℝ≥0, P {ω | t < T ω} = ENNReal.ofReal (Real.exp (-r*(t : ℝ)))) ∧
  Indep (MeasurableSpace.comap T inferInstance)
    (MeasurableSpace.comap (fun ω => fun t : ℝ≥0 => M.X t ω) inferInstance) P

def stoppedNPV (P : Measure Ω) (q : ℝ) (A : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ t in Ico (0 : ℝ) (T ω : ℝ),
    ENNReal.ofReal (Real.exp (-q*t)) ∂(pathMeasure (fun s => A s ω)) ∂P

def stoppedReward (M : Model P F) (q x : ℝ) (π : Policy Ω) (w : ℝ → ℝ) (T : Ω → ℝ≥0) : EReal :=
  ((∫⁻ ω, ENNReal.ofReal (Real.exp (-q*(T ω : ℝ))*w (reserve M x π (T ω) ω)) ∂P) : EReal) -
  ((∫⁻ ω, ENNReal.ofReal (-(Real.exp (-q*(T ω : ℝ))*w (reserve M x π (T ω) ω))) ∂P) : EReal)

-- Finite-regime Markov additive process on a common measurable space.
variable {E : Type} [Fintype E] [DecidableEq E] [MeasurableSpace E]

structure SwitchingModel (E Ω : Type) [Fintype E] [DecidableEq E]
    [MeasurableSpace E] [MeasurableSpace Ω] where
  Psingle : E → Measure Ω
  Fsingle : E → Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)
  single : ∀ i, Model (Psingle i) (Fsingle i)
  Pmap : E → Measure Ω
  Fmap : E → Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)
  X : ℝ≥0 → Ω → ℝ
  H : ℝ≥0 → Ω → E
  rate : E → E → ℝ
  q : E → ℝ
  jumpLaw : E → E → Measure ℝ
  state : ℕ → Ω → E
  hold : ℕ → Ω → ℝ≥0
  driver : (ℕ × E) → Ω → (ℝ≥0 → ℝ)
  mark : (ℕ × E × E) → Ω → ℝ

def exitRate (S : SwitchingModel E Ω) (i : E) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), S.rate i j

def epoch (S : SwitchingModel E Ω) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  ∑ k ∈ Finset.range n, S.hold k ω

def chainHistory (S : SwitchingModel E Ω) (n : ℕ) (ω : Ω) :
    (Fin (n+1) → E) × (Fin n → ℝ≥0) :=
  (fun k => S.state k.val ω, fun k => S.hold k.val ω)

def segmentIndex (S : SwitchingModel E Ω) (t : ℝ≥0) (ω : Ω) : ℕ :=
  sSup {n : ℕ | epoch S n ω ≤ t}

def concatenated (S : SwitchingModel E Ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  let n := segmentIndex S t ω
  (∑ k ∈ Finset.range n,
    (S.driver (k,S.state k ω) ω (S.hold k ω) +
      S.mark (k,S.state k ω,S.state (k+1) ω) ω)) +
    S.driver (n,S.state n ω) ω (t-epoch S n ω)

def IsMAP (S : SwitchingModel E Ω) : Prop :=
  Nonempty E ∧ (∀ A : Set E, MeasurableSet A) ∧
  (∀ i, IsProbabilityMeasure (S.Psingle i) ∧ IsProbabilityMeasure (S.Pmap i) ∧
    0 < S.q i ∧ 0 < exitRate S i ∧
    ∀ j, i ≠ j → 0 ≤ S.rate i j ∧ IsProbabilityMeasure (S.jumpLaw i j)) ∧
  (∀ n, Measurable (S.state n) ∧ Measurable (S.hold n)) ∧
  (∀ n j, Measurable (S.driver (n,j))) ∧
  (∀ n j k, Measurable (S.mark (n,j,k))) ∧
  (∀ i, ∀ᵐ ω ∂S.Pmap i,
    S.state 0 ω = i ∧ (∀ n, 0 < S.hold n ω ∧ S.state (n+1) ω ≠ S.state n ω) ∧
    Tendsto (fun n => epoch S n ω) atTop atTop ∧
    ∀ t : ℝ≥0, S.H t ω = S.state (segmentIndex S t ω) ω ∧
      S.X t ω = concatenated S t ω) ∧
  (∀ i n j k, j ≠ k → ∀ t : ℝ≥0,
    ∀ A : Set ((Fin (n+1) → E) × (Fin n → ℝ≥0)), MeasurableSet A →
      S.Pmap i {ω | chainHistory S n ω ∈ A ∧ S.state n ω = j ∧
        S.state (n+1) ω = k ∧ t < S.hold n ω} =
      S.Pmap i {ω | chainHistory S n ω ∈ A ∧ S.state n ω = j} *
        ENNReal.ofReal (S.rate j k / exitRate S j * Real.exp (-exitRate S j*(t : ℝ)))) ∧
  (∀ i, ∀ᵐ ω ∂S.Pmap i, ∀ n j, S.driver (n,j) ω 0 = 0 ∧
    ProbabilityTheory.IsCadlag (S.driver (n,j) ω)) ∧
  (∀ i n j, (S.Pmap i).map (S.driver (n,j)) =
      (S.Psingle j).map (fun ω => fun t => (S.single j).X t ω)) ∧
  (∀ i n j k, j ≠ k → (S.Pmap i).map (S.mark (n,j,k)) = S.jumpLaw j k) ∧
  (∀ i, iIndepFun S.driver (S.Pmap i) ∧ iIndepFun S.mark (S.Pmap i) ∧
    Indep (MeasurableSpace.comap (fun ω => fun a => S.driver a ω) inferInstance)
      (MeasurableSpace.comap (fun ω => fun a => S.mark a ω) inferInstance) (S.Pmap i) ∧
    Indep (MeasurableSpace.comap (fun ω => (fun a => S.driver a ω, fun a => S.mark a ω)) inferInstance)
      (MeasurableSpace.comap (fun ω => (fun n => S.state n ω, fun n => S.hold n ω)) inferInstance) (S.Pmap i)) ∧
  (∀ i, Adapted (S.Fmap i) S.X ∧ Adapted (S.Fmap i) S.H ∧ (S.Fmap i).IsRightContinuous ∧
    ∀ t : ℝ≥0, S.Fmap i t =
      (⨆ s : Iic t, MeasurableSpace.comap (fun ω => (S.X s.1 ω,S.H s.1 ω)) inferInstance) ⊔
      MeasurableSpace.generateFrom {A : Set Ω | ∃ N : Set Ω,
        MeasurableSet N ∧ S.Pmap i N = 0 ∧ A ⊆ N})

def SwitchStanding (S : SwitchingModel E Ω) : Prop :=
  IsMAP S ∧ (∀ i, Base (S.single i) ∧ ResolventRegular (S.single i)) ∧
  ∀ i j, i ≠ j → Integrable (fun z : ℝ => z) (S.jumpLaw i j)

def discount (S : SwitchingModel E Ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-(∫ u in (0 : ℝ)..(t : ℝ), S.q (S.H u.toNNReal ω)))

def switchReserve (S : SwitchingModel E Ω) (x : ℝ) (π : Policy Ω)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  x + S.X t ω - π.L t ω + π.R t ω

def switchNPV (S : SwitchingModel E Ω) (i : E) (A : ℝ≥0 → Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω)
    ∂(pathMeasure (fun u => A u ω)) ∂S.Pmap i

def switchAdmissible (S : SwitchingModel E Ω) (i : E) (x : ℝ) (π : Policy Ω) : Prop :=
  IsPolicy (P := S.Pmap i) (F := S.Fmap i) π ∧
  (∀ᵐ ω ∂S.Pmap i, ∀ t, 0 ≤ switchReserve S x π t ω) ∧
  switchNPV S i π.R < ⊤

def switchValue (S : SwitchingModel E Ω) (β : ℝ) (i : E) (π : Policy Ω) : EReal :=
  (switchNPV S i π.L : EReal) - (β : EReal)*(switchNPV S i π.R : EReal)

def switchOpt (S : SwitchingModel E Ω) (β x : ℝ) (i : E) : EReal :=
  ⨆ π : {π : Policy Ω // switchAdmissible S i x π}, switchValue S β i π.1

def Barriers (S : SwitchingModel E Ω) (b : E → ℝ) : Prop :=
  ∀ i, Eligible (S.single i) (b i)

def IsSwitchBarrier (S : SwitchingModel E Ω) (i : E) (b : E → ℝ) (x : ℝ) (π : Policy Ω) : Prop :=
  IsPolicy (P := S.Pmap i) (F := S.Fmap i) π ∧ ∀ᵐ ω ∂S.Pmap i,
    (∀ t, switchReserve S x π t ω ∈ Icc 0 (b (S.H t ω))) ∧
    pathMeasure (fun t => π.L t ω)
      {t : ℝ | 0 ≤ t ∧ switchReserve S x π t.toNNReal ω = b (S.H t.toNNReal ω)}ᶜ = 0 ∧
    pathMeasure (fun t => π.R t ω)
      {t : ℝ | 0 ≤ t ∧ switchReserve S x π t.toNNReal ω = 0}ᶜ = 0 ∧
    pathMeasure (fun t => π.L t ω) ⟂ₘ pathMeasure (fun t => π.R t ω)

open Classical in
def switchBarrier (S : SwitchingModel E Ω) (i : E) (b : E → ℝ) (x : ℝ) : Policy Ω :=
  if h : ∃ π : Policy Ω, IsSwitchBarrier S i b x π then Classical.choose h
  else ⟨fun _ _ => 0, fun _ _ => 0⟩

def V (S : SwitchingModel E Ω) (β x : ℝ) (i : E) : ℝ :=
  (switchOpt S β x i).toReal

def Vb (S : SwitchingModel E Ω) (β : ℝ) (b : E → ℝ) (x : ℝ) (i : E) : ℝ :=
  (switchValue S β i (switchBarrier S i b x)).toReal

def Bspace (f : ℝ → E → ℝ) : Prop :=
  ∀ i, ContinuousOn (fun x => f x i) (Ici 0) ∧
    ∃ C : ℝ, ∀ x ≥ 0, |f x i| ≤ C*(1+x)

def affineExtend (β : ℝ) (f : ℝ → E → ℝ) (x : ℝ) (i : E) : ℝ :=
  if x ≤ 0 then β*x + f 0 i else f x i

def hat (S : SwitchingModel E Ω) (β : ℝ) (f : ℝ → E → ℝ) (x : ℝ) (i : E) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), S.rate i j / exitRate S i *
    ∫ z, affineExtend β f (x+z) j ∂S.jumpLaw i j

def Dspace (S : SwitchingModel E Ω) (β : ℝ) (f : ℝ → E → ℝ) : Prop :=
  Bspace f ∧ ∀ i,
    ConcaveOn ℝ (Ici 0) (fun x => hat S β f x i) ∧
    (∀ x ≥ 0, ∀ y ≥ x, 0 ≤ hat S β f y i-hat S β f x i ∧
      hat S β f y i-hat S β f x i ≤ β*(y-x)) ∧
    rightSlope (fun x => hat S β f x i) 0 ≤ β ∧
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ Tendsto (rightSlope (fun x => hat S β f x i)) atTop (𝓝 l)

def supDist (f h : ℝ → E → ℝ) : ℝ≥0∞ :=
  ⨆ (x : ℝ) (i : E), if 0 ≤ x then ENNReal.ofReal |f x i-h x i| else 0

def K (S : SwitchingModel E Ω) : ℝ :=
  sSup (Set.range (fun i => exitRate S i / (S.q i + exitRate S i)))

def Gamma (S : SwitchingModel E Ω) (β : ℝ) (f : ℝ → E → ℝ) (x : ℝ) (i : E) : ℝ :=
  (terminalOpt (S.single i) (S.q i) (exitRate S i) β x (fun y => hat S β f y i)).toReal

def Tb (S : SwitchingModel E Ω) (β : ℝ) (b : E → ℝ) (f : ℝ → E → ℝ) (x : ℝ) (i : E) : ℝ :=
  barrierValue (S.single i) (S.q i) (exitRate S i) β (b i) x (fun y => hat S β f y i)

end Mata2024


