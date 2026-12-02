-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m810_avram_last_exit_restart_integral_v5
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-01T21:58:21.327355+00:00
-- url     : https://prove2.me/submissions/388b43fc-1df6-49b2-81ce-0e45ffebb505

import Definitions.hex_2c.hex_fc.Def_Kyprianou_Ch08_BorelRestartLaw
import Theorems.hex_a1.hex_4e.Thm_Kyprianou_Ch08_StageB_p2m810_last_exit_functional_borel_measurable
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

/-!
# The restart identity of Exercise 8.10(iii) reduced to the published strong Markov law

`p2m810_avram_last_exit_restart_integral_v3` (theorem `f114bad8`) asks for the equality

```
(∫ ω, recTopCoe 0 (fun t => e^{-q t} · discountedAt q (lastNegativeVisit (y + X(t+·)))) (τ₀⁻(y+X) ω) ∂P)
=
(∫ ω, recTopCoe 0 (fun t => e^{-q t} · (∫ η, discountedAt q (lastExitShifted X (y + X t ω) η) ∂P)) (τ₀⁻(y+X) ω) ∂P)
```

This file proves the HYPOTHESIS-FREE twin p2m810_avram_last_exit_restart_integral_v5
(the _v4 twin with the hypothesis hFunc deleted).  It is the accepted proof of the _v4
twin with exactly two edits: the import of Theorems.Thm_Kyprianou_Ch08_StageB_p2m810_last_exit_functional_borel_measurable
and the two lines deriving hFunc from that theorem.

The identity is *exactly* `StrongMarkovRestartLaw` instantiated at

* the level `c ω = y + X (τ ω) ω`,
* the weight `w ω = exp (-q (τ ω))`,
* the path functional `f a g = discountedAt q (lastNegativeVisit (fun s _ => g s) ())`,

together with `StoppingTimeLevels` (which supplies the measurability of `c` and `w`) and the
identification `τ₀⁻(y+X) ω = τ ω`.

The one ingredient that is **not** available from the published statements is the
measurability of the path functional `f` on the path space `ℝ≥0 → ℝ`; it is supplied here as
the explicit hypothesis `hFunc`.  It cannot be discharged from the published definitions:
the measurable space on `ℝ≥0 → ℝ` is the *cylinder* σ-algebra `MeasurableSpace.pi` (Mathlib's
`Pi.borelSpace` instance for the product topology requires a **countable** index type, and
`ℝ≥0` is uncountable), and the last-exit functional is not measurable for the cylinder
σ-algebra.  See `notes.md`.
-/

/-- **The last-exit functional depends on the path only.**  Two paths that agree
pointwise have the same last negative visit time. -/
private theorem lastNegativeVisit_eq_of_path_eq {X Y : ℝ≥0 → Unit → ℝ} (h : ∀ u, X u = Y u) :
    lastNegativeVisit X () = lastNegativeVisit Y () := by
  unfold lastNegativeVisit
  apply congrArg sSup
  ext t
  constructor
  · rintro ⟨u, hu, hpos, hlt⟩
    exact ⟨u, hu, hpos, by rw [← h u]; exact hlt⟩
  · rintro ⟨u, hu, hpos, hlt⟩
    exact ⟨u, hu, hpos, by rw [h u]; exact hlt⟩

/-- **A fresh copy of the path and the shifted last exit agree.**  The fresh copy
`η ↦ X · η` and the shifted process `shifted X z` carry the same last exit below `0`,
because the sample point is absorbed into the path. -/
private theorem lastNegativeVisit_eq_lastExitShifted {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (z : ℝ) (η : Ω) :
    lastNegativeVisit (fun s (_ : Unit) => z + X s η) () = lastExitShifted X z η := by
  unfold lastNegativeVisit lastExitShifted shifted
  rfl

/-- **The restart identity, reduced to the strong Markov restart law -- with no
measurability hypothesis at all.**

This is the exact statement of `p2m810_avram_last_exit_restart_integral_v3` (and of its
`_v4` twin), with the hypothesis `hFunc` **deleted**: the measurability of the path
functional `discountedAt q ∘ lastNegativeVisit` on the path space `ℝ≥0 → ℝ` is now the
theorem `p2m810_last_exit_functional_borel_measurable`, proved in round 11 for the Borel
sigma-algebra `pathBorelSpace` of the product topology.  Everything else is the accepted
proof of the `_v4` twin. -/
theorem solution
    (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (A : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (q y : ℝ) (hq : 0 < q)
    (T : ℝ≥0) (τ : Ω → ℝ≥0)
    (hτ : ∀ ω : Ω, tauMinus (shifted A.X y) 0 ω = (τ ω : WithTop ℝ≥0))
    (hRestart : StrongMarkovRestartLawBorel P F A.X τ T)
    (hLevels : StoppingTimeLevels P F A.X q (fun ω => tauMinus (shifted A.X y) 0 ω)) :
    (∫ ω, WithTop.recTopCoe (C := fun _ => ℝ) (0 : ℝ) (fun t : ℝ≥0 =>
      Real.exp (-q * (t : ℝ)) *
        discountedAt q (lastNegativeVisit (fun s (_ : Unit) => y + A.X (t+s) ω) ()))
      (tauMinus (shifted A.X y) 0 ω) ∂P) = (∫ ω, WithTop.recTopCoe (C := fun _ => ℝ) (0 : ℝ) (fun t : ℝ≥0 =>
      Real.exp (-q * (t : ℝ)) *
        (∫ η, discountedAt q (lastExitShifted A.X (y + A.X t ω) η) ∂P))
      (tauMinus (shifted A.X y) 0 ω) ∂P) := by
  -- (1) The level `y + X (τ ω)` and the weight `exp (-q τ ω)` are measurable at every
  --     time: this is `StoppingTimeLevels`, read off the `τ₀⁻(y+X) = τ` identification.
  have hclevel : ∀ t : ℝ≥0, @Measurable Ω ℝ (F t) inferInstance (fun ω => y + A.X (τ ω) ω) := by
    intro t
    have h := hLevels.2.2 t y
    -- The platform's `StoppingTimeLevels` states the level with its own `match` on
    -- `tauMinus (shifted A.X y) 0 ω`.  `convert` bridges that form to the one the statement
    -- needs, and the identification `τ₀⁻(y+X) ω = τ ω` closes the pointwise goal.
    convert h using 1
    funext ω
    -- The scrutinee of the platform's `match` is the beta-redex
    -- `(fun ω => tauMinus (shifted A.X y) 0 ω) ω`, whose inner `ω` SHADOWS the pointwise one.
    -- `dsimp only` beta-reduces it, and the identification then applies to the right variable.
    dsimp only
    rw [hτ ω]
  have hweight : ∀ t : ℝ≥0, @Measurable Ω ℝ (F t) inferInstance
      (fun ω => Real.exp (-q * (τ ω : ℝ))) := by
    intro t
    have h := hLevels.2.1 t
    convert h using 1
    funext ω
    -- The scrutinee of the platform's `match` is the beta-redex
    -- `(fun ω => tauMinus (shifted A.X y) 0 ω) ω`, whose inner `ω` SHADOWS the pointwise one.
    -- `dsimp only` beta-reduces it, and the identification then applies to the right variable.
    dsimp only
    rw [hτ ω]
  -- (2) The restart law, instantiated at the level `y + X (τ ω)`, the weight
  --     `exp (-q τ ω)` and the last-exit functional, on the whole of `Ω` at time `0`.
  -- (0) The measurability hypothesis of the _v4 twin is now a THEOREM:
  --     p2m810_last_exit_functional_borel_measurable.  This single line is the whole
  --     difference between the _v4 and the _v5 twins.
  have hFunc : LastExitFunctionalBorelMeasurable q :=
    p2m810_last_exit_functional_borel_measurable q
  have hFunc' : ∀ a : ℝ, PathBorelMeasurable (fun (g : ℝ≥0 → ℝ) =>
      discountedAt q (lastNegativeVisit (fun s (_ : Unit) => g s) ())) := by
    intro a
    exact hFunc a
  have hlaw := hRestart.2
    (fun ω => y + A.X (τ ω) ω)
    (fun ω => Real.exp (-q * (τ ω : ℝ)))
    (fun _ (g : ℝ≥0 → ℝ) => discountedAt q (lastNegativeVisit (fun s (_ : Unit) => g s) ()))
    hFunc'
    (fun ω => Real.exp_nonneg _)
    0 Set.univ (by exact bot_le) MeasurableSet.univ (hclevel 0) (hweight 0)
  -- (3) The `⊤` branch of `recTopCoe` is dead: `τ ω` is a finite `ℝ≥0`.
  have hrec (G : ℝ≥0 → ℝ) (x : ℝ≥0) :
      WithTop.recTopCoe (C := fun _ => ℝ) (0 : ℝ) G (x : WithTop ℝ≥0) = G x := by
    rfl
  -- (4) The restarted path of the law is the target's path.
  have hpath : ∀ ω : Ω,
      lastNegativeVisit (fun s (_ : Unit) =>
          (y + A.X (τ ω) ω) + A.X ((τ ω) + s) ω - A.X (τ ω) ω) ()
        = lastNegativeVisit (fun s (_ : Unit) => y + A.X ((τ ω) + s) ω) () := by
    intro ω
    apply lastNegativeVisit_eq_of_path_eq
    intro u
    ring
  -- (5) The target's integrands, with `τ₀⁻(y+X) ω = τ ω` and the `⊤` branch removed.
  simp_rw [hτ]
  simp_rw [hrec]
  -- (6) The left-hand side is the law's left-hand side.
  have hL : (∫ ω, Real.exp (-q * (τ ω : ℝ)) *
        discountedAt q (lastNegativeVisit (fun s (_ : Unit) => y + A.X ((τ ω) + s) ω) ()) ∂P)
      = ∫ ω, Real.exp (-q * (τ ω : ℝ)) *
        discountedAt q (lastNegativeVisit (fun s (_ : Unit) =>
          (y + A.X (τ ω) ω) + A.X ((τ ω) + s) ω - A.X (τ ω) ω) ()) ∂P := by
    have heq : (fun ω => Real.exp (-q * (τ ω : ℝ)) *
          discountedAt q (lastNegativeVisit (fun s (_ : Unit) => y + A.X ((τ ω) + s) ω) ()))
        = (fun ω => Real.exp (-q * (τ ω : ℝ)) *
          discountedAt q (lastNegativeVisit (fun s (_ : Unit) =>
            (y + A.X (τ ω) ω) + A.X ((τ ω) + s) ω - A.X (τ ω) ω) ())) :=
      funext (fun ω => by rw [hpath ω])
    rw [heq]
  -- (7) The right-hand side is the law's right-hand side.
  --     (7a) the weight comes out of the inner integral;
  have hR1 (ω : Ω) (G : Ω → ℝ) :
      (∫ η, Real.exp (-q * (τ ω : ℝ)) * G η ∂P)
        = Real.exp (-q * (τ ω : ℝ)) * (∫ η, G η ∂P) :=
    integral_const_mul _ _
  --     (7b) the last exit of the fresh copy is the shifted last exit;
  have hR2 (ω : Ω) :
      (∫ η, Real.exp (-q * (τ ω : ℝ)) *
          discountedAt q (lastExitShifted A.X (y + A.X (τ ω) ω) η) ∂P)
        = ∫ η, Real.exp (-q * (τ ω : ℝ)) *
          discountedAt q (lastNegativeVisit (fun s (_ : Unit) =>
            (y + A.X (τ ω) ω) + A.X s η) ()) ∂P := by
    apply integral_congr_ae
    refine Filter.Eventually.of_forall (fun η => ?_)
    exact (congrArg (fun v => Real.exp (-q * (τ ω : ℝ)) * discountedAt q v)
      (lastNegativeVisit_eq_lastExitShifted A.X (y + A.X (τ ω) ω) η)).symm
  have hR : (∫ ω, Real.exp (-q * (τ ω : ℝ)) *
        (∫ η, discountedAt q (lastExitShifted A.X (y + A.X (τ ω) ω) η) ∂P) ∂P)
      = ∫ ω, (∫ η, Real.exp (-q * (τ ω : ℝ)) *
        discountedAt q (lastNegativeVisit (fun s (_ : Unit) =>
          (y + A.X (τ ω) ω) + A.X s η) ()) ∂P) ∂P := by
    have heq : (fun ω => Real.exp (-q * (τ ω : ℝ)) *
          (∫ η, discountedAt q (lastExitShifted A.X (y + A.X (τ ω) ω) η) ∂P))
        = (fun ω => ∫ η, Real.exp (-q * (τ ω : ℝ)) *
          discountedAt q (lastNegativeVisit (fun s (_ : Unit) =>
            (y + A.X (τ ω) ω) + A.X s η) ()) ∂P) := by
      funext ω
      calc Real.exp (-q * (τ ω : ℝ)) *
            (∫ η, discountedAt q (lastExitShifted A.X (y + A.X (τ ω) ω) η) ∂P)
          = ∫ η, Real.exp (-q * (τ ω : ℝ)) *
              discountedAt q (lastExitShifted A.X (y + A.X (τ ω) ω) η) ∂P :=
            (hR1 ω _).symm
        _ = ∫ η, Real.exp (-q * (τ ω : ℝ)) *
              discountedAt q (lastNegativeVisit (fun s (_ : Unit) =>
                (y + A.X (τ ω) ω) + A.X s η) ()) ∂P := hR2 ω
    rw [heq]
  -- (8) Assemble: the law's identity, with `P.restrict univ = P` and `P univ = 1`.
  have hlaw' : (∫ ω, Real.exp (-q * (τ ω : ℝ)) *
        discountedAt q (lastNegativeVisit (fun s (_ : Unit) =>
          (y + A.X (τ ω) ω) + A.X ((τ ω) + s) ω - A.X (τ ω) ω) ()) ∂P)
      = ∫ ω, (∫ η, Real.exp (-q * (τ ω : ℝ)) *
        discountedAt q (lastNegativeVisit (fun s (_ : Unit) =>
          (y + A.X (τ ω) ω) + A.X s η) ()) ∂P) ∂P := by
    have h := hlaw
    rw [Measure.restrict_univ, IsProbabilityMeasure.measure_univ, ENNReal.toReal_one] at h
    rw [one_mul] at h
    exact h
  rw [hL, hR]
  exact hlaw'
