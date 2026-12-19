-- Prove2me | Definitions.hex_ba.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SmallClassNumbers_OnePoint
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_SmallClassNumbers_OnePoint
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T03:36:47.563687+00:00
-- url     : https://prove2.me/theorems/ba599676-62fb-5c29-a632-afd223f0387e
-- title:
--   One Point
-- statement:
--   Definitions and structural lemmas for One Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SmallClassNumbers/OnePoint.lean

import Definitions.hex_ac.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_WeightInfinitesimalCharacters_OneCharU
import Theorems.hex_2f.hex_ce.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockJumpCount_blockJumps_at_mult

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.GalOfCusp Matrix IsLocalRing
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Z.J
attribute [-instance] UpperTheory.V.Pr.IsCD.toIsDomain UpperTheory.V.Pr.IsCD.toIsDiscreteValuationRing
def UpperTheory.V.SmallClassNumbers.OnePoint : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (K : Type) [Field K] [NumberField K] [IsCMField K] [Algebra K Ω]
    [IsAlgClosure K Ω] (l : ℕ) [Fact l.Prime] (c : Coef l) (N : ℕ) [NeZero N] (e : ℕ) (ψ : DirichletCharacter c.O N),
    eO l c.O = 1 → GD Ω K l e ψ → ∀ ι : Qbar l ≃+* ℂ, Vlen Ω c e ψ ≠ 0 →
    ∃ (D : Dat Ω K c e ψ) (U : D.ULoc) (g₁ : G ℚ Ω) (r : G ℚ Ω →* GG 3 (PadicAlgCl l)) (h : D.IsPt U g₁ r),
      D.Marked g₁ ∧ ¬ Upper D.η r ∧ ¬ Lower D.η r ∧
      (Adm3U ι e N (D.rhoK r h.mult) ∨ Af.Adm2 ι e (N * (discr K).natAbs) (D.rhoK r h.mult))


