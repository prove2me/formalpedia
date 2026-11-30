-- Prove2me | Definitions.hex_8c.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosB
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosB
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T06:24:48.742707+00:00
-- url     : https://prove2.me/theorems/8c231723-ee26-4017-9a03-2304e2a302fd
-- title:
--   JBe Pos B
-- statement:
--   Definitions and structural lemmas for JBe Pos B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBePosB.lean

import Definitions.hex_b5.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}
def cc (k r : ℕ) : ℝ := max (gN (Hpk k r) ^ 2) 1
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  (D : RealPlaceData k r Wp Wp)
structure Hyp : Prop where
  cw : ClosedW
  cn : ClosedN
  cg : ClosedG
  gl : GNLower
  gi : GNIntSharp
  ci : ConjInv D
  hinv : HaarInv
  ea : EllAdd
  un : UWNormal
  sint : ∀ b : ℝ, AB k r ≤ b → Integrable (fun p : Mt k r × Mt k r => gN (sP p) ^ (-b)) (D.μW.prod D.μN)
structure Coef (c : Mat k r → ℂ) (C a : ℝ) : Prop where
  cont : ContinuousOn c (GV k r)
  C0 : 0 ≤ C
  a0 : 2 * AB k r ≤ a
  bd : ∀ y ∈ GV k r, ‖c y‖ ≤ C * gN y ^ (-a)
def Kf (ξ : Wp) (p : Mt k r × Mt k r) : ℂ := star ⟪ξ, PiO D p ξ⟫_ℂ
def Aq (c : Mat k r → ℂ) (ξ : Wp) (x : Mat k r) : ℂ := ∫ p, c (x * sP p) * Kf D ξ p ∂(D.μW.prod D.μN)
def phi (c : Mat k r → ℂ) (ξ : Wp) (x : Mat k r) : ℂ := star (c x) * Aq D c ξ x
def Bv (c : Mat k r → ℂ) (ξ : Wp) (x : Mat k r) : Wp :=
  ∫ p, star (c (x * sP p)) • PiO D p ξ ∂(D.μW.prod D.μN)
def rho (x : Mat k r) : ℝ := gN x ^ (-AB k r)
def Den (x : Mat k r) : ℝ := ∫ q, rho (x * sP q) ∂(D.μW.prod D.μN)
def bet (x : Mat k r) : ℝ := rho x / Den D x
def GS (z : Fin (2 * r + k + 1) → ℂ) : Set (Mt k r × (Mt k r × Mt k r)) :=
  {w | (Matrix.of w.1 : Mat k r) ∈ GV k r ∧ w.2 ∈ SS z}
end ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity


