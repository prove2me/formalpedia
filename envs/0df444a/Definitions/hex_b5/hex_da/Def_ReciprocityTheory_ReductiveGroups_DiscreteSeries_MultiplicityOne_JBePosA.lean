-- Prove2me | Definitions.hex_b5.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T05:52:39.318212+00:00
-- url     : https://prove2.me/theorems/b5da4082-d257-40ba-a090-35a7743e5d9c
-- title:
--   JBe Pos A
-- statement:
--   Definitions and structural lemmas for JBe Pos A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBePosA.lean

import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_8f.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JPairs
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
def sP (p : Mt k r × Mt k r) : Mat k r := Matrix.of p.2 * Matrix.of p.1
def SS (z : Fin (2 * r + k + 1) → ℂ) : Set (Mt k r × Mt k r) :=
  {p | (Matrix.of p.1 : Mat k r) ∈ UWset k r z ∧ (Matrix.of p.2 : Mat k r) ∈ Nset k r}
def Lq (q p : Mt k r × Mt k r) : Mt k r × Mt k r :=
  (lmulM (Matrix.of q.1) p.1, lmulM (Matrix.of q.2) (conjM (Matrix.of q.1) p.2))
def Sh (p : Mt k r × Mt k r) : Mt k r × Mt k r := (p.1, conjM (Matrix.of p.1)⁻¹ (invM p.2))
def Iv (p : Mt k r × Mt k r) : Mt k r × Mt k r := (invM (Sh p).1, (Sh p).2)
def Tm (p : Mt k r × (Mt k r × Mt k r)) : Mt k r × (Mt k r × Mt k r) :=
  (mulM (p.1, mulM (p.2.2, p.2.1)), p.2)
section meas
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] (D : RealPlaceData k r Wp Wp)
end meas
section pi
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] (D : RealPlaceData k r Wp Wp)
def PiO (p : Mt k r × Mt k r) : Wp →L[ℂ] Wp := psiD D (Matrix.of p.2) • D.π (Matrix.of p.1)
end pi
end ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity


