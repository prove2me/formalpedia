-- Prove2me | solution 1 for Formalism.IndefR.CxPass.LevelOperators.goodAt_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:33:15.436844+00:00
-- url     : https://prove2.me/submissions/3c78b09f-2335-4dbc-9b8f-dcbd17224413

import Mathlib
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
import Definitions.hex_5d.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPass
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_89.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfRangeAdjoint
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
import Theorems.hex_45.hex_3c.Thm_Formalism_L2_DIV_idemOf_central
import Theorems.hex_7c.hex_b6.Thm_Formalism_L2_DIV_idemOf_mul_self
import Theorems.hex_13.hex_ae.Thm_Formalism_L2_DIV_lvlIdem_idem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open Formalism.IndefR.CxPass.LevelOperators
variable {K : Type} [Field K] [CharZero K] {G : Type} [Group G] [Fintype G] {F : Type} [AddCommGroup F] [Module K F]
namespace Formalism.IndefR.CxPass.LevelOperators
theorem _root_.solution (Xc : Finset (G → K)) (hX : ∀ χ ∈ Xc, IsAbsIrrChar χ) (P : Subgroup G) (ψ : P →* Kˣ) :
    goodAt Xc P ψ * goodAt Xc P ψ = goodAt Xc P ψ := by
  show (idemOf Xc * lvlIdem P ψ) * (idemOf Xc * lvlIdem P ψ) = idemOf Xc * lvlIdem P ψ
  rw [mul_assoc, ← mul_assoc (lvlIdem P ψ), idemOf_central Xc hX (lvlIdem P ψ), mul_assoc, lvlIdem_idem,
    ← mul_assoc, idemOf_mul_self Xc hX]
end Formalism.IndefR.CxPass.LevelOperators
