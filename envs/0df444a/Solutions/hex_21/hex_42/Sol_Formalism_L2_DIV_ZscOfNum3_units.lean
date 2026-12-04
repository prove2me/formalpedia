-- Prove2me | solution 1 for Formalism.L2.DIV.ZscOfNum3_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:49:59.230485+00:00
-- url     : https://prove2.me/submissions/d4ad096c-3d8c-48f4-b216-a99c04509b85

import Mathlib
import Definitions.hex_9c.hex_ce.Def_Formalism_LocalToGlobal_Divisibility_ZscOfNum
import Definitions.hex_48.hex_6a.Def_Formalism_LocalToGlobal_Divisibility_HeckeRI
import Definitions.hex_e3.hex_b3.Def_Formalism_LocalToGlobal_Divisibility_NumericScaleExponentEqExtended

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
variable (A3 : FamIn3 K G Pl0 I0 Ty T m) (P0 : Subgroup G) (ψ0 : P0 →* Kˣ) (Nd : NumDatum)
  (eJ : A3.fam3.base3.J ≃ Fin Nd.R.m) (Nc : ℝ)
namespace Formalism.L2.DIV
theorem _root_.solution (Zs : DefSub A3.fam3.amb3) :
    (ZscOfNum3 A3 P0 ψ0 Nd eJ Nc Zs).E1u = Nd.unitE Nc ∧
      (ZscOfNum3 A3 P0 ψ0 Nd eJ Nc Zs).l3u = Nd.B0 * Real.log (Real.log Nd.sc.x) ∧
      (ZscOfNum3 A3 P0 ψ0 Nd eJ Nc Zs).l6u = (Nd.R.f : ℝ) * (Nd.R.nV : ℝ) ^ 2 * Nd.Lp ∧
      (ZscOfNum3 A3 P0 ψ0 Nd eJ Nc Zs).x = Nd.sc.x ∧ (ZscOfNum3 A3 P0 ψ0 Nd eJ Nc Zs).b = Nd.sc.b ∧
      (ZscOfNum3 A3 P0 ψ0 Nd eJ Nc Zs).la = Real.log (Fintype.card G) ∧
      (ZscOfNum3 A3 P0 ψ0 Nd eJ Nc Zs).de = 8 * (Nd.R.f : ℝ) * (Nd.R.r : ℝ) / ((min (Nd.g 0) (Nd.g 1) : ℕ) : ℝ) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end Formalism.L2.DIV
