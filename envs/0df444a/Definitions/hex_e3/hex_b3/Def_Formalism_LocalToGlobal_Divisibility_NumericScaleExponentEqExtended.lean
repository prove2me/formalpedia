-- Prove2me | Definitions.hex_e3.hex_b3.Def_Formalism_LocalToGlobal_Divisibility_NumericScaleExponentEqExtended
-- name    : Formalism_LocalToGlobal_Divisibility_NumericScaleExponentEqExtended
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T11:56:09.321863+00:00
-- url     : https://prove2.me/theorems/e3b358b0-ed0f-50a0-b452-e09d436c31eb
-- title:
--   Numeric Scale Exponent Eq Extended
-- statement:
--   Definitions and structural lemmas for Numeric Scale Exponent Eq Extended, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/NumericScaleExponentEqExtended.lean

import Mathlib
import Definitions.hex_9c.hex_ce.Def_Formalism_LocalToGlobal_Divisibility_ZscOfNum
import Definitions.hex_48.hex_6a.Def_Formalism_LocalToGlobal_Divisibility_HeckeRI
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
namespace Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.BasicNotions
section Scale3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
def ZscOfNum3 (A3 : FamIn3 K G Pl0 I0 Ty T m) (P0 : Subgroup G) (ψ0 : P0 →* Kˣ) (Nd : NumDatum)
    (eJ : A3.fam3.base3.J ≃ Fin Nd.R.m) (Nc : ℝ) (Zs : DefSub A3.fam3.amb3) : IndefScale A3.fam3.base3 where
  F0 := (ZscOfNum A3.A P0 ψ0 Nd eJ Nc (A3.fam3.toSub2 Zs)).F0
  J0 := (ZscOfNum A3.A P0 ψ0 Nd eJ Nc (A3.fam3.toSub2 Zs)).J0
  E1u := (ZscOfNum A3.A P0 ψ0 Nd eJ Nc (A3.fam3.toSub2 Zs)).E1u
  l3m := (ZscOfNum A3.A P0 ψ0 Nd eJ Nc (A3.fam3.toSub2 Zs)).l3m
  l3u := (ZscOfNum A3.A P0 ψ0 Nd eJ Nc (A3.fam3.toSub2 Zs)).l3u
  l6m := (ZscOfNum A3.A P0 ψ0 Nd eJ Nc (A3.fam3.toSub2 Zs)).l6m
  l6u := (ZscOfNum A3.A P0 ψ0 Nd eJ Nc (A3.fam3.toSub2 Zs)).l6u
  x := (ZscOfNum A3.A P0 ψ0 Nd eJ Nc (A3.fam3.toSub2 Zs)).x
  b := (ZscOfNum A3.A P0 ψ0 Nd eJ Nc (A3.fam3.toSub2 Zs)).b
  la := (ZscOfNum A3.A P0 ψ0 Nd eJ Nc (A3.fam3.toSub2 Zs)).la
  de := (ZscOfNum A3.A P0 ψ0 Nd eJ Nc (A3.fam3.toSub2 Zs)).de
variable (A3 : FamIn3 K G Pl0 I0 Ty T m) (P0 : Subgroup G) (ψ0 : P0 →* Kˣ) (Nd : NumDatum)
  (eJ : A3.fam3.base3.J ≃ Fin Nd.R.m) (Nc : ℝ)
end Scale3
end Formalism.L2.DIV
end


