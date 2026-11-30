-- Prove2me | solution 1 for KrohnRhodes.ext_act_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T04:05:24.846809+00:00
-- url     : https://prove2.me/submissions/fed7d230-608d-4f05-8d3f-ac8c297d5acf

module
public import Definitions.hex_84.hex_46.Def_KrohnRhodes_Defs
public import Mathlib
public import Definitions.hex_e8.hex_9f.Def_KrohnRhodes_Foundations_WreathProduct
public import Definitions.hex_44.hex_2e.Def_KrohnRhodes_Foundations_LocalDivisor
public import Definitions.hex_f6.hex_51.Def_KrohnRhodes_Foundations_ConstantMaps
public import Definitions.hex_0a.hex_c8.Def_KrohnRhodes_Foundations_Division
public import Definitions.hex_dd.hex_f2.Def_KrohnRhodes_Foundations_MonoidWreathBridge
public import Definitions.hex_1e.hex_6b.Def_KrohnRhodes_Foundations_KrasnerKaloujnine
public import Definitions.hex_33.hex_ca.Def_KrohnRhodes_FactorTower
public import Definitions.hex_d6.hex_e7.Def_KrohnRhodes_PrimeDecomposition

set_option autoImplicit true
@[expose] public section
public section
set_option linter.unusedFintypeInType false
open KrohnRhodes
open Green
namespace KrohnRhodes
theorem _root_.solution {M Q : Type} [Monoid M] (act : M →* Function.End Q)
    (N : Submonoid M) : Function.Injective (extAct act N) := by
  intro n₁ n₂ h
  have h2 : (Sum.inr (n₁ * 1) : Q ⊕ ↥N) = Sum.inr (n₂ * 1) :=
    congrFun h (Sum.inr (1 : ↥N))
  rw [mul_one, mul_one] at h2
  exact Sum.inr_injective h2
end KrohnRhodes
