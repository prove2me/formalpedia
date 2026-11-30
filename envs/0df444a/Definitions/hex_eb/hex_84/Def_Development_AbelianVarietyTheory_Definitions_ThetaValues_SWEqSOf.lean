-- Prove2me | Definitions.hex_eb.hex_84.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_SWEqSOf
-- name    : Development_AbelianVarietyTheory_Definitions_ThetaValues_SWEqSOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T20:50:53.906327+00:00
-- url     : https://prove2.me/theorems/eb84a5ea-ae96-538b-aeef-aa46e8133189
-- title:
--   SWEq SOf
-- statement:
--   Definitions and structural lemmas for SWEq SOf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/SWEqSOf.lean

import Mathlib
import Definitions.hex_9c.hex_0c.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAtExtExtAll
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_fa.hex_cd.Thm_Formalism_L2_Pj_supN_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.RunIn
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.L2.Pj
variable {D : D7}
def sOf (B : WeightFamilies.Prov D) (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D) {j : ℕ} (w : WeightFamilies.Wt D j) : 𝓞 B.KO :=
  nnW B hinj EX w * (pPow D (c2 D w) (Formalism.MainNotions.DIV.Cons.cHalf w) (Formalism.MainNotions.DIV.Cons.cHalf w) : 𝓞 B.KO)
def ThInt {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (hinj : Function.Injective D.what₂.OtoLL)
    (EX : ErrX D) (w : WeightFamilies.Wt D j) : Prop :=
  X.WWc (sOf B hinj EX w) w ≤ B.Mlat j w
structure SecNorm (B : WeightFamilies.Prov D) where
  N : ∀ j ka, (B.KO →+* ℂ) → B.Cusp j ka → ℝ
  h0 : ∀ j ka σ F, 0 ≤ N j ka σ F
  h1 : ∀ j ka σ F, N j ka σ F = 0 ↔ F = 0
  h2 : ∀ j ka σ (a : B.KO) F, N j ka σ (a • F) = ‖σ a‖ * N j ka σ F
  h3 : ∀ j ka σ F G, N j ka σ (F + G) ≤ N j ka σ F + N j ka σ G
  h4 : ∀ j ka σ F, N j ka σ F ≤ B.supN j ka σ F
def SecNorm.sup (B : WeightFamilies.Prov D) : SecNorm B :=
  ⟨B.supN, B.supN_nonneg, B.supN_eq_zero, B.supN_smul, B.supN_add, fun _ _ _ _ => le_rfl⟩
abbrev SecNorm.base {B : WeightFamilies.Prov D} (n : SecNorm B) : WeightFamilies.Prov D := withNorm B n.N n.h0 n.h1 n.h2 n.h3 n.h4
def recPlusN {T : Top D} (h : LawsP T) (j : ℕ) (hj : InR D j) (n : SecNorm (recB h.toLawsCore)) :
    PJ D n.base T.G.P j :=
  PJ.tol2NormAlt n.N n.h0 n.h1 n.h2 n.h3 n.h4 (recPlus h j hj)
end GlobalTheory.RunIn


