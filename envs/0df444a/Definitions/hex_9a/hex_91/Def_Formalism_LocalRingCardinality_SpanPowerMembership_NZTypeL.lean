-- Prove2me | Definitions.hex_9a.hex_91.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeL
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeL
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T08:12:31.523059+00:00
-- url     : https://prove2.me/theorems/9a9130b4-291b-5622-9154-5eae37f41a52
-- title:
--   NZType L
-- statement:
--   Definitions and structural lemmas for NZType L, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeL.lean

import Definitions.hex_06.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions NumberField IsDedekindDomain Polynomial
attribute [local instance] neZero_g fact_g Classical.propDecidable
variable {R : Ranks} (H : Host R)
def etaZ (k : Fin 2) : GL (Fin R.r) (ZMod (H.g k)) →* ℤˣ :=
  (quadraticChar (ZMod (H.g k))).toUnitHom.comp Matrix.GeneralLinearGroup.det
variable (K : Type) [Field K] [CharZero K]
def psiU (k : Fin 2) (v : Fin R.f) : GL (Fin R.r) (ZMod (H.g k)) →* Kˣ :=
  if v.1 ≠ 0 then (Units.map (Int.castRingHom K).toMonoidHom).comp (etaZ H k) else 1
variable (Lb : Lbl H) (what₂ : Rows.Data R) (h : NHyp H what₂)
def PsiU : G0g (ndG H Lb what₂ h) →* Kˣ :=
  ∏ kv : Ix (ndG H Lb what₂ h), (psiU H K kv.1 kv.2).comp (Pi.evalMonoidHom _ kv)
variable (V : Type) [AddCommGroup V] [Module K V]
def actGL : G0g (ndG H Lb what₂ h) →* (V ≃ₗ[K] V) where
  toFun g := LinearEquiv.smulOfUnit (PsiU H K Lb what₂ h g)
  map_one' := by
    ext x
    show PsiU H K Lb what₂ h 1 • x = x
    rw [map_one, one_smul]
  map_mul' a b := by
    ext x
    show PsiU H K Lb what₂ h (a * b) • x = PsiU H K Lb what₂ h a • PsiU H K Lb what₂ h b • x
    rw [map_mul, mul_smul]
end Formalism.BasicNotions.Examples₂.NZ


