-- Prove2me | Definitions.hex_83.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetDoubledCoordinatesToRationalCoords
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetDoubledCoordinatesToRationalCoords
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T16:27:30.260048+00:00
-- url     : https://prove2.me/theorems/83c895ff-706f-508f-9570-a8828d2aaf9b
-- title:
--   Det Doubled Coordinates To Rational Coords
-- statement:
--   Definitions and structural lemmas for Det Doubled Coordinates To Rational Coords, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DetDoubledCoordinatesToRationalCoords.lean

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero


set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
namespace GlobalTheory.SW.DblDet
noncomputable section
def shuffle {T : Type} {r g : ℕ} (p0 : ℕ) (idx : Fin g ≃ T × Fin r) :
    (Fin g ⊕ Fin g → ℂ) ≃ₗ[ℂ] (T → Fin r → ℂ) × (T → Fin r → ℂ) where
  toFun v := (fun τ a => if (a : ℕ) < p0 then v (Sum.inl (idx.symm (τ, a))) else
      v (Sum.inr (idx.symm (τ, a))),
    fun τ a => if (a : ℕ) < p0 then v (Sum.inr (idx.symm (τ, a))) else
      v (Sum.inl (idx.symm (τ, a))))
  invFun u := Sum.elim
    (fun i => if ((idx i).2 : ℕ) < p0 then u.1 (idx i).1 (idx i).2 else u.2 (idx i).1 (idx i).2)
    (fun i => if ((idx i).2 : ℕ) < p0 then u.2 (idx i).1 (idx i).2 else u.1 (idx i).1 (idx i).2)
  map_add' v w := by
    ext τ a <;> by_cases h : (a : ℕ) < p0 <;> simp [h]
  map_smul' c v := by
    ext τ a <;> by_cases h : (a : ℕ) < p0 <;> simp [h]
  left_inv v := by
    funext i
    rcases i with i | i <;> by_cases h : ((idx i).2 : ℕ) < p0 <;> simp [h]
  right_inv u := by
    ext τ a <;> by_cases h : (a : ℕ) < p0 <;> simp [h]
def blocks {T : Type} {r : ℕ} (A A' : T → Matrix (Fin r) (Fin r) ℂ) :
    ((T → Fin r → ℂ) × (T → Fin r → ℂ)) →ₗ[ℂ] ((T → Fin r → ℂ) × (T → Fin r → ℂ)) :=
  LinearMap.prodMap
    (LinearMap.pi fun τ => (Matrix.toLin' (A τ)).comp (LinearMap.proj τ))
    (LinearMap.pi fun τ => (Matrix.toLin' (A' τ)).comp (LinearMap.proj τ))
def coordMap {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) :
    ((X.Ψ → Fin r → ℂ) × (X.Ψ → Fin r → ℂ)) →ₗ[ℂ] (QI E r → ℂ) where
  toFun u p := ∑ τ : X.Ψ,
    (τ.1 (Module.finBasis ℚ E p.2) * ((-(τ.1 X.κ0 / 2)) • (X.Gm.map τ.1 *ᵥ u.1 τ)) p.1 +
      ((τ.1 X.κ0 / 2) • (u.2 τ ᵥ* X.Gm.map τ.1)) p.1 * conj (τ.1 (Module.finBasis ℚ E p.2)))
  map_add' u v := by
    funext p
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, Matrix.add_vecMul,
      ← Finset.sum_add_distrib, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun τ _ => by ring
  map_smul' c u := by
    funext p
    simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul,
      Matrix.smul_vecMul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by ring
end
end GlobalTheory.SW.DblDet


