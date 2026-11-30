-- Prove2me | Definitions.hex_b8.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_FibreNormCharpolyFalse
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_FibreNormCharpolyFalse
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:27:34.424388+00:00
-- url     : https://prove2.me/theorems/b83125d3-4654-50ba-8315-e878f1c328bc
-- title:
--   Fibre Norm Charpoly False
-- statement:
--   Definitions and structural lemmas for Fibre Norm Charpoly False, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/FibreNormCharpolyFalse.lean

import Mathlib
import Definitions.hex_2b.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormCharpoly
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
namespace FibreNormCharpoly
end FibreNormCharpoly
namespace ProjLine
open ProjLine
def swapIx : (Σ k, GlobalTheory (Fin 2) k) → (Σ k, GlobalTheory (Fin 2) k) := fun p => ⟨(), Fin.rev p.2⟩
theorem swapIx_injective : Function.Injective swapIx := by
  rintro ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩ h
  have : Fin.rev i = Fin.rev j := by simpa [swapIx] using h
  rw [Fin.rev_inj] at this
  rw [this]
theorem swap_injective :
    Function.Injective ((algebraMap (MRing (GlobalTheory (Fin 2))) Kfr).comp (rename swapIx).toRingHom) :=
  (IsFractionRing.injective (MRing (GlobalTheory (Fin 2))) Kfr).comp (rename_injective _ swapIx_injective)
def swapK : Kfr →+* Kfr := IsFractionRing.lift swap_injective
theorem swapK_Xk (i : Fin 2) : swapK (Xk i) = Xk (Fin.rev i) := by
  simp [swapK, Xk, IsFractionRing.lift_algebraMap, swapIx]
theorem swapK_u : swapK u = u⁻¹ := by
  rw [u, map_div₀, swapK_Xk, swapK_Xk, inv_div]
  rfl
theorem closure_le_comap_swapK :
    Subfield.closure ({u} : Set Kfr) ≤ (Subfield.closure ({u} : Set Kfr)).comap swapK := by
  rw [Subfield.closure_le]
  rintro _ rfl
  show swapK u ∈ Subfield.closure ({u} : Set Kfr)
  rw [swapK_u]
  exact inv_mem (Subfield.subset_closure rfl)
def swapF : FnField →+* FnField :=
  (swapK.comp incl).codRestrict (Subfield.closure ({u} : Set Kfr)) fun x => closure_le_comap_swapK x.2
def Lc : Fin 2 → MRing (GlobalTheory (Fin 2)) :=
  ![X ⟨(), 0⟩ * X ⟨(), 1⟩, X ⟨(), 0⟩ ^ 2 + X ⟨(), 1⟩ ^ 2]
end ProjLine
namespace FibreNormCharpoly
open ProjLine
end FibreNormCharpoly
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


