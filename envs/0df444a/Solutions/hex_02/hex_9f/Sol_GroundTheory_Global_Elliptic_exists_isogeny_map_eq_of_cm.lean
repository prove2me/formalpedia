-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.exists_isogeny_map_eq_of_cm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:47:06.507691+00:00
-- url     : https://prove2.me/submissions/3e1c5b5f-b6e4-43e4-b3a9-3addaaf0b2a0

import Mathlib
import Definitions.hex_60.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityGalois
import Definitions.hex_1d.hex_30.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityDescent
import Theorems.hex_c0.hex_e8.Thm_GroundTheory_Arith_Abelian_Isogeny_exists_map_eq_of_forall_conj_eq
import Theorems.hex_ec.hex_26.Thm_GroundTheory_Arith_Abelian_Isogeny_invConst_conj
import Theorems.hex_d6.hex_09.Thm_GroundTheory_Global_Elliptic_endConst_apply
import Theorems.hex_53.hex_57.Thm_GroundTheory_Global_Elliptic_endConst_injective
import Theorems.hex_a0.hex_04.Thm_GroundTheory_Global_Elliptic_exists_variableChange_eq_weierstrassCurve
import Theorems.hex_09.hex_b1.Thm_GroundTheory_Global_Elliptic_latticeEnd_eq_cmRing_of_ringEquiv
import Theorems.hex_14.hex_3f.Thm_GroundTheory_Global_Elliptic_mem_cmRing
import Theorems.hex_d8.hex_a2.Thm_GroundTheory_Global_Elliptic_range_endConst
import Theorems.hex_c4.hex_00.Thm_GroundTheory_Global_homConst_toHom
import Theorems.hex_41.hex_fc.Thm_P2M_GroundTheory_Arith_Abelian_Isogeny_ext__e5b6feb17f3e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian IntermediateField Polynomial
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (hK : finrank ℚ K = 2)
  [IsTotallyComplex K]
include hK
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (L : IntermediateField K ℂ) (W : WeierstrassCurve L)
    [W.IsElliptic] (hW : Nonempty (isogEnd (W.baseChange ℂ) ≃+* 𝓞 K))
    (ψ : Isogeny (W.baseChange ℂ) (W.baseChange ℂ)) :
    ∃ φ : Isogeny W W, φ.map (algebraMap L ℂ) = ψ := by
  refine ψ.exists_map_eq_of_forall_conj_eq fun g ↦ ?_
  obtain ⟨Λ, C, hC⟩ := exists_variableChange_eq_weierstrassCurve (W.baseChange ℂ)
  have hΛ : latticeEnd Λ = cmRing (algebraMap K ℂ) := latticeEnd_eq_cmRing_of_ringEquiv
    (algebraMap K ℂ) hK Λ ((latticeEndEquiv Λ).trans ((vcEndEquiv C hC).symm.trans hW.some))
  have hmem : endConst (W.baseChange ℂ) ψ.toHom ∈ cmRing (algebraMap K ℂ) := by
    rw [← hΛ, ← range_endConst hC]
    exact ⟨_, rfl⟩
  obtain ⟨a, ha⟩ := (mem_cmRing (algebraMap K ℂ)).1 hmem
  have hfix : g (endConst (W.baseChange ℂ) ψ.toHom) = endConst (W.baseChange ℂ) ψ.toHom := by
    rw [← ha, IsScalarTower.algebraMap_apply K L ℂ]
    exact g.commutes _
  have hc : invConst (ψ.conj g) = invConst ψ := by
    rw [Isogeny.invConst_conj]
    rw [endConst_apply, homConst_toHom] at hfix
    exact hfix
  have e : endConst (W.baseChange ℂ) (ψ.conj g).toHom = endConst (W.baseChange ℂ) ψ.toHom := by
    rw [endConst_apply, endConst_apply, homConst_toHom, homConst_toHom, hc]
  have e' := congrArg Subtype.val (endConst_injective e)
  exact Isogeny.ext' e'
end GroundTheory.Global.Elliptic
