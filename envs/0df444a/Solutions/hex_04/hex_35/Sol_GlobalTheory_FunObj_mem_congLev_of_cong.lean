-- Prove2me | solution 1 for GlobalTheory.FunObj.mem_congLev_of_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:10:07.885143+00:00
-- url     : https://prove2.me/submissions/d4412511-3a9f-4ef9-aa4b-5ce57a9aa783

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_e4.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsMeasLevW
import Definitions.hex_f8.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsMeasDef
import Definitions.hex_3b.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastSmulMemHatL
import Theorems.hex_cf.hex_da.Thm_GlobalTheory_FunObj_natCast_smul_mem_hatL
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_58.hex_42.Thm_GlobalTheory_LevSplit_mem_St_iff
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid Matrix
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FunObj
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
    {hc : CMData F E} {J : Matrix (Fin n) (Fin n) E} {Λ : Submodule (𝓞 E) (Fin n → E)} {𝔪 : Ideal (𝓞 E)} {N : ℕ}
    (hN : (N : 𝓞 E) ∈ 𝔪) {β x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)} (hβ : IsFrame β Λ) (h1 : x ∈ UA hc J) (h2 : x ∈ St β)
    {z : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)} (hz : ∀ i j, z i j ∈ Formalism.L2.Herm.intAf F E)
    (e : (β⁻¹ * x * β).1 - 1 = N • z) : x ∈ congLev hc J Λ 𝔪 := by
  have h3 := (GlobalTheory.LevSplit.mem_St_iff β Λ hβ _).1 h2
  refine ⟨h1, fun y => ⟨h3.1 y, fun hy => ?_⟩, fun y hy => ?_⟩
  · have := h3.2 _ hy
    rwa [mulVec_mulVec, Units.inv_mul, one_mulVec] at this
  · have e1 : x.1 *ᵥ y - y = N • (β.1 *ᵥ (z *ᵥ ((β⁻¹).1 *ᵥ y))) := by
      rw [← mulVec_smul, ← smul_mulVec, ← e, mulVec_mulVec, mulVec_mulVec, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Units.mul_inv, ← Units.val_mul, ← Units.val_mul, sub_mulVec, one_mulVec]
      congr 3
      group
    rw [e1]
    refine natCast_smul_mem_hatL Λ hN ((hβ _).2 fun i => ?_)
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
    show ∑ j : Fin n, _ * _ ∈ _
    exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hz i j) ((hβ y).1 hy j)
end GlobalTheory.FunObj
