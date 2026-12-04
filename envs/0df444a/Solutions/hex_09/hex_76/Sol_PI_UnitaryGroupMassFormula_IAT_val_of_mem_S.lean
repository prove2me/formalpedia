-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.IAT.val_of_mem_S
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:37:30.959712+00:00
-- url     : https://prove2.me/submissions/9c80abcf-6178-4e55-a08f-af3a616a2e9f

import Definitions.hex_b9.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegralityOfRationalityLocal
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_63.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocInd
import Definitions.hex_21.hex_26.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondPreservesRationalFormZero
import Definitions.hex_03.hex_e2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfHeckeRamified
import Definitions.hex_d1.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_Development
import Theorems.hex_9a.hex_dd.Thm_Formalism_BasicNotions_D7_mem_locW_iff
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_65.hex_c0.Thm_Formalism_L2_Col_mem_locW_iff
import Theorems.hex_5c.hex_01.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwG_Ld_coe
import Theorems.hex_31.hex_59.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwG_intSpan_smul
import Theorems.hex_74.hex_f0.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwG_inv_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IAT
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField Classical IsDedekindDomain
variable {D : D7} {u : D.what₂.Word}
namespace PI.UnitaryGroupMassFormula.IAT
theorem _root_.solution (T : Forms0 D u) {w : D.what₂.places.Pl} (hw : OverT D u w) (x : Vl D u 0)
    (hx : x ∈ (D.fm u).S 0 w) : ValuesIntegralAllBases T w ((D.fm u).emb 0 x) := by
  intro c B hB
  obtain ⟨t, ht, htx⟩ := (D.mem_locW_iff w _ x).1 hx
  have hB2 : IsLocBasis (D.what₂.places.resChar w)
      (dualSet (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _)) (clsCrd D u 0 (Nat.zero_le _) c)) B := by
    rw [show D.what₂.places.resChar w = (D.mem u).A.T from hw, ← LocalLatticeBases.bwG_Ld_coe]
    exact hB
  obtain ⟨P, hP, hxP⟩ := (T.val0.lat (t • x)).1 htx w c B hB2
  have ht0 : algebraMap (𝓞 D.what₂.LL) D.what₂.LL t ≠ 0 := by
    intro h
    apply ht
    have : t = 0 := FaithfulSMul.algebraMap_injective (𝓞 D.what₂.LL) D.what₂.LL (by rw [h, map_zero])
    rw [this]
    exact zero_mem _
  refine ⟨D.what₂.embLL (algebraMap (𝓞 D.what₂.LL) D.what₂.LL t)⁻¹ • P,
    LocalLatticeBases.bwG_intSpan_smul D w _ _ (LocalLatticeBases.bwG_inv_mem D w ht) hP, fun z => ?_⟩
  have hz := hxP z
  rw [← algebraMap_smul D.what₂.LL t x, LinearMap.map_smulₛₗ, Pi.smul_apply, Pi.smul_apply] at hz
  rw [LinearMap.map_smul, Pi.smul_apply, ← hz, smul_eq_mul, smul_eq_mul, ← mul_assoc, map_inv₀,
    inv_mul_cancel₀ ((map_ne_zero D.what₂.embLL).2 ht0), one_mul]
end PI.UnitaryGroupMassFormula.IAT
