-- Prove2me | solution 1 for Formalism.L2.Col.exists_emultiplicity_eq_vAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:08:40.584759+00:00
-- url     : https://prove2.me/submissions/6c6ac3d4-9fe4-4f59-b5e5-842b1e81179c

import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_6d.hex_b0.Def_Formalism_SizeWindowBrackets_SBrDiv
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_66.hex_41.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_InvariantKernelTraceVanishes
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_c6.hex_61.Def_Formalism_SizeWindowBrackets_JointCSlopeExists
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Theorems.hex_81.hex_8b.Thm_Formalism_L2_Col_valuation_ow_unit
import Theorems.hex_10.hex_2a.Thm_Formalism_L2_Col_vAdd_unifW
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b7.hex_66.Thm_Formalism_L2_Col_IsUnifW_irreducible
import Theorems.hex_3e.hex_fb.Thm_Formalism_L2_Col_exists_isUnifW
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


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
open Formalism Formalism.L2 Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K]
open Formalism.BasicNotions (vAdd)
namespace Formalism.L2.Col
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) {ϖ : Ow w} (hϖ : Irreducible ϖ)
    {r : Ow w} (hr : r ≠ 0) :
    ∃ n : ℕ, emultiplicity ϖ r = n ∧ vAdd w (algebraMap (Ow w) K r) = n := by
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hϖ
  refine ⟨n, ?_, ?_⟩
  · rw [emultiplicity_eq_of_associated_right (associated_unit_mul_left (ϖ ^ n) (u : Ow w) u.isUnit),
      emultiplicity_pow_self_of_prime hϖ.prime]
  · obtain ⟨ϖ0, h0⟩ := exists_isUnifW w
    obtain ⟨v, hv⟩ := IsDiscreteValuationRing.associated_of_irreducible (Ow w) h0.irreducible hϖ
    have hval : w.valuation K (algebraMap (Ow w) K ϖ) = w.valuation K (algebraMap (𝓞 K) K ϖ0) := by
      rw [← hv, map_mul, map_mul, valuation_ow_unit, mul_one, ← IsScalarTower.algebraMap_apply]
    have h1 := vAdd_unifW h0
    unfold Formalism.BasicNotions.vAdd at h1 ⊢
    rw [map_mul, map_mul, valuation_ow_unit, one_mul, map_pow, map_pow, hval, WithZero.log_pow,
      nsmul_eq_mul]
    have h2 : WithZero.log (w.valuation K (algebraMap (𝓞 K) K ϖ0)) = -1 := by omega
    rw [h2]
    ring
end Formalism.L2.Col
