-- Prove2me | solution 1 for Formalism.L2.NTwTied.smul_eG_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:53:16.155386+00:00
-- url     : https://prove2.me/submissions/3aaf7c8a-9dfb-426e-91b8-d2b3e4eb534f

import Definitions.hex_57.hex_7a.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwDefs
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_52.hex_48.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedGal
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Theorems.hex_26.hex_30.Thm_Formalism_L2_eG_mul_self
import Theorems.hex_12.hex_e6.Thm_Formalism_L2_goodPart_le_typeSubspace
import Theorems.hex_50.hex_39.Thm_Formalism_L2_NTwTied_mem_range_iff
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.TwC Polynomial
open scoped TensorProduct NNReal
open Formalism Formalism.L2
namespace Formalism.L2
namespace NTwTied
theorem _root_.solution {D : D7} {F : TwFrame D} (T : NTwTied D F) (i : D.ntw.Tw) (j : ℕ) (b : Bool)
    (c : D.ntw.O i) (f : D.nexp.Fm i j b) (hf : f ∈ NForms.Fm0 D i j b)
    (hB : c • NForms.eG D i j b f ∈ D.nexp.Bsup i j b) :
    c • NForms.eG D i j b f ∈ LinearMap.range (D.nexp.embB i j b) := by
  rw [T.mem_range_iff]
  refine ⟨hB, ?_, ?_⟩
  · rw [← algebraMap_smul (FractionRing (D.ntw.O i))]
    exact (NForms.Fm0 D i j b).smul_mem _ (goodPart_le_typeSubspace D i j b ⟨f, hf, rfl⟩)
  · rw [← algebraMap_smul (FractionRing (D.ntw.O i)), map_smul, ← Module.End.mul_apply, eG_mul_self]
end NTwTied
end Formalism.L2
