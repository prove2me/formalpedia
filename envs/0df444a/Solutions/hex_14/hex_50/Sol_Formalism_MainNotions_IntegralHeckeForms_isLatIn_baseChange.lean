-- Prove2me | solution 1 for Formalism.MainNotions.IntegralHeckeForms.isLatIn_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:33:13.097438+00:00
-- url     : https://prove2.me/submissions/9882d1cb-ac95-4b52-8057-763cf4972953

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_5f.hex_d2.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCutOperator
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_c0.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWExportTransfer
import Definitions.hex_e7.hex_f3.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWLengthBaseChange
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Theorems.hex_45.hex_b0.Thm_Formalism_MainNotions_IntegralHeckeForms_full_span
import Theorems.hex_03.hex_e9.Thm_P2M_Formalism_MainNotions_IntegralHeckeForms_baseChange_mono__27f9a63df87f
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
open Formalism.IrreducibleCountingLemmas
variable {O : Type} [CommRing O] [IsDomain O] {W : Type} [AddCommGroup W] [Module O W]
  [Module (FractionRing O) W] [IsScalarTower O (FractionRing O) W]
omit [Module (FractionRing O) W] [IsScalarTower O (FractionRing O) W]
namespace Formalism.MainNotions.IntegralHeckeForms
theorem _root_.solution (O' : Type) [CommRing O'] [IsDomain O'] [Algebra O O']
    (hinj : Function.Injective (algebraMap O O')) (P V : Submodule O W) (h : IsLatIn P V) :
    IsLatIn (P.baseChange O') (V.baseChange O') := by
  obtain ⟨⟨t, ht⟩, hle, hfull⟩ := h
  refine ⟨?_, baseChange_mono' O' hle, ?_⟩
  · rw [← ht, Submodule.baseChange_span]
    exact Submodule.fg_span (t.finite_toSet.image _)
  · rw [Submodule.baseChange_eq_span O' V]
    apply full_span
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨c, hc, hcv⟩ := hfull v hv
    refine ⟨algebraMap O O' c, (map_ne_zero_iff _ hinj).2 hc, ?_⟩
    rw [TensorProduct.mk_apply, algebraMap_smul, ← TensorProduct.tmul_smul]
    exact Submodule.tmul_mem_baseChange_of_mem 1 hcv
end Formalism.MainNotions.IntegralHeckeForms
