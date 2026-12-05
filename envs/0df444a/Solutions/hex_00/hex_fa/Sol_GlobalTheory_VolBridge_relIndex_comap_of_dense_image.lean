-- Prove2me | solution 1 for GlobalTheory.VolBridge.relIndex_comap_of_dense_image
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:54:36.809177+00:00
-- url     : https://prove2.me/submissions/fd21a267-8d4d-425d-96c3-7a00552999f9

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_0d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtXCastAdd
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeUnipotentHaarAndModulus
import Definitions.hex_73.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricLevelsCharactersDoubleCosetsAgreeRationStatement
import Definitions.hex_af.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemN1IffLocalHomStatement
import Definitions.hex_cf.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemR1IffLocalHomStatement
import Definitions.hex_77.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemStabLocalizedStdLatticeIffIntegralGLStatement
import Definitions.hex_f5.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsN1LocalHomMemOpenStatement
import Definitions.hex_b0.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsColSpaceAutToLocalGLMemOpenDenseStatement
import Definitions.hex_25.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HaarVolumeRatioCompactEqRelIndexRatioStatement
import Definitions.hex_48.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HaarOpenSubgroupVolumeInvEqRelIndexStatement
import Definitions.hex_d2.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsOpenMirabolicConjInfIntegralGLUnipotentStatement
import Definitions.hex_97.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsOpenMirabolicProjectionToGLStatement
import Definitions.hex_95.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemMirabolicProjectionIffColSpaceAutToLocalGLStatement
import Definitions.hex_9b.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IndexComapEqOfCosetsHit
import Definitions.hex_5d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalVolumeAgreesRowSubgroupUnitary
import Theorems.hex_a6.hex_d7.Thm_GlobalTheory_VolBridge_index_comap_of_dense_image
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
noncomputable section
open GlobalTheory GlobalTheory.VolBridge
theorem solution {Γ G : Type} [Group Γ] [Group G] (φ : Γ →* G)
    (K U : Subgroup G) (h : ∀ g ∈ U, ∃ γ, (φ γ)⁻¹ * g ∈ K ⊓ U) :
    (K.comap φ).relIndex (U.comap φ) = K.relIndex U := by
  let f : U.comap φ →* U := φ.subgroupComap U
  have hc : (K.comap φ).subgroupOf (U.comap φ) = (K.subgroupOf U).comap f := by
    ext x
    exact Iff.rfl
  have key := index_comap_of_dense_image f (K.subgroupOf U) (by
    rintro ⟨b, hb⟩
    obtain ⟨γ, hγK, hγU⟩ := h b hb
    have hγ : φ γ ∈ U := by
      have := U.mul_mem hb (U.inv_mem hγU)
      simpa using this
    refine ⟨⟨γ, hγ⟩, ?_⟩
    exact hγK)
  simp only [Subgroup.relIndex]
  rw [hc, key]
