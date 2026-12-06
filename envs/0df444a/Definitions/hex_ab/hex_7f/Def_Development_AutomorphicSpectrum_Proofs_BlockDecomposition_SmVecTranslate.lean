-- Prove2me | Definitions.hex_ab.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmVecTranslate
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmVecTranslate
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:24:44.912856+00:00
-- url     : https://prove2.me/theorems/ab7fb204-2277-588f-8678-2041b78fe52b
-- title:
--   Sm Vec Translate
-- statement:
--   Definitions and structural lemmas for Sm Vec Translate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmVecTranslate.lean

import Mathlib
import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_f0.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatTw
import Definitions.hex_b0.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMap
import Definitions.hex_4c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemRangeOfKer
import Theorems.hex_7e.hex_d3.Thm_GlobalTheory_IwahoriInj_mem_fixed
import Theorems.hex_18.hex_d8.Thm_GlobalTheory_LFun_IsParamVec_mem_fixed
import Theorems.hex_98.hex_62.Thm_GlobalTheory_LGrp_mem_fixed
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e1.hex_a0.Thm_GlobalTheory_OpTrace_mem_fixed
import Theorems.hex_26.hex_99.Thm_GlobalTheory_UnitarySwap_SelfDual_inter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open GlobalTheory.CompanionTheory.NodeSep PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.CompanionTheory.NodeSep
section Geo
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}
end Geo
section Gen
variable {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
def smSub (ρ : Representation ℂ G V) : Submodule ℂ V where
  carrier := {x | SmVec ρ x}
  add_mem' := by
    rintro a b ⟨U, hU, ha⟩ ⟨U', hU', hb⟩
    refine ⟨U ⊓ U', hU.inter hU', GlobalTheory.LGrp.mem_fixed.2 fun u hu => ?_⟩
    rw [map_add, GlobalTheory.LGrp.mem_fixed.1 ha u hu.1, GlobalTheory.LGrp.mem_fixed.1 hb u hu.2]
  zero_mem' := ⟨⊤, isOpen_univ, GlobalTheory.LGrp.mem_fixed.2 fun u _ => map_zero _⟩
  smul_mem' := by
    rintro c a ⟨U, hU, ha⟩
    refine ⟨U, hU, GlobalTheory.LGrp.mem_fixed.2 fun u hu => ?_⟩
    rw [map_smul, GlobalTheory.LGrp.mem_fixed.1 ha u hu]
end Gen
section Node
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r s : ℕ} {t₁ : Tr E r} {t₂ : Tr E s}
end Node
section Main
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r s : ℕ} {t₁ : Tr E r} {t₂ : Tr E s}
end Main
section Final
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r s : ℕ} {t₁ : Tr E r} {t₂ : Tr E s} {w : Pl E}
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
end Final
end GlobalTheory.CompanionTheory.NodeSep


