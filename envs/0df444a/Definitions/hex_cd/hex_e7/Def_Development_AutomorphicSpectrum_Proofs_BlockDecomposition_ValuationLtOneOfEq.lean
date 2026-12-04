-- Prove2me | Definitions.hex_cd.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfEq
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfEq
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T15:14:27.075824+00:00
-- url     : https://prove2.me/theorems/cde71ab6-5f2b-5516-9a0c-2de30b7f1388
-- title:
--   Valuation Lt One Of Eq
-- statement:
--   Definitions and structural lemmas for Valuation Lt One Of Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationLtOneOfEq.lean

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_2a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasPeriods
import Definitions.hex_33.hex_82.Def_GroundTheory_PAdicHodge_LocalBridge
import Definitions.hex_72.hex_f2.Def_GroundTheory_PAdicHodge_FieldOfNormsCyclBase
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_c1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemFiniteExtPadicRingOfIntegersIffNormLeOne
import Theorems.hex_78.hex_4e.Thm_GlobalTheory_IntNormFinExt_mem_OL_iff_norm_le_one
import Theorems.hex_2c.hex_7f.Thm_GroundTheory_PAdicHodge_integer_eq_normInteger

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup GroundTheory.PAdicHodge
open scoped GroundTheory.PAdicHodge.CyclNorms
set_option maxSynthPendingDepth 1
namespace GlobalTheory.CompanionTheory.LTHodge.CharEx
section Abstract
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω]
  [Algebra K Ω] [ValuativeExtension K Ω]
variable {π : 𝒪[K]}
section AlgClosed
variable [IsAlgClosed Ω]
end AlgClosed
variable [TopologicalSpace Ω] [IsValuativeTopology Ω] [Algebra.IsAlgebraic K Ω]
variable [IsSepClosed Ω] {f : PowerSeries 𝒪[K]} (hπ : Irreducible π) (hf : IsLubinTateSeries π f)
def unitChar : (Ω ≃ₐ[K] Ω) →* 𝒪[K]ˣ :=
  ((lubinTateLimitGalEquiv (Ω := Ω) hπ hf).symm.toMulEquiv : _ →* _).comp
    (AlgEquiv.restrictNormalHom (lubinTateLimit Ω hπ))
end Abstract
section Concrete
variable {l : ℕ} [Fact l.Prime]
local instance finDim (K : FinExt l) : FiniteDimensional ℚ_[l] ↥K.1 := K.2
local instance valExt (K : FinExt l) : ValuativeExtension ↥K.1 (Om l) :=
  ⟨fun a b => by rw [CyclNorms.vle_iff_norm_le, subfield_vle_iff_norm_le]; rfl⟩
theorem mem_integer_iff (K : FinExt l) (x : ↥K.1) : x ∈ 𝒪[↥K.1] ↔ ‖(x : Om l)‖ ≤ 1 := by
  rw [integer_eq_normInteger K.1, mem_normInteger]
  rfl
def intEquiv (K : FinExt l) : ↥(OL K) ≃+* 𝒪[↥K.1] where
  toFun x := ⟨x.1, (mem_integer_iff K _).mpr ((GlobalTheory.IntNormFinExt.mem_OL_iff_norm_le_one l K _).mp x.2)⟩
  invFun y := ⟨y.1, (GlobalTheory.IntNormFinExt.mem_OL_iff_norm_le_one l K _).mpr ((mem_integer_iff K _).mp y.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
def gal (K : FinExt l) : ↥(GK K) →* (Om l ≃ₐ[↥K.1] Om l) :=
  (IntermediateField.fixingSubgroupEquiv K.1).toMonoidHom
end Concrete
end GlobalTheory.CompanionTheory.LTHodge.CharEx


