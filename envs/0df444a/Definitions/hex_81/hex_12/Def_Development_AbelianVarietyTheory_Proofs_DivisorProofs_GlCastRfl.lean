-- Prove2me | Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T02:37:54.331975+00:00
-- url     : https://prove2.me/theorems/81122573-95a8-565a-b784-079e3a40e0cd
-- title:
--   Gl Cast Rfl
-- statement:
--   Definitions and structural lemmas for Gl Cast Rfl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlCastRfl.lean

import Mathlib
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndLineGL
open GlobalTheory.SmGL GlobalTheory.PRep
open scoped TensorProduct
variable (k : Type) [Field k]
def glCast {n m : ℕ} (h : n = m) : GL (Fin n) k →* GL (Fin m) k :=
  Units.map (Matrix.reindexAlgEquiv k k (finCongr h)).toMonoidHom
def midIncl (m : ℕ) : GL (Fin m) k →* Levi k (fun i : Fin 3 => Fin (blk3 m i)) :=
  MonoidHom.mulSingle (fun i : Fin 3 => GL (Fin (blk3 m i)) k) 1
variable {k}
def colRep {α β : Type} [Fintype α] [Fintype β] [LinearOrder β] [DecidableEq β]
    {mr : α → Type} [∀ i, Fintype (mr i)] [∀ i, DecidableEq (mr i)]
    {c : α → β → Type} [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)]
    {W : Type} [AddCommGroup W] [Module ℂ W] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (f : ∀ i, (Σ j, c i j) ≃ mr i) (ρ : Representation ℂ (Levi k mr) W) (j : β) :
    Representation ℂ (Levi k fun i => c i j) (Jacquet ρ (relUnip k f)) :=
  ((relJac f ρ).comp (swapBlocks k c)).comp
    (MonoidHom.mulSingle (fun j => Levi k fun i => c i j) j)
end GlobalTheory.IndLineGL


