-- Prove2me | Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:33:27.929508+00:00
-- url     : https://prove2.me/theorems/ca789831-43cc-5db2-9bf8-0292239e9f41
-- title:
--   Is Smooth Det Pair
-- statement:
--   Definitions and structural lemmas for Is Smooth Det Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSmoothDetPair.lean

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldFv
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_27.hex_05.Thm_GlobalTheory_Phase_GaussSum_twist
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
section General
variable {G V Y : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
def HomLeOne (ρ : Representation ℂ G V) (τ : Representation ℂ G Y) : Prop :=
  ∀ μ μ' : ρ.IntertwiningMap τ, μ.toLinearMap = 0 ∨ ∃ c : ℂ, μ'.toLinearMap = c • μ.toLinearMap
end General
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def leviTgt {m : ℕ} {P₁ : Type} [AddCommGroup P₁] [Module ℂ P₁] (σ₁ : Representation ℂ (GL (Fin m) k) P₁)
    (ξ₁ ξ₂ : kˣ →* ℂˣ) : Representation ℂ (Levi k fun i : Fin 3 => Fin (blk3 m i)) P₁ :=
  twist (σ₁.comp (Pi.evalMonoidHom (fun i : Fin 3 => GL (Fin (blk3 m i)) k) 1))
    (ξ₁.comp (Matrix.GeneralLinearGroup.det.comp (Pi.evalMonoidHom (fun i : Fin 3 => GL (Fin (blk3 m i)) k) 0)) *
      ξ₂.comp (Matrix.GeneralLinearGroup.det.comp (Pi.evalMonoidHom (fun i : Fin 3 => GL (Fin (blk3 m i)) k) 2)))
variable (k) in

def torusPt (m : ℕ) (t₁ t₂ : kˣ) : Levi k fun i : Fin 3 => Fin (blk3 m i) :=
  Pi.mulSingle (M := fun i : Fin 3 => GL (Fin (blk3 m i)) k) 0 (Matrix.GeneralLinearGroup.scalar (Fin (blk3 m 0)) t₁) *
    Pi.mulSingle (M := fun i : Fin 3 => GL (Fin (blk3 m i)) k) 2 (Matrix.GeneralLinearGroup.scalar (Fin (blk3 m 2)) t₂)
variable (k) in

def detPair (a a' : ℕ) (α₀ β₀ : kˣ →* ℂˣ) : Representation ℂ (Levi k (Two (Fin a) (Fin a'))) (ℂ ⊗[ℂ] ℂ) :=
  (extTensor (detRep (Fin a) α₀) (detRep (Fin a') β₀)).comp (leviTwo k (Fin a) (Fin a')).symm.toMonoidHom
variable (k) in

def cellChar (a a' : ℕ) (α₀ β₀ : kˣ →* ℂˣ) (b : Bool → Fin 3 → ℕ) (t₁ t₂ : kˣ) : ℂˣ :=
  ∏ r : Bool, ((cond r β₀ α₀ * absPow k ((1 - ((cond r a' a : ℕ) : ℂ)) / 2)) t₁) ^ b r 0 *
    ((cond r β₀ α₀ * absPow k ((((cond r a' a : ℕ) : ℂ) - 1) / 2)) t₂) ^ b r 2
variable (k) in

def cellMid (α₀ β₀ : kˣ →* ℂˣ) (b : Bool → Fin 3 → ℕ) :=
  prod₂ (detRep (Fin (b false 1)) (α₀ * absPow k ((((b false 0 : ℕ) : ℂ) - (b false 2 : ℕ)) / 2)))
    (detRep (Fin (b true 1)) (β₀ * absPow k ((((b true 0 : ℕ) : ℂ) - (b true 2 : ℕ)) / 2)))
end GlobalTheory.IndLineGL
namespace GlobalTheory.IndLineGL
open GlobalTheory.SmGL GlobalTheory.PRep
open scoped TensorProduct
section General
variable {G V V' Y : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup Y] [Module ℂ Y]
end General
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.IndLineGL


