-- Prove2me | Definitions.hex_4d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldFv
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldFv
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T22:33:58.58563+00:00
-- url     : https://prove2.me/theorems/4de1d2d8-531b-5008-9b8e-eecc3980c4ae
-- title:
--   Loc Field Fv
-- statement:
--   Definitions and structural lemmas for Loc Field Fv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocFieldFv.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11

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
open NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
scoped instance vrelFv {F : Type} [Field F] [NumberField F] (v : Pl F) : ValuativeRel (Fv F v) := GlobalTheory.LocalData.complRel v
scoped instance locFieldFv {F : Type} [Field F] [NumberField F] (v : Pl F) : IsNonarchimedeanLocalField (Fv F v) :=
  GlobalTheory.LocalData.isLocalField v
abbrev blk3 (m : ℕ) : Fin 3 → ℕ := ![1, m, 1]
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
structure IsGLIndMap {n m : ℕ} (e : (Σ i : Fin 3, Fin (blk3 m i)) ≃ Fin n) {P P₁ : Type} [AddCommGroup P]
    [Module ℂ P] [AddCommGroup P₁] [Module ℂ P₁] (π : Representation ℂ (GL (Fin n) k) P)
    (σ₁ : Representation ℂ (GL (Fin m) k) P₁) (ξ₁ ξ₂ : kˣ →* ℂˣ) (A : P →ₗ[ℂ] (GL (Fin n) k → P₁)) : Prop where
  right : ∀ g x h, A (π g x) h = A x (h * g)
  unip : ∀ u ∈ unipRad k e, ∀ x h, A x (u * h) = A x h
  levi : ∀ (l : Levi k (fun i : Fin 3 => Fin (blk3 m i))) x h, A x (leviEmb k e l * h) =
    ((ξ₁ (Matrix.GeneralLinearGroup.det (l 0)) * ξ₂ (Matrix.GeneralLinearGroup.det (l 2)) : ℂˣ) : ℂ) • σ₁ (l 1) (A x h)
end GlobalTheory.IndLineGL


