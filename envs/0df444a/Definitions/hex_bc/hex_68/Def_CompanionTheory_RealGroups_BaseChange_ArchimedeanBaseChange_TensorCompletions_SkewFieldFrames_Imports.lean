-- Prove2me | Definitions.hex_bc.hex_68.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_Imports
-- name    : CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_Imports
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T11:39:05.584588+00:00
-- url     : https://prove2.me/theorems/bc68a767-9536-5fc6-a10c-e73557a89a7c
-- title:
--   Imports
-- statement:
--   Definitions and structural lemmas for Imports, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/BaseChange/ArchimedeanBaseChange/TensorCompletions/SkewFieldFrames/Imports.lean

import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_QuadraticClassFieldTheory
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
namespace CompanionTheory.Rg.BcB.G3
structure IsFrame {k : Type} [Field k] {n : ℕ} (c : k →+* k) (δ : GL (Fin n) k) (s : k) {B : Type} [CommRing B] (d : B)
    (ρ : B →+* Matrix (Fin n) (Fin n) k) : Prop where
  inj : Function.Injective ρ
  sq : ρ d = (s ^ 2) • (1 : Matrix (Fin n) (Fin n) k)
  adj : ∀ a, ρ a * (δ.val * GlobalTheory.Tw.Phi n k) = δ.val * GlobalTheory.Tw.Phi n k * ((ρ a).map c)ᵀ
  comm : ∀ a, ρ a * (δ * thetaGL n c δ).val = (δ * thetaGL n c δ).val * ρ a
  span : ∀ x : Matrix (Fin n) (Fin n) k, x * (δ * thetaGL n c δ).val = (δ * thetaGL n c δ).val * x →
    ∃ a b, x = ρ a + s • ρ b
def pt {k : Type} [Field k] {n : ℕ} (δ : GL (Fin n) k) {B : Type} [CommRing B] (ρ : B →+* Matrix (Fin n) (Fin n) k)
    (t : Bˣ) : GL (Fin n) k := Units.map ρ.toMonoidHom t * δ
end CompanionTheory.Rg.BcB.G3
end


