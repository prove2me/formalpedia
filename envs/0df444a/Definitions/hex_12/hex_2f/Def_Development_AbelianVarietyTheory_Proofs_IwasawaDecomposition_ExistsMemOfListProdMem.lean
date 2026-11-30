-- Prove2me | Definitions.hex_12.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemOfListProdMem
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemOfListProdMem
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T08:42:43.36747+00:00
-- url     : https://prove2.me/theorems/122f06b8-1c25-446c-8048-3c382aad4e88
-- title:
--   Exists Mem Of List Prod Mem
-- statement:
--   Definitions and structural lemmas for Exists Mem Of List Prod Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMemOfListProdMem.lean

import Mathlib
import Definitions.hex_bc.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_GramCEqTranspose
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmulMemSpanIntegers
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
namespace GlobalTheory.SupPowNorm
open Formalism.IndefR.Arith
section Clear
variable {Ks : Type} [Field Ks] [NumberField Ks] {WL : Type} [AddCommGroup WL] [Module Ks WL] [Module (𝓞 Ks) WL]
  [IsScalarTower (𝓞 Ks) Ks WL]
end Clear
section Forms
variable {LL Ks : Type} [Field LL] [NumberField LL] [Field Ks] [NumberField Ks] [Algebra Ks LL]
  {WL : Type} [AddCommGroup WL] [Module LL WL] [Module Ks WL] [IsScalarTower Ks LL WL]
  [Module (𝓞 Ks) WL] [IsScalarTower (𝓞 Ks) Ks WL]
  {W : (LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
  {G : Type} [Group G] (A : FormsL LL Ks WL W G)
end Forms
section Span
variable {LL Ks : Type} [Field LL] [NumberField LL] [Field Ks] [NumberField Ks] [Algebra Ks LL]
  {WL : Type} [AddCommGroup WL] [Module LL WL] [Module Ks WL] [IsScalarTower Ks LL WL]
  [Module (𝓞 Ks) WL] [IsScalarTower (𝓞 Ks) Ks WL] [Module (𝓞 LL) WL] [IsScalarTower (𝓞 LL) LL WL]
  {W : (LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
  {G : Type} [Group G] (A : FormsL LL Ks WL W G)
end Span
section Prime
variable {E : Type} [Field E] [NumberField E]
end Prime
end GlobalTheory.SupPowNorm


