-- Prove2me | Definitions.hex_d4.hex_f6.Def_GroundTheory_AutomorphicForms_HermitianExistenceSymbol
-- name    : GroundTheory_AutomorphicForms_HermitianExistenceSymbol
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:18:10.03548+00:00
-- url     : https://prove2.me/theorems/d4f6f8e9-82c4-5dea-aea6-fa0c889e6163
-- title:
--   Hermitian Existence Symbol
-- statement:
--   Definitions and structural lemmas for Hermitian Existence Symbol, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianExistenceSymbol.lean

import Mathlib
import Definitions.hex_5d.hex_76.Def_GroundTheory_AutomorphicForms_HermitianExistence
import Definitions.hex_5d.hex_d6.Def_GroundTheory_GlobalFields_GlobalReciprocity_General
import Definitions.hex_7a.hex_0d.Def_GroundTheory_GlobalFields_IdeleGroups_LocalConditionIndex
import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_dd.hex_9e.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Infinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.Automorphic
open Module Matrix TensorProduct NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup
open GroundTheory.Global.SemiLocal
open scoped NumberField.LiesOver
section Disc
variable {F A : Type*} [Field F] [CommRing A] [Algebra F A] [Algebra.IsQuadraticExtension F A]
variable {W : Type*} [AddCommGroup W] [Module A W] {ι : Type*} [Fintype ι] [DecidableEq ι]
open Classical in

def HermitianForm.discUnit (h : HermitianForm F A W) (b : Basis ι A W) : Fˣ :=
  if hx : ∃ c : Fˣ, algebraMap F A c = (gram h.toSesq b).det then hx.choose else 1
end Disc
section LocalNorms
variable {K : Type*} [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]
variable [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]
end LocalNorms
section InfiniteLocalNorms
variable {K : Type*} [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]
variable [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]
end InfiniteLocalNorms
section Main
variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
  [Algebra.IsQuadraticExtension K E]
attribute [local instance] galCommGroup
end Main
end GroundTheory.Automorphic


