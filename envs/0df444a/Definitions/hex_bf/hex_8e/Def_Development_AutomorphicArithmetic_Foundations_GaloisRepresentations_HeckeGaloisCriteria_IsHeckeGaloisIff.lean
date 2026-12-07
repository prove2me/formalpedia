-- Prove2me | Definitions.hex_bf.hex_8e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_IsHeckeGaloisIff
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_IsHeckeGaloisIff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T02:22:59.017674+00:00
-- url     : https://prove2.me/theorems/bf8e07ca-4ac8-531f-b17c-cd94d60724bc
-- title:
--   Is Hecke Galois Iff
-- statement:
--   Definitions and structural lemmas for Is Hecke Galois Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/IsHeckeGaloisIff.lean

import Definitions.hex_63.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_OptInEqSome
import Definitions.hex_d9.hex_56.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_LengthLeOfSpan
import Definitions.hex_9a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTypeLocus
import Definitions.hex_46.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOfMemCcAt
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.GalC
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory.HeightCounting Alg TensorProduct
variable {D : D7} {c : CutD D}
abbrev qc (c : CutD D) (i : (cut D c).nd.Loc) :
    FractionRing (D.nd.O i.1) ⊗[D.nd.O i.1] D.nd.Mt i.1 →ₗ[FractionRing (D.nd.O i.1)]
      FractionRing (D.nd.O i.1) ⊗[D.nd.O i.1] cutM (D.nd.T i.1) (D.nd.act i.1) (c.Xs i.1) :=
  qK (D.nd.T i.1) (D.nd.act i.1) (c.Xs i.1)
end UpperTheory.GalC


