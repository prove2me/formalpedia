-- Prove2me | Definitions.hex_ca.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateLocalEpsilonFactorMulTameChar
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateLocalEpsilonFactorMulTameChar
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T09:18:41.713407+00:00
-- url     : https://prove2.me/theorems/cac686af-03f6-53cb-b107-c1cbeb50443a
-- title:
--   Tate Local Epsilon Factor Mul Tame Char
-- statement:
--   Definitions and structural lemmas for Tate Local Epsilon Factor Mul Tame Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateLocalEpsilonFactorMulTameChar.lean

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TupleConstantsNeZero
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HeckeEps
open Formalism.L2.Host (unif atFin unif_spec IsUnitAt)
namespace GlobalTheory.TameTwist
end GlobalTheory.TameTwist
namespace GlobalTheory.TameTwist
variable {E : Type} [Field E] [NumberField E]
open Classical in

def twInv (ξ : HChar E) (w : HeightOneSpectrum (𝓞 E)) (y : E) : ℂ :=
  if h : y = 0 then 0 else (((ξ.locK w (Units.mk0 y h))⁻¹ : ℂˣ) : ℂ)
end GlobalTheory.TameTwist
namespace GlobalTheory.TameTwist
variable {E : Type} [Field E] [NumberField E]
end GlobalTheory.TameTwist
namespace GlobalTheory.TameTwist
variable {E : Type} [Field E] [NumberField E]
end GlobalTheory.TameTwist
namespace GlobalTheory.TameTwist
end GlobalTheory.TameTwist


