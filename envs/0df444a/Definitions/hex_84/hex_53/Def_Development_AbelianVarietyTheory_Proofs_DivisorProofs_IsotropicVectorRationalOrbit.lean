-- Prove2me | Definitions.hex_84.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicVectorRationalOrbit
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicVectorRationalOrbit
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T21:11:44.77097+00:00
-- url     : https://prove2.me/theorems/845315ba-c73e-5a3e-841e-07cf2f7873ba
-- title:
--   Isotropic Vector Rational Orbit
-- statement:
--   Definitions and structural lemmas for Isotropic Vector Rational Orbit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicVectorRationalOrbit.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_45.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsReflection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.IsotropicWitt
open Formalism.UG GlobalTheory.WittTransitivity
section Field
variable {A : Type} [Field A] [CharZero A] (c : A →+* A) {M : ℕ} (K : Matrix (Fin M) (Fin M) A)
end Field
end GlobalTheory.IsotropicWitt
namespace GlobalTheory.IsotropicWitt
open Formalism.UG
end GlobalTheory.IsotropicWitt


