-- Prove2me | Definitions.hex_65.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalWhittakerTorusHeckeRecursion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalWhittakerTorusHeckeRecursion
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T16:47:37.980324+00:00
-- url     : https://prove2.me/theorems/656de472-2388-5d7f-b606-57286ab39dfd
-- title:
--   Spherical Whittaker Torus Hecke Recursion
-- statement:
--   Definitions and structural lemmas for Spherical Whittaker Torus Hecke Recursion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalWhittakerTorusHeckeRecursion.lean

import Mathlib
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_a6.hex_f9.Def_GroundTheory_AutomorphicForms_MacdonaldHecke
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_ac.hex_c1.Def_GroundTheory_GlobalFields_CompletionAtPlace_Inertia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.UG GlobalTheory.PRep GlobalTheory.LFun
open scoped Classical
noncomputable section
namespace GlobalTheory.WhittakerRecursion
open GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
open scoped ValuativeRel
section Local
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
end Local
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {n : ℕ}
end GlobalTheory.WhittakerRecursion


