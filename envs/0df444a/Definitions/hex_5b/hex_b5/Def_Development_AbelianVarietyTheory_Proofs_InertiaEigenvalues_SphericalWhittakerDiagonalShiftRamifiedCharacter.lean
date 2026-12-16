-- Prove2me | Definitions.hex_5b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SphericalWhittakerDiagonalShiftRamifiedCharacter
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SphericalWhittakerDiagonalShiftRamifiedCharacter
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:51:55.561148+00:00
-- url     : https://prove2.me/theorems/5bb57d0a-86a9-54ae-9ab1-87e56a412197
-- title:
--   Spherical Whittaker Diagonal Shift Ramified Character
-- statement:
--   Definitions and structural lemmas for Spherical Whittaker Diagonal Shift Ramified Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SphericalWhittakerDiagonalShiftRamifiedCharacter.lean

import Mathlib
import Definitions.hex_1a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CondExpEqZeroOfNotMem
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_62.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhitMulLocGLDiagPowOfFixed
import Definitions.hex_f2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerEqZeroOfNotAntitoneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun
namespace GlobalTheory.JSW.ShiftWhit
open GlobalTheory.IwaCell
variable {k : Type} [Field k] {n : ℕ}
end GlobalTheory.JSW.ShiftWhit
namespace GlobalTheory.JSW.ShiftWhit
open GlobalTheory.IwaCell GlobalTheory.JSW GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.MultiplicityOne GlobalTheory.PRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
def psiScaled (w : HeightOneSpectrum (𝓞 E)) (c : w.adicCompletion E) : AddChar (w.adicCompletion E) ℂ :=
  (psiLocChar w).compAddMonoidHom (AddMonoidHom.mulLeft c)
end GlobalTheory.JSW.ShiftWhit
namespace GlobalTheory.JSW
end GlobalTheory.JSW


