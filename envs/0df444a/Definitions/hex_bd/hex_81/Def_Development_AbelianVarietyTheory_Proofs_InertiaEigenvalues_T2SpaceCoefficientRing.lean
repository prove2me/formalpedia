-- Prove2me | Definitions.hex_bd.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceCoefficientRing
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceCoefficientRing
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T06:50:30.294768+00:00
-- url     : https://prove2.me/theorems/bd8149ba-d5d4-55f4-b8cf-e43706427dfe
-- title:
--   T2 Space Coefficient Ring
-- statement:
--   Definitions and structural lemmas for T2 Space Coefficient Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/T2SpaceCoefficientRing.lean

import Mathlib
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
import Definitions.hex_bc.hex_f6.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RepresentationOverSumChar
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_e6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyLinearEquivOfCharpolyEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ComplementCompare
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions.N ReciprocityTheory.Gal
open GlobalTheory.IndefiniteRowSideFullHecke
section General
variable {k Γ : Type} [Field k] [Group Γ]
variable {O : Type} [CommRing O] [IsDomain O]
end General
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)
end GlobalTheory.ComplementCompare
end


