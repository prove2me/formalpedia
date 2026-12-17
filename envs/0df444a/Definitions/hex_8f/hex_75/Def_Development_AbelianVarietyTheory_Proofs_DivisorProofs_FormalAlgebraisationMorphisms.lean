-- Prove2me | Definitions.hex_8f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalAlgebraisationMorphisms
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalAlgebraisationMorphisms
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T13:38:50.729474+00:00
-- url     : https://prove2.me/theorems/8f75bf81-d9e4-5ec7-97da-1329c0d44f59
-- title:
--   Formal Algebraisation Morphisms
-- statement:
--   Definitions and structural lemmas for Formal Algebraisation Morphisms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalAlgebraisationMorphisms.lean

import Mathlib
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_a7.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseIdealIdeal
import Definitions.hex_76.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalAlgebraisationTowerStatement
import Definitions.hex_28.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrothendieckExistenceClosedSubschemesSeparatedStatement
import Definitions.hex_74.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MorphismEqOfEqOnThickeningsStatement
import Definitions.hex_99.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoOfProperIsIsoOnReductionsStatement
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_9a.hex_c3.Thm_GlobalTheory_Mean4O_TieArOn_thick

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.FormalAlg
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FormalAlgMorphisms
variable {R : Type} [CommRing R]
instance isClosedImmersion_thick (I : Ideal R) (e : ℕ) : IsClosedImmersion (thick R I e) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
end GlobalTheory.FormalAlgMorphisms


