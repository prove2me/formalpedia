-- Prove2me | Definitions.hex_79.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MapSingleAtEmb
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MapSingleAtEmb
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T10:40:42.64684+00:00
-- url     : https://prove2.me/theorems/798f629b-b16d-50c4-9495-2fc71f63b98c
-- title:
--   Map Single At Emb
-- statement:
--   Definitions and structural lemmas for Map Single At Emb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MapSingleAtEmb.lean

import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_39.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousChiDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.OneRep
noncomputable section
namespace GlobalTheory.OneRep
variable {E : Type} [Field E] [NumberField E] [NumberField.IsTotallyComplex E] {a : ℕ}
end GlobalTheory.OneRep
end


