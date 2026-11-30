-- Prove2me | Definitions.hex_eb.hex_68.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_EtaleStalkCohomologyStrictHenselianContinuity
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_EtaleStalkCohomologyStrictHenselianContinuity
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T21:29:58.871376+00:00
-- url     : https://prove2.me/theorems/eb688ef1-4776-54a3-9ae7-7e1e87888129
-- title:
--   Etale Stalk Cohomology Strict Henselian Continuity
-- statement:
--   Definitions and structural lemmas for Etale Stalk Cohomology Strict Henselian Continuity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/EtaleStalkCohomologyStrictHenselianContinuity.lean

import Mathlib
import Definitions.hex_5b.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanBStalkPf
import Definitions.hex_e0.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeSeqExact
import Definitions.hex_bb.hex_6e.Def_Development_EtaleCohomology_EtaleSheaves_GlueRelPfNat
import Definitions.hex_55.hex_17.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsClosedFiberColimitPresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafVanBPf LateralTheory.E.LeafVanBStalkPf
namespace UpperTheory.Cb.etale_stalk_cohomology_strictHenselian_continuity.SlopeTestRemainingChoices
section DiagramChase₂
variable (R : Type) [CommRing R]
abbrev bd {Z E : Spc} (f : Z ⟶ E) (F : Shv R) (n : ℤ) : H R Z F n →+ Hrel R f F (n + 1) :=
  HK.pre R (mappingCone.fst ((chains R).map f)) F n (n + 1) (add_comm 1 n)
end DiagramChase₂
section Transport
end Transport
end UpperTheory.Cb.etale_stalk_cohomology_strictHenselian_continuity.SlopeTestRemainingChoices


