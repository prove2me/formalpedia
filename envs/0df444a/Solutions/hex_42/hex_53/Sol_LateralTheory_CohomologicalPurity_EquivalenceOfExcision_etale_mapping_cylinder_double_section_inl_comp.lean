-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.EquivalenceOfExcision.etale_mapping_cylinder_double_section_inl_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:44:13.846307+00:00
-- url     : https://prove2.me/submissions/4ff5d010-6582-4744-bfa4-bd71e9c49f7f

import Definitions.hex_98.hex_c8.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcLevelPf
import Definitions.hex_61.hex_94.Def_Development_EtaleCohomology_CohomologicalPurity_LeafEqvOfExcPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC AlgebraicGeometry CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.EquivalenceOfExcision
variable (R : Type) [CommRing R]
variable {P' P : Arrow Spc} (φ : P' ⟶ P)
open LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.EquivalenceOfExcision
theorem _root_.solution : dbl.inl (Jr φ) ≫ ss φ = 𝟙 _ := pushout.inl_desc _ _ _
end LateralTheory.CohomologicalPurity.EquivalenceOfExcision
