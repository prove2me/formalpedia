-- Prove2me | Definitions.hex_57.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceResidueMapUnitCharacter
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceResidueMapUnitCharacter
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T22:58:38.665499+00:00
-- url     : https://prove2.me/theorems/5710d0f1-334b-5873-8207-cf2d0f58b809
-- title:
--   Split Place Residue Map Unit Character
-- statement:
--   Definitions and structural lemmas for Split Place Residue Map Unit Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitPlaceResidueMapUnitCharacter.lean

import Mathlib
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_4d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdMaximalCompactReductionPropertiesStatement
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceDoubleCosetOperatorsCommuteSpherical
import Definitions.hex_33.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemGlintOfEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MtIn.UniMem
open ReciprocityTheory.Aut
end GlobalTheory.MtIn.UniMem
end


