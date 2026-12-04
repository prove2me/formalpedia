-- Prove2me | Definitions.hex_cd.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCSDOfIsEtaT
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCSDOfIsEtaT
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T00:11:56.306911+00:00
-- url     : https://prove2.me/theorems/cda752ad-f9bd-54ed-9b03-1f17e4c3f585
-- title:
--   Is CSDOf Is Eta T
-- statement:
--   Definitions and structural lemmas for Is CSDOf Is Eta T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCSDOfIsEtaT.lean

import Definitions.hex_30.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAttachedHodge
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial Formalism.L2.Host GlobalTheory.Pst GlobalTheory.GalOfCusp GlobalTheory.TripleLocal GlobalTheory.TypeLeaf
namespace GlobalTheory.EtaSelfDual
end GlobalTheory.EtaSelfDual


