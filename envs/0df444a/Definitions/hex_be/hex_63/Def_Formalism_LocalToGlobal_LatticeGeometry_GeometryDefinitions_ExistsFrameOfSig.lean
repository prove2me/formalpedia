-- Prove2me | Definitions.hex_be.hex_63.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_ExistsFrameOfSig
-- name    : Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_ExistsFrameOfSig
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T04:15:07.916054+00:00
-- url     : https://prove2.me/theorems/be63d3e0-0f81-5752-8f6c-0ef8158ac566
-- title:
--   Exists Frame Of Sig
-- statement:
--   Definitions and structural lemmas for Exists Frame Of Sig, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeometryDefinitions/ExistsFrameOfSig.lean

import Definitions.hex_14.hex_af.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_GlobLatUnimod
import Definitions.hex_37.hex_81.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_SingleFacts
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Matrix NumberField IsDedekindDomain Formalism.UG Formalism.BasicNotions Formalism.HN
open scoped TensorProduct
namespace Formalism.L2.Geo.Def.G1
section Frames
end Frames
section Space
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
open Formalism.L2.Herm
end Space
section Twist
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end Twist
end Formalism.L2.Geo.Def.G1


