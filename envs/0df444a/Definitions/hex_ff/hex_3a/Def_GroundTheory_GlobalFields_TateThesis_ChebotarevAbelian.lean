-- Prove2me | Definitions.hex_ff.hex_3a.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevAbelian
-- name    : GroundTheory_GlobalFields_TateThesis_ChebotarevAbelian
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:18:33.593245+00:00
-- url     : https://prove2.me/theorems/ff3a4157-3ef0-5c66-9adf-f0e4b59d9cf9
-- title:
--   Chebotarev Abelian
-- statement:
--   Definitions and structural lemmas for Chebotarev Abelian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/ChebotarevAbelian.lean

import Mathlib
import Definitions.hex_8b.hex_33.Def_GroundTheory_GlobalFields_TateThesis_RayClassDensity
import Definitions.hex_5d.hex_d6.Def_GroundTheory_GlobalFields_GlobalReciprocity_General
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_99.hex_2c.Def_GroundTheory_GlobalFields_NormResidueSymbol_Surjective
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set GroundTheory.LocalField
open scoped WithZero
namespace GroundTheory.Global
open IdeleGroup SemiLocal ValuativeRel
noncomputable section
universe u
section Uniformizer
variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
end Uniformizer
section Ramified
variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
end Ramified
section Chebotarev
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative Gal(L/K)]
attribute [local instance] galCommGroup
end Chebotarev
section ChebotarevDensity
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative Gal(L/K)]
attribute [local instance] galCommGroup
end ChebotarevDensity
end
end GroundTheory.Global


