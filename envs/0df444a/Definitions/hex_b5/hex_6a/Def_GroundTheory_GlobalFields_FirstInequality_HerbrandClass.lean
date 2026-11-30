-- Prove2me | Definitions.hex_b5.hex_6a.Def_GroundTheory_GlobalFields_FirstInequality_HerbrandClass
-- name    : GroundTheory_GlobalFields_FirstInequality_HerbrandClass
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:52:08.96784+00:00
-- url     : https://prove2.me/theorems/b56a2f6f-44b7-5f34-b099-728187b28beb
-- title:
--   Herbrand Class
-- statement:
--   Definitions and structural lemmas for Herbrand Class, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/FirstInequality/HerbrandClass.lean

import Mathlib
import Definitions.hex_98.hex_d6.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleHerbrand
import Definitions.hex_8a.hex_43.Def_GroundTheory_GlobalFields_HerbrandQuotients_SUnits
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_40.hex_38.Def_GroundTheory_GlobalFields_CompletionAtPlace_Degree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum GroundTheory.GroupCoh Module
open scoped NumberField.LiesOver
open SemiLocal (PlacesOver)
noncomputable section
section Equivariant
variable {G A B : Type*} [Group G] [AddCommGroup A] [AddCommGroup B]
end Equivariant
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
namespace IdeleGroup
end IdeleGroup
namespace IdeleGroup
variable [IsGalois K L]
end IdeleGroup
end
end GroundTheory.Global


