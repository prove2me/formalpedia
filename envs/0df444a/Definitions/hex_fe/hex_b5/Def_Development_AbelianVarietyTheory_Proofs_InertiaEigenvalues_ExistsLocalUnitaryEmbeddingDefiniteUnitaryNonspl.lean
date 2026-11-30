-- Prove2me | Definitions.hex_fe.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLocalUnitaryEmbeddingDefiniteUnitaryNonspl
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLocalUnitaryEmbeddingDefiniteUnitaryNonspl
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:17:00.986682+00:00
-- url     : https://prove2.me/theorems/feb54da8-b09d-5426-87c1-cbce78d30b13
-- title:
--   Exists Local Unitary Embedding Definite Unitary Nonspl
-- statement:
--   Definitions and structural lemmas for Exists Local Unitary Embedding Definite Unitary Nonspl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLocalUnitaryEmbeddingDefiniteUnitaryNonspl.lean

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_b1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSatAtConstOne
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.UG
namespace GlobalTheory.UnitaryBC.NonSplit
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E]
end GlobalTheory.UnitaryBC.NonSplit
end


