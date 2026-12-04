-- Prove2me | Definitions.hex_2f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisEqEmbeddingsOCModPrime
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisEqEmbeddingsOCModPrime
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T07:08:01.945312+00:00
-- url     : https://prove2.me/theorems/2f3c95a8-4343-5261-9eda-b5f09484ba24
-- title:
--   Exists Galois Eq Embeddings OCMod Prime
-- statement:
--   Definitions and structural lemmas for Exists Galois Eq Embeddings OCMod Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaloisEqEmbeddingsOCModPrime.lean

import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
namespace GlobalTheory.EmbTwo
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.EmbTwo


