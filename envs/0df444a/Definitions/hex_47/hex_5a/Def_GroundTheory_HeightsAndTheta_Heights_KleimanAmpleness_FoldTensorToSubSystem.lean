-- Prove2me | Definitions.hex_47.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_FoldTensorToSubSystem
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_FoldTensorToSubSystem
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T00:31:40.408668+00:00
-- url     : https://prove2.me/theorems/475a1d88-b097-5788-8e20-d57a3566a9ff
-- title:
--   Fold Tensor To Sub System
-- statement:
--   Definitions and structural lemmas for Fold Tensor To Sub System, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/FoldTensorToSubSystem.lean

import Mathlib
import Definitions.hex_65.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastMore
import Definitions.hex_49.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastFurther
import Definitions.hex_7e.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ZpowMemSubringOfInvMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver)
noncomputable section
section Fold
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
def foldTensor {n : ℕ} (L : Fin n → Kleiman.LineBundle S x) (l : List (Fin n)) (Q : Kleiman.LineBundle S x) :
    Kleiman.LineBundle S x :=
  l.foldl (fun P i => P.tensor (L i)) Q
end Fold
end
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


