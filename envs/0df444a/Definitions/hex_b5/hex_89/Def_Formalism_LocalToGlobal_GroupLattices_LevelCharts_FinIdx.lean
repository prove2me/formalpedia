-- Prove2me | Definitions.hex_b5.hex_89.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FinIdx
-- name    : Formalism_LocalToGlobal_GroupLattices_LevelCharts_FinIdx
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T21:14:24.929793+00:00
-- url     : https://prove2.me/theorems/b5890585-5f8d-5b95-a57f-b6b78a43e7ab
-- title:
--   Fin Idx
-- statement:
--   Definitions and structural lemmas for Fin Idx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/FinIdx.lean

import Definitions.hex_00.hex_1c.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_LevFinIdxPI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
namespace Formalism.L2.G
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
def LocIdxFin {hc : CMData F E} {S : HSpace E} {gp : Fin 2 → ℕ} {T f : ℕ} {Q : Finset (HeightOneSpectrum (𝓞 F))}
    (X : Formalism.L2.Herm.StepLevelQ hc S gp T f Q) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 F), ((gp 0 : 𝓞 F) ∈ v.asIdeal ∨ (gp 1 : 𝓞 F) ∈ v.asIdeal ∨ (T : 𝓞 F) ∈ v.asIdeal ∨ v ∈ Q) →
    (X.Uloc v).relIndex (levelVL hc.sig S.gram v X.Lb) ≠ 0
end Formalism.L2.G


