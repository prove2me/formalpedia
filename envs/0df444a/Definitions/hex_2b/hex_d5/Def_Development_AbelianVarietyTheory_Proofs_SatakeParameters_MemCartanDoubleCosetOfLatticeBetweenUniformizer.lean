-- Prove2me | Definitions.hex_2b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemCartanDoubleCosetOfLatticeBetweenUniformizer
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemCartanDoubleCosetOfLatticeBetweenUniformizer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T19:27:23.161375+00:00
-- url     : https://prove2.me/theorems/2bd580f1-fd59-5966-9d44-221988d5f4ac
-- title:
--   Mem Cartan Double Coset Of Lattice Between Uniformizer
-- statement:
--   Definitions and structural lemmas for Mem Cartan Double Coset Of Lattice Between Uniformizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemCartanDoubleCosetOfLatticeBetweenUniformizer.lean

import Mathlib
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_bc.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GlMapStandardLatticeEqIffMemGLintAdicStatement
import Definitions.hex_ea.hex_88.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GlMapDiagUniformizerElementarySublatticeStatement
import Definitions.hex_2f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsMore
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.LatHecke Formalism.UG
namespace GlobalTheory.ElemCartan
section Dvr
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] {r : ℕ}
end Dvr
section Adic
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))
end Adic
end GlobalTheory.ElemCartan


