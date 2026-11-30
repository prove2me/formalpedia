-- Prove2me | Definitions.hex_48.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DSWSigLamCoe
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DSWSigLamCoe
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-30T16:03:52.451728+00:00
-- url     : https://prove2.me/theorems/487eea54-7537-5c7b-9e59-e5d7a692069a
-- title:
--   DSWSig Lam Coe
-- statement:
--   Definitions and structural lemmas for DSWSig Lam Coe, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/DSWSigLamCoe.lean

import Definitions.hex_2a.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundJ
import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_c0.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_SumFlatMapMap
import Definitions.hex_43.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_ExistsNearSmooth
import Definitions.hex_65.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_KsetMulConj
import Definitions.hex_fd.hex_47.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_SigLamSmoothOfGenSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ}
section Gen
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end Gen
variable {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} {v₀ : T.V}
end ReciprocityTheory.ChartRestriction.DS.DecInf


