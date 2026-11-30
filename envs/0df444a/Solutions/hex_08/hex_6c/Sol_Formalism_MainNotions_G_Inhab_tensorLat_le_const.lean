-- Prove2me | solution 1 for Formalism.MainNotions.G.Inhab.tensorLat_le_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:30:13.656622+00:00
-- url     : https://prove2.me/submissions/0f944985-353b-4b73-acf6-4528967cd8ae

import Definitions.hex_5a.hex_c0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLP
import Definitions.hex_8d.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataRank
import Theorems.hex_46.hex_95.Thm_Formalism_MainNotions_G_Inhab_mem_span_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable (R K : Type) [CommRing R] [Field K] [Algebra R K]
namespace Formalism.MainNotions.G.Inhab
theorem _root_.solution {S : Type} [Fintype S] {k n : ℕ} (M : S → Submodule R (MvPolynomial (Fin k × Fin n) K))
    (h : ∀ s, M s ≤ Submodule.span R {1}) : tensorLat R K M ≤ Submodule.span R {1} := by
  unfold tensorLat
  rw [Submodule.span_le]
  rintro _ ⟨F, hF, rfl⟩
  choose a ha using fun s => (mem_span_one R K _).1 (h s (hF s))
  refine (mem_span_one R K _).2 ⟨∏ s, a s, ?_⟩
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [ha s, blockEmb, rename_C]
end Formalism.MainNotions.G.Inhab
