-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.latS_dual_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:01:41.968388+00:00
-- url     : https://prove2.me/submissions/6d6d9ef0-9696-41e6-be07-a861b2f14a7c

import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_f0.hex_50.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SelfDualPI
import Definitions.hex_c0.hex_2e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IntSplitOf
import Definitions.hex_25.hex_c3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocIdFr
import Definitions.hex_81.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_LatSOfLocBasis
import Theorems.hex_a5.hex_a6.Thm_Formalism_L2_G_RelativeIndexFlags_pair_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable (v : HeightOneSpectrum (𝓞 F))
variable (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
variable {σ J}
namespace Formalism.L2.G.RelativeIndexFlags
theorem _root_.solution {Lc Ld : Submodule (𝓞 E) (Fin n → E)} (hLd : (Ld : Set (Fin n → E)) = dualSet (σ : E →+* E) J Lc)
    (hle : Lc ≤ Ld) (hsd : SelfDualAt σ J v Lc) :
    latS (F := F) (v.adicCompletion F) (intV E v) Ld = latS (F := F) (v.adicCompletion F) (intV E v) Lc := by
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro _ ⟨y, hy, rfl⟩
    exact (hsd _).2 fun z hz => pair_int v σ J Lc y (hLd ▸ hy) z hz
  · exact Submodule.span_mono (Set.image_mono hle)
end Formalism.L2.G.RelativeIndexFlags
