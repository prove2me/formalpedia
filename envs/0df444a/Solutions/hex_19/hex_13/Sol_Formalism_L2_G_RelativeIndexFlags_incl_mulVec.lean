-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.incl_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:05:24.17365+00:00
-- url     : https://prove2.me/submissions/8f02a7c8-1480-41f6-874a-12104026cd52

import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_f0.hex_50.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SelfDualPI
import Definitions.hex_c0.hex_2e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IntSplitOf
import Definitions.hex_25.hex_c3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocIdFr
import Definitions.hex_81.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_LatSOfLocBasis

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
namespace Formalism.L2.G.RelativeIndexFlags
theorem _root_.solution (M : Matrix (Fin n) (Fin n) E) (y : Fin n → E) :
    M.map (inclE (F := F) (v.adicCompletion F)) *ᵥ (fun i => inclE (F := F) (v.adicCompletion F) (y i)) =
      fun i => inclE (F := F) (v.adicCompletion F) ((M *ᵥ y) i) := by
  funext i
  exact (RingHom.map_mulVec _ _ _ _).symm
end Formalism.L2.G.RelativeIndexFlags
