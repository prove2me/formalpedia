-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.map_XiPolZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:35:05.291006+00:00
-- url     : https://prove2.me/submissions/d2539b38-8fa9-4395-92a6-2ba8973e0d58

import Definitions.hex_b9.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_StructureSheafH1BaseChange
import Definitions.hex_4c.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_StructureSheafH2BaseChange
import Theorems.hex_d3.hex_8b.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_map_mem_restrictSupport
import Theorems.hex_91.hex_de.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_map_int
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (ι : ℚ_[p] →+* KK O)
variable {ι}
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution {N r t b : ℕ} (hint : ∀ x : ℤ_[p], ∃ y : O, ι (x : ℚ_[p]) = algebraMap O (KK O) y)
    (g : MvPolynomial (Formalism.GM.M.BVar N r t) ℚ_[p]) (hg : g ∈ Formalism.GM.M.XiPolZ p N r t b) :
    map ι g ∈ XiPolZ O N r t b := by
  have hg' := Submodule.mem_inf.1 hg
  exact Submodule.mem_inf.2 ⟨map_mem_restrictSupport ι g hg'.1, map_int hint g hg'.2⟩
end Formalism.MainNotions.G.SymmetricFormBlocks
