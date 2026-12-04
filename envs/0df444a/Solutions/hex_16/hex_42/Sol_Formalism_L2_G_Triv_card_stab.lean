-- Prove2me | solution 1 for Formalism.L2.G.Triv.card_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:20:05.422626+00:00
-- url     : https://prove2.me/submissions/568d58ff-586f-460c-93ad-3377c1ed3c91

import Definitions.hex_3c.hex_4d.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsStab
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_ed.hex_ce.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GenCoprime
import Definitions.hex_0c.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteClassSetOfFiniteIndex
import Definitions.hex_ea.hex_09.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_GramDetIsUnit
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Theorems.hex_22.hex_84.Thm_Formalism_L2_G_Triv_trivStabU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Triv
open Formalism.L2.G.Cmp
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
namespace Formalism.L2.G.Triv
theorem _root_.solution (L : ColLevel R F E sp gp C A clsLat) (hp : ∀ i, (gp i).Prime) (hne : gp 0 ≠ gp 1) (c : C.cls 0) :
    Nat.card (C.stab 0 c) = 1 := by
  rw [Nat.card_congr (stabRec (L := L) c)]
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨1, ?_⟩⟩⟩
  · exact (trivStabU L hp hne _ _ a.2).trans (trivStabU L hp hne _ _ b.2).symm
  · rw [map_one, mul_one, inv_mul_cancel]
    exact one_mem _
end Formalism.L2.G.Triv
