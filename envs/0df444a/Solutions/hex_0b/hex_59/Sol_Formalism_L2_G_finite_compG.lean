-- Prove2me | solution 1 for Formalism.L2.G.finite_compG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:35:54.654983+00:00
-- url     : https://prove2.me/submissions/89a63be4-5650-4aee-8742-08d50ab61db2

import Definitions.hex_c9.hex_ee.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_IdemMulCompl
import Definitions.hex_83.hex_ad.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_FiniteClassSetOfLe
import Definitions.hex_80.hex_f9.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteCompG
import Theorems.hex_77.hex_04.Thm_Formalism_L2_G_le_awayG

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
open Formalism Formalism.L2 Formalism.L2.G
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
  (σE : E →ₐ[F] E) (J : Matrix (Fin N) (Fin N) E)
  (Uloc : ∀ v : HeightOneSpectrum (𝓞 F), Subgroup (GL (Fin N) (E ⊗[F] v.adicCompletion F)))
namespace Formalism.L2.G
theorem _root_.solution (p : ℕ) (U : Subgroup (GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)))
    (hU : ∀ x, x ∈ U → x ∈ UPts σE J (FiniteAdeleRing (𝓞 F) F) ∧ ∀ v, bc (prV (E := E) v) x ∈ Uloc v)
    (hfin : Finite (ClassSet ((ratPts σE J (FiniteAdeleRing (𝓞 F) F)).subgroupOf (UPts σE J (FiniteAdeleRing (𝓞 F) F)))
      (U.subgroupOf (UPts σE J (FiniteAdeleRing (𝓞 F) F))))) : Finite (compG σE J Uloc p) := by
  refine finite_classSet_of_le _ (U.subgroupOf (UPts σE J (FiniteAdeleRing (𝓞 F) F))) _ ?_
  intro x hx
  exact Subgroup.mem_subgroupOf.2 (le_awayG σE J Uloc p U hU (Subgroup.mem_subgroupOf.1 hx))
end Formalism.L2.G
