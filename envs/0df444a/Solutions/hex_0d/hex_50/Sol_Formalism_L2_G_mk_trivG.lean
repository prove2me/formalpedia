-- Prove2me | solution 1 for Formalism.L2.G.mk_trivG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:35:37.226155+00:00
-- url     : https://prove2.me/submissions/68d187d3-fee4-41eb-ac10-7b94279140a4

import Definitions.hex_c9.hex_ee.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_IdemMulCompl
import Definitions.hex_83.hex_ad.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_FiniteClassSetOfLe
import Definitions.hex_80.hex_f9.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteCompG
import Theorems.hex_c0.hex_16.Thm_Formalism_L2_G_trivG_rel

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
theorem _root_.solution (p : ℕ) (y : UPts σE J (FiniteAdeleRing (𝓞 F) F)) :
    (Quotient.mk'' (trivG σE J p y) : compG σE J Uloc p) = Quotient.mk'' y := by
  symm
  refine (DoubleCoset.eq _ _ y (trivG σE J p y)).2 ⟨1, Subgroup.one_mem _, y⁻¹ * trivG σE J p y, ?_, ?_⟩
  · exact Subgroup.mem_subgroupOf.2 (trivG_rel σE J Uloc p y)
  · rw [one_mul, mul_inv_cancel_left]
end Formalism.L2.G
