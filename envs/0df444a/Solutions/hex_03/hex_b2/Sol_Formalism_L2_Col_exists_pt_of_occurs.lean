-- Prove2me | solution 1 for Formalism.L2.Col.exists_pt_of_occurs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:40:35.815174+00:00
-- url     : https://prove2.me/submissions/0a10f131-5114-42be-b594-00ae43b6b668

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_4b.hex_55.Thm_Formalism_L2_Col_eq_of_occurs_of_le
import Theorems.hex_fa.hex_d6.Thm_Formalism_L2_Col_exists_le_maxGen
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_cf.hex_26.Thm_Formalism_L2_NCov_exists_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
variable {O K V I : Type} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
variable {op : I → End K V}
variable [IsLocalRing O]
namespace Formalism.L2.Col
theorem _root_.solution (hc : PairComm op)
    (hint : ∀ i μ, (op i).maxGenEigenspace μ ≠ ⊥ → μ ∈ (algebraMap O K).range)
    (hinj : Function.Injective (algebraMap O K)) {x : I → K} (hx : Occurs op x) :
    ∃ ψ : hAlg O op →ₐ[O] O, sysOf ψ = x := by
  choose χ hχ using exists_le_maxGen (O := O) hc x
  have hW : W (hAlg O op) χ ≠ ⊥ := fun h => hx (eq_bot_iff.2 ((le_iInf hχ).trans h.le))
  obtain ⟨ψ, hψ⟩ := exists_pt hc.range
    (by rintro _ ⟨i, rfl⟩ μ h; exact hint i μ h) hinj hW
  refine ⟨ψ, funext fun i => ?_⟩
  rw [sysOf, hψ]
  exact (eq_of_occurs_of_le hx (hχ (hGen O op i))).symm
end Formalism.L2.Col
