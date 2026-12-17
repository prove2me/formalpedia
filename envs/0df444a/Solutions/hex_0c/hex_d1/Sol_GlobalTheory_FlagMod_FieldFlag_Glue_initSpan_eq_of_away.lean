-- Prove2me | solution 1 for GlobalTheory.FlagMod.FieldFlag.Glue.initSpan_eq_of_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:08:43.838686+00:00
-- url     : https://prove2.me/submissions/b8175910-afbd-4a8d-9fff-39bffd5263c2

import Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSpMapEv
import Definitions.hex_cc.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagBundlePointCarryingOfLocal
import Theorems.hex_39.hex_d9.Thm_GlobalTheory_FlagMod_FieldFlag_Glue_initSpan_le_of_away
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg GlobalTheory.FlagEmb GlobalTheory.ProjSpace GlobalTheory.FlagMod GlobalTheory.FlagMod.FieldFlag
open GlobalTheory.FlagMod.LowRank (ECh Proj str)
noncomputable section
open GlobalTheory GlobalTheory.FlagMod GlobalTheory.FlagMod.FieldFlag GlobalTheory.FlagMod.FieldFlag.Glue
namespace GlobalTheory.FlagMod.FieldFlag.Glue
theorem _root_.solution {R : Type} [CommRing R] {ι : Type} (s : ι → R) (hs : Ideal.span (Set.range s) = ⊤)
    {m n : ℕ} (u v : Fin m → Fin n → R) (j : ℕ)
    (h : ∀ i, initSpan (Localization.Away (s i)) (fun a t => algebraMap R (Localization.Away (s i)) (u a t)) j =
      initSpan (Localization.Away (s i)) (fun a t => algebraMap R (Localization.Away (s i)) (v a t)) j) :
    initSpan R u j = initSpan R v j :=
  le_antisymm (initSpan_le_of_away s hs u v j fun i => (h i).le)
    (initSpan_le_of_away s hs v u j fun i => (h i).ge)
end GlobalTheory.FlagMod.FieldFlag.Glue
