-- Prove2me | solution 1 for GlobalTheory.SplitConjPlace.splitEx_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:00:28.433128+00:00
-- url     : https://prove2.me/submissions/f7a088e0-776a-4a17-93a3-8df0c3cc0f94

import Mathlib
import Definitions.hex_c2.hex_30.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAct
import Definitions.hex_2c.hex_5a.Def_ReciprocityTheory_Automorphisms_SplitCoeAlgebraMap
import Definitions.hex_0a.hex_fb.Def_ReciprocityTheory_Automorphisms_PlaceA
import Definitions.hex_5d.hex_04.Def_ReciprocityTheory_Automorphisms_InstMainA
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitExEveryDatum
import Theorems.hex_44.hex_54.Thm_GlobalTheory_SplitConjPlace_splitEx_of_star
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_8c.hex_53.Thm_Formalism_TwoAdicCyclotomicDecomposition_UnitConjugation_conj_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2 NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP
open GlobalTheory GlobalTheory.SplitConjPlace
namespace GlobalTheory.SplitConjPlace
theorem _root_.solution : ∀ D : D7, SplitEx D := fun D =>
  splitEx_of_star (D := D) fun _ => D.host.φ₀.injective (by
    rw [NumberField.IsCMField.complexEmbedding_complexConj]
    exact (D.host.der.conj_iff D.host.φ₀ D.host.conj).2 (D.host.gal.apply_symm_apply _) _)
end GlobalTheory.SplitConjPlace
