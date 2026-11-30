-- Prove2me | solution 1 for GlobalTheory.FrameDual.cc_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:36:56.964042+00:00
-- url     : https://prove2.me/submissions/4b0b3a2f-b2ff-45f1-aa0a-bc93f85af43c

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_53.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeLocalBasisRealSubfield
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.SUCong
open GlobalTheory GlobalTheory.FrameDual
open ReciprocityTheory.ChartRestriction.G.FD
namespace GlobalTheory.FrameDual
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E]
    (s : 𝓞 (maximalRealSubfield E)) :
    cc (algebraMap (maximalRealSubfield E) E s) = algebraMap (maximalRealSubfield E) E s :=
  (IsCMField.complexConj_eq_self_iff E _).2 (s : maximalRealSubfield E).2
end GlobalTheory.FrameDual
