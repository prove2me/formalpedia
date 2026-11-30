-- Prove2me | solution 1 for GlobalTheory.T.relIndex_congruence_subgroup_eq_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:10:02.87721+00:00
-- url     : https://prove2.me/submissions/28e295f3-23a1-4da8-963f-096bade00b80

import Mathlib
import Definitions.hex_36.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexCongruenceSubgroupEqLocal
import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexCongruenceSubgroupEqLocalStatement
import Theorems.hex_30.hex_90.Thm_GlobalTheory_TamCnt_relIndex_congG_succ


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
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (Λ : Submodule (𝓞 E) (Fin M → E)) (v : HeightOneSpectrum (𝓞 F)) (k : ℕ), (GlobalTheory.TamCnt.congG σ J Λ v (k + 1)).relIndex (GlobalTheory.TamCnt.congG σ J Λ v k) = (GlobalTheory.TamCnt.locCong σ J Λ v (k + 1)).relIndex (GlobalTheory.TamCnt.locCong σ J Λ v k) := by
  first | exact @GlobalTheory.TamCnt.relIndex_congG_succ | exact GlobalTheory.TamCnt.relIndex_congG_succ | (intros; apply GlobalTheory.TamCnt.relIndex_congG_succ <;> assumption)
end _root_.GlobalTheory.T
