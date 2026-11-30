-- Prove2me | solution 1 for GlobalTheory.GlobEig.isRoot_minpoly_of_isRoot_charpoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:54:54.798643+00:00
-- url     : https://prove2.me/submissions/0c861a2b-bace-41c7-9c68-845690c0f624

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_64.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRootCharpolyOfIsRootMinpoly
import Definitions.hex_55.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEigenvaluesClasses
import Theorems.hex_de.hex_9c.Thm_GlobalTheory_GlobEig_minpoly_one_tmul
import Theorems.hex_b1.hex_07.Thm_GlobalTheory_GlobEig_mulLeft_one_tmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount Polynomial
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.GlobEig
namespace GlobalTheory.GlobEig
theorem _root_.solution {k A E : Type} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] [Field E] [Algebra k E] (y : A) (μ : E)
    (h : ((LinearMap.mulLeft k y).charpoly.map (algebraMap k E)).IsRoot μ) :
    ((minpoly k y).map (algebraMap k E)).IsRoot μ := by
  rw [← LinearMap.charpoly_baseChange, ← mulLeft_one_tmul] at h
  have hr := Module.End.isRoot_of_hasEigenvalue ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 h)
  have e : minpoly E (LinearMap.mulLeft E ((1 : E) ⊗ₜ[k] y)) = minpoly E ((1 : E) ⊗ₜ[k] y) :=
    minpoly.algHom_eq (Algebra.lmul E (E ⊗[k] A)) (Algebra.lmul_injective (R := E)) _
  rwa [e, minpoly_one_tmul] at hr
end GlobalTheory.GlobEig
