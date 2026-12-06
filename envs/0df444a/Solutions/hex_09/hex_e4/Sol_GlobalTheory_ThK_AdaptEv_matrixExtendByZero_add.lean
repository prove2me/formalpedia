-- Prove2me | solution 1 for GlobalTheory.ThK.AdaptEv.matrixExtendByZero_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T23:00:13.49675+00:00
-- url     : https://prove2.me/submissions/7199f0b0-185d-40c7-a869-57402bff4aed

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_0a.hex_cc.Thm_Formalism_L2_Pj_matrixExtendByZero_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.AdaptEv

theorem solution {κ ι κ₁ R : Type} [AddZeroClass R] (eq : κ ≃ ι ⊕ κ₁) (a b : κ₁ → R) :
    ext0 eq (a + b) = ext0 eq a + ext0 eq b := by
  ext k
  simp only [ext0, Pi.add_apply]
  cases eq k <;> simp
