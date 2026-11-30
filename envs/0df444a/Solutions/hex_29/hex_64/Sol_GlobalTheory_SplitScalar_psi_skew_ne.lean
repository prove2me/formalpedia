-- Prove2me | solution 1 for GlobalTheory.SplitScalar.psi_skew_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:03:39.688573+00:00
-- url     : https://prove2.me/submissions/78b925c0-e62e-4436-8bc7-3f9b7bd6d374

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_0e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NotMemSpanOfCommute
import Theorems.hex_6e.hex_ec.Thm_GlobalTheory_SplitScalar_symplO_skew


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitScalar
open scoped ComplexOrder
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.SplitScalar
theorem _root_.solution {x y : WO S T} (h : ψ (symplO S T x y) ≠ 1) : ψ (symplO S T y x) ≠ 1 := by
  intro h'
  apply h
  have : ψ (symplO S T x y + symplO S T y x) = 1 := by
    rw [symplO_skew S T x y, add_neg_cancel, AddChar.map_zero_eq_one]
  rwa [AddChar.map_add_eq_mul, h', mul_one] at this
end GlobalTheory.SplitScalar
