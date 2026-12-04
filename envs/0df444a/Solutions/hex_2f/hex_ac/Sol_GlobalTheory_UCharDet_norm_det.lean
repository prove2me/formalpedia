-- Prove2me | solution 1 for GlobalTheory.UCharDet.norm_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:58:26.534366+00:00
-- url     : https://prove2.me/submissions/22e0bdb9-ad3f-4ffa-889c-cea67201acbb

import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_be.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CircleHomEqZpow
import Definitions.hex_51.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CharEqOneOfDetEqOne
import Definitions.hex_91.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealIsotropicOrOneClass
import Definitions.hex_41.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPointsUnitaryCharacterEqDetPower
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UCharDet
open GlobalTheory.UTrans
open scoped ComplexOrder
namespace GlobalTheory.UCharDet
theorem _root_.solution {n : ℕ} {H g : Matrix (Fin n) (Fin n) ℂ} (hd : H.det ≠ 0) (hg : g ∈ Formalism.QuantumDeterminants.UH H) :
    ‖g.det‖ = 1 := by
  have hg' : gᴴ * H * g = H := hg
  have e := congrArg Matrix.det hg'
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose] at e
  have e2 : star g.det * g.det = 1 := by
    apply mul_right_cancel₀ hd
    linear_combination e
  have e3 : Complex.normSq g.det = 1 := by
    have := Complex.mul_conj g.det
    rw [mul_comm] at this
    exact_mod_cast (this.symm.trans e2)
  rw [Complex.normSq_eq_norm_sq] at e3
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 e3
end GlobalTheory.UCharDet
