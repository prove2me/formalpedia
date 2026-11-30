-- Prove2me | solution 1 for GlobalTheory.NabUniqCompare.uniqueOn_top_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:37:43.296366+00:00
-- url     : https://prove2.me/submissions/c91ae71a-9020-4916-9843-ed7bec6a1aeb

import Mathlib
import Definitions.hex_52.hex_9d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndSt
import Definitions.hex_d0.hex_68.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_HarmonicChartValues
import Definitions.hex_36.hex_e2.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_TotalDegreeEqOfMemHarmA
import Definitions.hex_be.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNatCastSmulCoeffIsIntegral
import Definitions.hex_49.hex_64.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicSumTriangularFrameChange
import Definitions.hex_ad.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InvariantOperatorValueTriangularChange
import Definitions.hex_9b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsTriangularReframeExistsAndUnique
import Definitions.hex_39.hex_34.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EqZeroOfFischSelf
import Definitions.hex_b1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_XLaterHarmonicNotMemSpan
import Theorems.hex_3e.hex_ad.Thm_GlobalTheory_NabUniqCompare_isHarmonic_iff_cmType
import Theorems.hex_07.hex_a2.Thm_GlobalTheory_NabUniqCompare_colSumL_apply
import Theorems.hex_10.hex_8c.Thm_GlobalTheory_NabUniqCompare_UniqueOn_mono
import Theorems.hex_03.hex_6a.Thm_GlobalTheory_NabUniqCompare_exists_isNab_rowAct
import Theorems.hex_10.hex_74.Thm_GlobalTheory_Reg_ReframeEx_exists_reframe
import Theorems.hex_6e.hex_fd.Thm_GlobalTheory_RowSpan_harmK_le_of_top
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Wick.dividedContraction_one



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NabUniqCompare
open AlgebraicGeometry CategoryTheory NumberField
open Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.HarmonicSystemChartValues
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
open GlobalTheory.RowSpan
namespace GlobalTheory.NabUniqCompare
theorem _root_.solution :
    (UniqueOn Xo c fun _ P => IsTopHarmonic c P) ↔ UniqueOn Xo c fun _ P => IsHarmonic c P := by
  refine ⟨fun h => ?_, fun h => h.mono Xo c fun _ _ hP => hP.1⟩
  intro _ nab nab' h1 h2 S _ _ y k n F P hP
  let U : Submodule c.F (MvPolynomial (LtN Dw n) c.F) :=
    ⨅ (nab : NabV Xo c) (nab' : NabV Xo c) (_ : IsNab Xo c nab) (_ : IsNab Xo c nab') (y : FrPt Xo c S)
      (F : Fin n → SecAt Xo c y k),
      LinearMap.eqLocus (colSumL c fun b α => nab y k (F b) α) (colSumL c fun b α => nab' y k (F b) α)
  have hU : ∀ Q, Q ∈ U ↔ ∀ (nab nab' : NabV Xo c), IsNab Xo c nab → IsNab Xo c nab' → ∀ (y : FrPt Xo c S)
      (F : Fin n → SecAt Xo c y k), sysVal Xo c nab y k F Q = sysVal Xo c nab' y k F Q := by
    intro Q
    simp only [U, Submodule.mem_iInf, LinearMap.mem_eqLocus, colSumL_apply, sysVal]
  refine (hU P).1 (harmK_le_of_top (U := U) ComplexEmbedding.conjugate (InPsi H) ?_ ?_
    ((isHarmonic_iff_cmType c P).1 hP)) nab nab' h1 h2 y F
  · intro g hg Q hQ
    rw [hU] at hQ ⊢
    intro nab nab' h1 h2 y F
    obtain ⟨⟨x', ho, u', e1, e2, e3, s', e4⟩, hx, hcomb⟩ := GlobalTheory.Reg.ReframeEx.exists_reframe y
      (fun τ => ((algebraMap c.F S).mapMatrix (g τ)).transpose)
      (fun τ => by rw [Matrix.det_transpose, ← RingHom.map_det]; exact (hg τ).map _)
    dsimp only at hx
    subst hx
    obtain ⟨n₁, hn₁, v₁⟩ := exists_isNab_rowAct Xo c h1 y ho u' e1 e2 e3 s' e4 g hg hcomb
    obtain ⟨n₂, hn₂, v₂⟩ := exists_isNab_rowAct Xo c h2 y ho u' e1 e2 e3 s' e4 g hg hcomb
    rw [v₁, v₂]
    exact hQ n₁ n₂ hn₁ hn₂ ⟨y.x, ho, u', e1, e2, e3, s', e4⟩ F
  · rintro Q hQ hI ⟨a, ha⟩
    exact (hU Q).2 fun nab nab' h1 h2 y F => h nab nab' h1 h2 S y k n F Q
      ⟨(isHarmonic_iff_cmType c Q).2 hQ, hI, fun p => a p.1 p.2, ha⟩
end GlobalTheory.NabUniqCompare
