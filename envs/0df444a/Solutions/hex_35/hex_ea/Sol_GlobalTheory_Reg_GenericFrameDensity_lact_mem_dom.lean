-- Prove2me | solution 1 for GlobalTheory.Reg.GenericFrameDensity.lact_mem_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:37:38.584308+00:00
-- url     : https://prove2.me/submissions/87f194f5-8d47-4243-a18f-4204082fe418

import Mathlib
import Definitions.hex_62.hex_50.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnDefE
import Definitions.hex_52.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieGen
import Definitions.hex_44.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfD
import Definitions.hex_cc.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SupCLeISupGeneric
import Definitions.hex_c1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFramesOfHolPeriods
import Definitions.hex_61.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ContinuousRmulPair
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_45.hex_58.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CompMapAndFrDense
import Theorems.hex_38.hex_1d.Thm_Formalism_L2_Pj_dmin_lact
import Theorems.hex_7d.hex_4a.Thm_GlobalTheory_RiemannRel_det_ne_zero
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_b8.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_dmin_lact
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD CompSplitPfB
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.GenericFrameDensity
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}
namespace GlobalTheory.Reg.GenericFrameDensity
theorem _root_.solution (X : Data E r) {γ : GL (Fin r) E} (hγ : γ ∈ X.Γ) {x : Frame X.Ψ r} (hx : x ∈ X.dom) :
    lact γ x ∈ X.dom := by
  have h2 : ∀ τ : X.Ψ, (mat x τ).det ≠ 0 ∧ ∀ i : Fin (r + 1), 0 < psgn X.p0 i * (dmin X.Gm x τ i).re := hx
  show ∀ τ : X.Ψ, (mat (lact γ x) τ).det ≠ 0 ∧ ∀ i : Fin (r + 1), 0 < psgn X.p0 i * (dmin X.Gm (lact γ x) τ i).re
  intro τ
  refine ⟨?_, fun i => by rw [dmin_lact X hγ]; exact (h2 τ).2 i⟩
  show ((γ : Matrix (Fin r) (Fin r) E).map τ.1 * mat x τ).det ≠ 0
  rw [Matrix.det_mul]
  refine mul_ne_zero ?_ (h2 τ).1
  have e : ((γ : Matrix (Fin r) (Fin r) E).map τ.1).det = τ.1 (γ : Matrix (Fin r) (Fin r) E).det :=
    (RingHom.map_det τ.1 _).symm
  rw [e]
  exact (map_ne_zero τ.1).2 (Matrix.GeneralLinearGroup.det_ne_zero γ)
end GlobalTheory.Reg.GenericFrameDensity
