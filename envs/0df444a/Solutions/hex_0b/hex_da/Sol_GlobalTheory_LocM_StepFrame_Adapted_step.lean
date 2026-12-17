-- Prove2me | solution 1 for GlobalTheory.LocM.StepFrame.Adapted.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:40:33.745334+00:00
-- url     : https://prove2.me/submissions/0dc95267-03ef-481e-898d-64f831ad41bc

import Mathlib
import Definitions.hex_15.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EpsZeroCompOfIsTanAtG
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCommonModOfIsDiag
import Definitions.hex_b0.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepHoldsLocalTangentFramesStatement
import Definitions.hex_48.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDROfAllStepsHold
import Theorems.hex_67.hex_83.Thm_GlobalTheory_LocM_StepFrame_step_eq
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open GlobalTheory.LocM.MapComp GlobalTheory.LieLocBasis GlobalTheory.ShFam.EigLoc
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.StepFrame
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
variable {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
namespace GlobalTheory.LocM.StepFrame
namespace Adapted
theorem _root_.solution {Z : Mdl Y i₀} {σ : E →+* ℂ} {r : ℕ} {U : Z.X.Opens} {hU : IsAffineOpen U} {n : ℕ}
    {v : Fin n → (Sp (DualNumber Γ(Z.X, U)) ⟶ (Y Z.i).t.G.left)} (h : Adapted Z σ r hU v) (hr : r ≤ Dw.mult σ)
    {k : Type} [Field k] (φ : Γ(Z.X, U) →+* k) {u : Vecs Dw (Y Z.i).t k} (hu : Z.FlagAt (spMap φ ≫ hU.fromSpec) u) :
    r ≤ n ∧ ∀ j : Fin n, (j : ℕ) < r → ∃ cf : Fin (Dw.mult σ) → k, (∀ i : Fin (Dw.mult σ), r ≤ (i : ℕ) → cf i = 0) ∧
      IsCombAtG (Y Z.i).t ((spMap φ ≫ hU.fromSpec) ≫ Z.π) (u σ) cf (spMap (Formalism.L2.Pj.dualMap φ) ≫ v j) := by
  have h2 := h.2 k φ u hu
  obtain ⟨a, ψ, -, fu, -⟩ := hu
  exact step_eq fu hr (fun j => LieMet.isTan_map φ (Category.assoc _ _ _).symm (h.1.1 j)) h2
end Adapted
end GlobalTheory.LocM.StepFrame
