-- Prove2me | solution 1 for GlobalTheory.ChainDesc.SheafPsi.psi_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T01:57:50.16169+00:00
-- url     : https://prove2.me/submissions/9f10d8d2-13c1-4cad-bc65-5c82251347cf

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_d4.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveMapsGlueAffineCoverStatement
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob
import Definitions.hex_d9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueCharPFibre
import Theorems.hex_52.hex_d6.Thm_GlobalTheory_ChainDesc_SheafPsi_mv_one
import Theorems.hex_b5.hex_ea.Thm_GlobalTheory_ChainDesc_SheafPsi_exists_rep
import Theorems.hex_cb.hex_c1.Thm_Formalism_HC_D7_exists_rep
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_89.hex_6b.Thm_GlobalTheory_ChainDesc_crd_resM
import Theorems.hex_e4.hex_dc.Thm_GlobalTheory_CompHt_IsHTFrameCp_mem
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_91.hex_1f.Thm_GlobalTheory_GroupGlue_exists_rep
import Theorems.hex_96.hex_b7.Thm_GlobalTheory_HilbertSamuel_Data_MulStable_mem
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_b9.hex_44.Thm_GlobalTheory_LevelCover_exists_rep
import Theorems.hex_6f.hex_60.Thm_GlobalTheory_MatchParts_exists_rep
import Theorems.hex_ab.hex_e2.Thm_GlobalTheory_PerfectPairing_exists_rep
import Theorems.hex_7d.hex_85.Thm_GlobalTheory_PointUnif_IsExp_exists_rep
import Theorems.hex_74.hex_33.Thm_GlobalTheory_Reg_SecGlue_exists_rep
import Theorems.hex_d1.hex_c5.Thm_GlobalTheory_SimLift_exists_rep
import Theorems.hex_5a.hex_01.Thm_GlobalTheory_ThetaRational_exists_rep
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_f7.hex_e8.Thm_GlobalTheory_UU_Weight_exists_rep
import Theorems.hex_0c.hex_50.Thm_GlobalTheory_WeightPoint_exists_rep
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_06.hex_65.Thm_GlobalTheory_ZH_WeightZeroUnit_exists_rep
import Theorems.hex_f1.hex_e1.Thm_GlobalTheory_ZJ_KerSubgroup_exists_rep
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
open GlobalTheory GlobalTheory.ChainDesc GlobalTheory.ChainDesc.SheafPsi
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ} [Fact p.Prime] {B : GlobalTheory.Vert.Model O}
  {Λ : Type} [CommRing Λ] {h o : ℕ} {Lie Om : AM B Λ} {π : Γ(B.X, ⊤)} {γ : ℕ → Γ(B.X, ⊤)}
  {M : Λ →+* Matrix (Fin h) (Fin h) ℤ} {E : ℕ → B.X.Modules} {ι : ∀ n, E n ⟶ freeModule B.X (Fin h)}
  {n : ℕ} {Q Q' : AM B Λ} {t : E n ⟶ Q.V} {t' : E (n + 1) ⟶ Q'.V}
namespace GlobalTheory.ChainDesc.SheafPsi
theorem _root_.solution (hn : n < o) (k' : IsQuot M (ι (n + 1)) (baseOn h π) Q' t') {W W' : B.X.Opens} (hW : IsAffineOpen W)
    (hle : W' ≤ W) (D : ChainOn p h o Lie Om π γ W) (hD : Fits ι D) (D' : ChainOn p h o Lie Om π γ W')
    (hr : ResMap hle D D') (ψ : Γ(Q'.V, W) →+ Γ(Q.V, W)) (χ : Γ(Q'.V, W') →+ Γ(Q.V, W'))
    (hψ : ∀ (s' : Γ(E (n + 1), W)) (s : Γ(E n, W)) (x' : D.L (n + 1)) (x : D.L n), x'.1 = crd (ι (n + 1)) W s' →
      x.1 = crd (ι n) W s → D.ψ n (Submodule.Quotient.mk x') = Submodule.Quotient.mk x → ψ (t'.app W s') = t.app W s)
    (hχ : ∀ (s' : Γ(E (n + 1), W')) (s : Γ(E n, W')) (x' : D'.L (n + 1)) (x : D'.L n), x'.1 = crd (ι (n + 1)) W' s' →
      x.1 = crd (ι n) W' s → D'.ψ n (Submodule.Quotient.mk x') = Submodule.Quotient.mk x → χ (t'.app W' s') = t.app W' s)
    (u : Γ(Q'.V, W)) : χ (resM Q'.V hle u) = resM Q.V hle (ψ u) := by
  obtain ⟨s', s, x', x, hx', hx, e, rfl⟩ := exists_rep hn k' hW D hD u
  rw [hψ s' s x' x hx' hx e, ← GlobalTheory.Twist.app_resM, ← GlobalTheory.Twist.app_resM]
  refine hχ _ _ ⟨_, hr.mem _ _ x'.2⟩ ⟨_, hr.mem _ _ x.2⟩ ?_ ?_ (hr.ψ n hn x' _ x _ rfl rfl e)
  · rw [crd_resM, ← hx']; exact mv_one _ _
  · rw [crd_resM, ← hx]; exact mv_one _ _
end GlobalTheory.ChainDesc.SheafPsi
