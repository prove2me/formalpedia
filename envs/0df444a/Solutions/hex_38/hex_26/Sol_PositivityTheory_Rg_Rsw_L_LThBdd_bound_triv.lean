-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LThBdd.bound_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T17:08:46.855484+00:00
-- url     : https://prove2.me/submissions/96d599f4-5959-4255-8a74-bc32964eb164

import Definitions.hex_67.hex_06.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LThBddC
import Definitions.hex_58.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatAdelicMatrixContinuousLeMajorantStatement
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSummableBoundSchwartzMajorantRationalTransStatement
import Definitions.hex_2a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMatrixSchwartzMajorantInvMulLeStatement
import Definitions.hex_36.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSchwartzBruhatAdelicMatrixOfMemAdelicSchwartzStatement
import Definitions.hex_e2.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyUnitaryPairKeepsCompletedLattice
import Definitions.hex_a6.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LThBddD
import Theorems.hex_8e.hex_1e.Thm_PositivityTheory_Rg_Rsw_L_LThBdd_theta_full
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_f2.hex_c4.Thm_GlobalTheory_SW_TensVac_Good_proj
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LThBdd
variable {D : D7} {n : ℕ} {W : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {χ : (AE D)ˣ →* Circle} {θ : InfFam D}
  {μ : Measure (Mx D W.rank n)} {ω : G D n →* Module.End ℂ (schwartzA θ W.rank n)}
namespace PositivityTheory.Rg.Rsw.L.LThBdd
theorem _root_.solution (hω : IsWeilSch ψ χ θ W μ ω) {nb : hermA D n → G D n} (hnb : IsNMap nb) {v : Pl D}
    (C : Cut D n v) (hC : C.Kills ψ W.rank) (Ψ Ψ' : schwartzA θ W.rank n) (hΨ : ∀ k ∈ KAt D n v, ω k Ψ = Ψ)
    (hΨ' : Ψ' = ∑ x ∈ C.s, C.co x • ω (nb x) Ψ) (hLB : LatBound) (hθ : IsInfFam θ)
    (hmaj : ∀ Q : Set (G D n), IsCompact Q → ∃ M ∈ schwartzA θ W.rank n, ∀ g ∈ Q, ∀ x, ‖(ω g Ψ').1 x‖ ≤ ‖M x‖)
    (Q : Set (G D n)) (hQ : IsCompact Q) :
    ∃ b : ℝ, ∀ g ∈ Q, GlobalTheory.AdelicU.proj D.sp.cm.sig (Jst D n) v g = 1 → ∀ h, ‖theta ω Ψ' g h‖ ≤ b := by
  obtain ⟨M, hM, hMb⟩ := hmaj Q hQ
  obtain ⟨B, hB⟩ := hLB D θ hθ W n M hM
  refine ⟨B, fun g hg hgv h => ?_⟩
  rw [theta_full hω hnb C hC Ψ Ψ' hΨ hΨ' hgv h]
  have e : ‖∑' y : {y : Matrix (Fin W.rank) (Fin n) D.host.E // y.rank = W.rank},
      (ω g Ψ').1 (mm (mt W h⁻¹) (rat y.1))‖ₑ ≤ B :=
    (enorm_tsum_le_tsum_enorm).trans ((ENNReal.tsum_le_tsum fun y => by
      have := hMb g hg (mm (mt W h⁻¹) (rat y.1))
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal this).trans (hB h))
  have e2 : ENNReal.ofReal ‖∑' y : {y : Matrix (Fin W.rank) (Fin n) D.host.E // y.rank = W.rank},
      (ω g Ψ').1 (mm (mt W h⁻¹) (rat y.1))‖ ≤ ENNReal.ofReal B := by
    rw [ofReal_norm, ENNReal.ofReal_coe_nnreal]; exact e
  exact (ENNReal.ofReal_le_ofReal_iff B.2).1 e2
end PositivityTheory.Rg.Rsw.L.LThBdd
