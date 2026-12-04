-- Prove2me | solution 1 for GlobalTheory.TwU.LawAll.gl_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:39:58.17268+00:00
-- url     : https://prove2.me/submissions/5bf8d90b-213c-4f3f-a7a0-df67b443227d

import Mathlib
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_2b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLatticesStatement
import Definitions.hex_48.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IteratedFDerivConstSmulOfNe
import Theorems.hex_4c.hex_d1.Thm_GlobalTheory_TwU_LawAll_frameGL_val
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_6e.hex_3b.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_smul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.LawAll
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {p : ℕ} [Fact p.Prime] {D : D7}
variable (X : Sys p) (E : CEmb X.G) (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau)
  (fd : FData X D) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) (cS : ℂ_[p])
  (ρ : ∀ v : X.Pl, D.host.E →+* X.G.P.Qq v)
namespace GlobalTheory.TwU.LawAll
theorem _root_.solution (j : ℕ) (c : X.Lv.comp j) (L : (X.Pj j).Tup) (γ : (X.Lv.lev j c).Γ)
    (e : Matrix (Fin ((X.Pj j).m + 1)) (Fin ((X.Pj j).m + 1)) D.host.E) (he : e * star e = 1)
    (hF : ∀ v, IsUnit (fd.frM j (c, L) v).det) (hG : ∀ v, IsUnit (fd.frM j (c, (X.Lv.lev j c).smul γ L) v).det)
    (hT : ∀ v, fd.frM j (c, (X.Lv.lev j c).smul γ L) v * (gamAt X j c γ v : Matrix (Fin ((X.Pj j).m + 1)) (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v)) =
      e.map (ρ v) * fd.frM j (c, L) v) :
    (fun v => gamAt X j c γ v * frameInv fd j (c, L) v) = fun v => frameInv fd j (c, (X.Lv.lev j c).smul γ L) v * eGL' X ρ e he v := by
  funext v
  have h : frameGL fd j (c, (X.Lv.lev j c).smul γ L) v * gamAt X j c γ v = eGL' X ρ e he v * frameGL fd j (c, L) v := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, frameGL_val fd j _ v (hG v), frameGL_val fd j _ v (hF v)]
    exact hT v
  unfold frameInv
  rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, h, mul_assoc, mul_inv_cancel, mul_one]
end GlobalTheory.TwU.LawAll
