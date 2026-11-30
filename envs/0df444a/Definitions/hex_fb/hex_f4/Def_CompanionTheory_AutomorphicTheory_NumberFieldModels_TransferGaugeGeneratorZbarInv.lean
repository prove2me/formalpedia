-- Prove2me | Definitions.hex_fb.hex_f4.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_TransferGaugeGeneratorZbarInv
-- name    : CompanionTheory_AutomorphicTheory_NumberFieldModels_TransferGaugeGeneratorZbarInv
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T10:18:30.939945+00:00
-- url     : https://prove2.me/theorems/fbf44892-5fea-5012-9400-cdcf5dd79b75
-- title:
--   Transfer Gauge Generator Zbar Inv
-- statement:
--   Definitions and structural lemmas for Transfer Gauge Generator Zbar Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/NumberFieldModels/TransferGaugeGeneratorZbarInv.lean

import Definitions.hex_d6.hex_56.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_NFTieProv
import Definitions.hex_9b.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGVsTr
import Definitions.hex_4e.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGTrChain
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Theorems.hex_ce.hex_1b.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_actA_algebraMap
import Theorems.hex_4e.hex_a0.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_smR
import Theorems.hex_59.hex_d7.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_trR_add
import Theorems.hex_18.hex_37.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_trR_smul
import Theorems.hex_3b.hex_92.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_actA_add
import Theorems.hex_ab.hex_fc.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_actA_mul
import Theorems.hex_13.hex_35.Thm_Formalism_FourierDecayAlt_P_Dual_alg
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_fa.hex_e2.Thm_Formalism_FourierDecayAlt_P_NFRadRedA_mem_domR
import Theorems.hex_9b.hex_ba.Thm_Formalism_FourierDecayAlt_P_Qx8_Dp_dom
import Theorems.hex_a2.hex_b0.Thm_Formalism_FourierDecayAlt_P_Qx8_slice_FF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
namespace Formalism.MainStatements.NFTie
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq} {e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)}
theorem qr_of (hpl : Q.IsPlace P Bs.z Bs.z' Bs.π Bs.π') (q : MA.Qp P.r P.TT) :
    q.1 ∈ NF.QR P.k P.r Bs.z Bs.z' := by
  refine ⟨q.2.1, ?_⟩
  rw [hpl.2.2.2.1, hpl.2.2.2.2.1]
  exact q.2.2
theorem mu_domR (hpl : Q.IsPlace P Bs.z Bs.z' Bs.π Bs.π') (q : MA.Qp P.r P.TT) :
    (q.1.1, NF.muZ P.k P.r Bs.μsec q.1.2) ∈ Q.DomR P.k P.r Bs.z Bs.z' :=
  Formalism.FourierDecayAlt.P.NFRadRedA.mem_domR Bs.z_mem Bs.z'_mem Bs.sec (qr_of hpl q)
theorem famR_rad (hpl : Q.IsPlace P Bs.z Bs.z' Bs.π Bs.π') (Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') :
    FamR P Bs (fun _ => Formalism.FourierDecayAlt.P.Qx5.Dp P.k P.r Bs.z Bs.z') (Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) :=
  ⟨Formalism.FourierDecayAlt.P.Qx5.isOpen_OpR P.k P.r Bs.z Bs.z', fun _ _ => Formalism.FourierDecayAlt.P.Qx5.Dp_dom P.k P.r Bs.z Bs.z',
    fun q => (mu_domR hpl q).2.2,
    fun x₀ hx₀ hg₀ => Φ.2.2.1 x₀ (Formalism.FourierDecayAlt.P.Qx5.mem_DomR_of_OpR hx₀ hg₀),
    fun _ hc => Formalism.FourierDecayAlt.P.Qx5.slice_FF Bs.z_mem Bs.z'_mem Φ.2 hc⟩
section alg
variable (hpl : Q.IsPlace P Bs.z Bs.z' Bs.π Bs.π') (hk : 2 ≤ P.k) (he : IsFrameB P Bs e)
include hpl hk he
theorem tr_add (Φ Ψ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') : tr P Bs e (Φ + Ψ) = tr P Bs e Φ + tr P Bs e Ψ :=
  trR_add _ _ _ _ (fun ρ => smR hpl hk he (famR_rad hpl Φ) ρ) (fun ρ => smR hpl hk he (famR_rad hpl Ψ) ρ)
def tiedAlg : Subalgebra ℂ (Q.Pr (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') × MA.A P (MA.DQ P)) where
  carrier := {x | Tied P Bs e x.1 x.2}
  mul_mem' := by
    intro x y hx hy Φ
    show tr P Bs e (x.1.1 (y.1.1 Φ)) = MA.actA P (x.2 * y.2) _
    rw [actA_mul, hx, hy]
  add_mem' := by
    intro x y hx hy Φ
    show tr P Bs e (x.1.1 Φ + y.1.1 Φ) = MA.actA P (x.2 + y.2) _
    rw [actA_add, tr_add hpl hk he, hx, hy]
  algebraMap_mem' := by
    intro z Φ
    show tr P Bs e (z • Φ) = MA.actA P (algebraMap ℂ _ z) _
    rw [actA_algebraMap]
    exact trR_smul _ _ z _
end alg
section coords
variable {r : ℕ} {TT : ℝ}
def ggQ (r : ℕ) (TT : ℝ) : MA.SmQ r TT := (MA.anQ r TT).gg TT
end coords
section gens
variable (hpl : Q.IsPlace P Bs.z Bs.z' Bs.π Bs.π') (hk : 2 ≤ P.k) (he : IsFrameB P Bs e)
  (X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π')
include hpl hk he
end gens
end
end Formalism.MainStatements.NFTie


