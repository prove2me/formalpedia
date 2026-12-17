-- Prove2me | solution 1 for GlobalTheory.Unframe.phiC_setCE_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:47:15.827711+00:00
-- url     : https://prove2.me/submissions/c1fb6937-bde3-4899-88c5-e49b65cadbdd

import Mathlib
import Definitions.hex_a7.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FramePinSmul
import Definitions.hex_d7.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeometricHalfRealisationGeometricAction
import Definitions.hex_c3.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeometricHalfCoreFormsUniformisationIntegral
import Definitions.hex_f6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeoHalfUpd
import Definitions.hex_b2.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PbEqOfPins
import Definitions.hex_df.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_WeakCharacterisationWithError
import Definitions.hex_7c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGeoHalfMove
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_81.hex_fb.Thm_GlobalTheory_HeckeSup_phiC_apply
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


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
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.Unframe
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.FWT Formalism.L2.Pj Formalism.IndefR.Lev ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.HeckeSup GlobalTheory.RealGeo
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {T : CoreJ D} [iA : Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F}
omit iA
namespace GlobalTheory.Unframe
theorem _root_.solution {c' : ∀ (j : ℕ) (σ : T.Q.c.F →+* ℂ), (T.U j σ).Comp → ℂ} {j : ℕ} {σ : T.Q.c.F →+* ℂ} {W : HSp D}
    (hV : T.V j σ = W) (e : c' j σ = T.cE j σ) (a : (D.host.E →+* ℂ) × ℕ → ℕ) (f : T.R j) :
    phiC (setCE T c') hV a f = phiC T hV a f := by
  funext h
  rw [phiC_apply, phiC_apply]
  exact congrArg (fun c => (lieFac (T.Q.Dw j) (xiR D) a : ℂ) * adel W (castDict hV (T.dict j σ))
      (muPin W (castDict hV (T.dict j σ)) (castDict hV (T.mu j σ)) c) (rdU (T.U j σ) f) h) e
end GlobalTheory.Unframe
