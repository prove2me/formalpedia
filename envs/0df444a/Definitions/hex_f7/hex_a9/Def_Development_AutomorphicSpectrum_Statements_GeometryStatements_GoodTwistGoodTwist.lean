-- Prove2me | Definitions.hex_f7.hex_a9.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_GoodTwistGoodTwist
-- name    : Development_AutomorphicSpectrum_Statements_GeometryStatements_GoodTwistGoodTwist
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T09:45:00.920554+00:00
-- url     : https://prove2.me/theorems/f7a9cb6a-4948-5ad5-9388-d9efecd657ae
-- title:
--   Good Twist Good Twist
-- statement:
--   Definitions and structural lemmas for Good Twist Good Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/GoodTwistGoodTwist.lean

import Mathlib
import Definitions.hex_19.hex_52.Def_Formalism_LocalToGlobal_ProjectiveLattices_L2DefiniteCuspForms
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_6b.hex_5c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjEmbRtOfNe
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_79.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Small_GenFrame_rdHom_apply
import Theorems.hex_f1.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_Small_labelFin_val
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Small.GenFrame.rdHom_apply
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Small.labelFin_val
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Small
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj (Rul Ix ex sec Unf IsUnf GoodEmb goodOf rdU laU relab FrPt FrMap FromTest)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
open Classical in

def goodTwist (c : Coeff l) (σ : c.F →+* ℂ) : ℂ →+* ℂ := if GoodEmb c σ then RingHom.id ℂ else starRingEnd ℂ
def letterNorm {σ : c.F →+* ℂ} {r : ℕ} (U : Unf Xo c σ r) (k : U.Comp) (τ : E →+* ℂ) : ℝ :=
  Real.sqrt (2 * Real.pi * ‖relab c σ τ (U.X k).ξ0‖)
variable {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {RM : Top.RootModel (CMType H) (D.p + D.q)}
  {Sys : PB.AnSys (Top.dimFl (CMType H) (D.p + D.q)) (Option (RootIx D))} {Fx : FixedData Y Sys}
  {Or : RootOrigin Y S RM Fx}
def ReadsSecAt (Fr : GenFrame Or) {σ : c.F →+* ℂ} {r : ℕ} (U : Unf Xo c σ r) (cj : ℂ →+* ℂ)
    (z : (Σ k, RM.ι k) → ℂ) (k : U.Comp) (x : FD.Frame (U.X k).Ψ r) (t : Ix D → ℝ) : Prop :=
  ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ),
    (∀ f ∈ sec Xo c a n, ∃ v : ℂ, HasVal RM.y 0 (Fr.rd f) z v ∧
      ‖v‖ = (U.X k).pnorm (laU U a n k) (rdU U f k) x * ∏ j, t j ^ ex D a n j) ∧
    ∀ (m : ℕ) (as : Fin m → ℂ) (fs : Fin m → Rul Xo c) (v : Fin m → ℂ), (∀ i, fs i ∈ sec Xo c a n) →
      (∀ i, HasVal RM.y 0 (Fr.rd (fs i)) z (v i)) →
      ‖∑ i, cj (as i) * v i‖ =
        (U.X k).pnorm (laU U a n k) (fun x' => ∑ i, as i * rdU U (fs i) k x') x * ∏ j, t j ^ ex D a n j
def ReadsRootsAt (Or : RootOrigin Y S RM Fx) {σ : c.F →+* ℂ} {r : ℕ} (U : Unf Xo c σ r)
    (z : (Σ k, RM.ι k) → ℂ) (k : U.Comp) (t : Ix D → ℝ) : Prop :=
  ∀ ρ : RootIx D, ∃ w : ℂ, HasVal RM.y (RM.xdeg ρ) (Or.e ρ)⁻¹ z w ∧
    ‖w‖ = (letterNorm U k ρ.1.1 * t (rootFrameIx D ρ)) ^ HodgeCpt.rootSgn D ρ * (Or.sing ρ).h z
def ReadArchSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l)
    (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (S : Finset ℕ)
    (RM : Top.RootModel (CMType H) (D.p + D.q))
    (Sys : PB.AnSys (Top.dimFl (CMType H) (D.p + D.q)) (Option (RootIx D))) (Fx : FixedData Y Sys)
    (Or : RootOrigin Y S RM Fx) (Fr : GenFrame Or) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r),
    (∀ σ, GoodEmb c σ → IsUnf (U σ)) →
    ∃ u : MRing RM.ι, IsFormOff (mCoordIdeal RM.y) u ∧
      ∀ (σ : c.F →+* ℂ), ∀ z ∈ mcPts (mCoordIdeal RM.y), (letI := cstAlg Or; LiesOver RM.y σ z) → aeval z u ≠ 0 →
        ∃ (k : (U (goodOf c σ)).Comp) (x : FD.Frame ((U (goodOf c σ)).X k).Ψ r) (t : Ix D → ℝ),
          x ∈ ((U (goodOf c σ)).X k).dom ∧ (∀ τ i, ‖FD.dmin ((U (goodOf c σ)).X k).Gm x τ i‖ = 1) ∧
          (∀ j, 0 < t j) ∧ ReadsSecAt Fr (U (goodOf c σ)) (goodTwist c σ) z k x t ∧
          ReadsRootsAt Or (U (goodOf c σ)) z k t
example : ‖(1 : ℂ) * Complex.I + Complex.I * 1‖ ≠ ‖(1 : ℂ) * starRingEnd ℂ Complex.I + Complex.I * 1‖ := by
  simp
end GlobalTheory.CompanionTheory.Ar.Small


