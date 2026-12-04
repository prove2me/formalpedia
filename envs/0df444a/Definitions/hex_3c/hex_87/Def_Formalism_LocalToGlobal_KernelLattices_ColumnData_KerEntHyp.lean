-- Prove2me | Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
-- name    : Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T10:48:07.946647+00:00
-- url     : https://prove2.me/theorems/3c87ba12-c7bc-5a57-9d1a-cc66f7a3983b
-- title:
--   Ker Ent Hyp
-- statement:
--   Definitions and structural lemmas for Ker Ent Hyp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/KerEntHyp.lean

import Mathlib
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_b0.hex_fc.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EntPlNonempty
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open NumberField Formalism.BasicNotions Classical
noncomputable section
namespace Formalism.L2.Ker
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.G
abbrev Cw (D : D7) (w : D.what₂.places.Pl) : Type := ℂ_[D.what₂.places.resChar w]
abbrev FrP (D : D7) (w : D.what₂.places.Pl) (N : ℕ) : Type := D.what₂.Tau → Matrix (Fin N) (Fin N) (Cw D w)
abbrev PlaceMatrixFamily (D : D7) : Type :=
  ∀ u μ (w : D.what₂.places.Pl) (i : ℕ), (D.chTw u μ).cls i → D.what₂.Tau → Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) (Cw D w)
section Obj
variable {D : D7} (P : Examples₂.EntPl D) (O : ∀ u μ, GL3Theta.LiftObj D (D.chTw u μ)) (B : PlaceMatrixFamily D)
def IsBasC (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl) (i : ℕ) (c : (D.chTw u μ).cls i) (τ : D.what₂.Tau)
    (M : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) (Cw D w)) : Prop :=
  GL3Columns.BasR D (P.lam w) τ ((O u μ).lat i c).1 M ∧ ∀ a b, ∃ x : D.what₂.LL, M a b = P.iL w x
def basC : PlaceMatrixFamily D := fun u μ w i c τ => Classical.epsilon (IsBasC P O u μ w i c τ)
def BasEx : Prop :=
  ∀ u μ (w : D.what₂.places.Pl) i, i ≤ D.R.m → ∀ (c : (D.chTw u μ).cls i) τ, ∃ M, IsBasC P O u μ w i c τ M
def BasOk : Prop :=
  ∀ u μ (w : D.what₂.places.Pl) i, i ≤ D.R.m → ∀ (c : (D.chTw u μ).cls i) τ, GL3Columns.BasR D (P.lam w) τ ((O u μ).lat i c).1 (B u μ w i c τ)
def thAtW (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl) (i : ℕ) (c : (D.chTw u μ).cls i) (c' : (D.chTw u μ).cls (i + 1)) :
    MvPowerSeries ((Bool × HH D) × Fin (D.R.N i) × Fin (D.R.N (i + 1))) (Cw D w) :=
  atLin (fun (k : D.what₂.Tau × Fin (D.R.N (i + 1)) × Fin (D.R.N i)) (j : (Bool × HH D) × Fin (D.R.N i) × Fin (D.R.N (i + 1))) =>
      if tauPl D j.1 = k.1 then
        1 * lamC (P.lam w) ((O u μ).dgen k.1) * B u μ w (i + 1) c' k.1 k.2.1 j.2.2 * (B u μ w i c k.1)⁻¹ j.2.1 k.2.2
      else 0)
    (fun j => MvPowerSeries.X j) (pSer D (P.lam w) ((O u μ).Th i c c'))
def twB (D : D7) (u : D.what₂.Word) (μ : D.what₂.Tup) : ℕ → D.what₂.Tau → ℤ
  | 0 => (D.chTw u μ).sSharp 0
  | j + 1 => (D.chTw u μ).sDiv j
def polV (D : D7) (u : D.what₂.Word) : (i : ℕ) → Submodule D.what₂.LL (MvPolynomial (GL3Theta.FrV D (D.R.N i)) D.what₂.LL)
  | 0 => WtPol D.what₂.LL (nuT D u 0)
  | j + 1 => WtPol D.what₂.LL (extNu (D.R.N (j + 1)) (nuT D u j))
def evP (u : D.what₂.Word) (μ : D.what₂.Tup) (i : ℕ) : polV D u i →ₛₗ[D.what₂.embLL] ((D.chTw u μ).Y i → ℂ) where
  toFun v := fun y => (∏ τ, ((D.chTw u μ).de i y τ) ^ (-(twB D u μ i τ))) *
    GL3Theta.evFr D (MvPolynomial.map D.what₂.embLL (v : MvPolynomial (GL3Theta.FrV D (D.R.N i)) D.what₂.LL)) ((O u μ).frm i y)
  map_add' a b := by
    funext y
    simp [GL3Theta.evFr, mul_add]
  map_smul' a b := by
    funext y
    simp [GL3Theta.evFr, MvPolynomial.smul_eq_C_mul]
    ring
abbrev ValQ (u : D.what₂.Word) (μ : D.what₂.Tup) (i : ℕ) : Type := (polV D u i) ⧸ LinearMap.ker (evP O u μ i)
def evC (u : D.what₂.Word) (μ : D.what₂.Tup) (i : ℕ) : ValQ O u μ i →ₛₗ[D.what₂.embLL] ((D.chTw u μ).Y i → ℂ) :=
  (LinearMap.ker (evP O u μ i)).liftQ (evP O u μ i) le_rfl
def secC (u : D.what₂.Word) (μ : D.what₂.Tup) (i : ℕ) : ValQ O u μ i →ₗ[D.what₂.LL] polV D u i :=
  Classical.choose ((LinearMap.ker (evP O u μ i)).mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ _))
def canM (D : D7) (w : D.what₂.places.Pl) (N : ℕ) (nu : Bool × HH D → YoungDiagram) :
    Module.Dual (Cw D w) (MvPolynomial ((Bool × HH D) × ℕ × Fin N) (Cw D w)) →ₗ[Cw D w] (FrP D w N → Cw D w) where
  toFun ph := fun y => ph (GL3Columns.DeX N nu fun s => GL3Columns.colsOf (y (tauPl D s)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def canInv (D : D7) (w : D.what₂.places.Pl) (N : ℕ) (nu : Bool × HH D → YoungDiagram) :
    (FrP D w N → Cw D w) →ₗ[Cw D w] Module.Dual (Cw D w) (MvPolynomial ((Bool × HH D) × ℕ × Fin N) (Cw D w)) :=
  Classical.epsilon fun g => ∀ F ∈ LinearMap.range (canM D w N nu), canM D w N nu (g F) = F
def onMin (D : D7) (w : D.what₂.places.Pl) (N : ℕ) (nu : Bool × HH D → YoungDiagram) :
    Module.Dual (Cw D w) (MvPolynomial ((Bool × HH D) × ℕ × Fin N) (Cw D w)) →ₗ[Cw D w] (KM.ColChoice N nu → Cw D w) :=
  LinearMap.pi fun I => LinearMap.applyₗ (MvPolynomial.map (Int.castRingHom (Cw D w)) (KM.nablaX N nu I))
def srcPol (u : D.what₂.Word) (μ : D.what₂.Tup) (i : ℕ) (v : MvPolynomial (GL3Theta.FrV D (D.R.N i)) D.what₂.LL) : MvPolynomial (GL3Theta.FrV D (D.R.N i)) D.what₂.LL :=
  v * ∏ τ, frDet D.what₂.LL (D.R.N i) τ ^ ((D.chTw u μ).sSharp i τ - twB D u μ i τ).toNat
def atBas (w : D.what₂.places.Pl) {N : ℕ} (M : D.what₂.Tau → Matrix (Fin N) (Fin N) (Cw D w)) :
    MvPolynomial (GL3Theta.FrV D N) D.what₂.LL →ₛₗ[P.iL w] (FrP D w N → Cw D w) where
  toFun Q := fun y => MvPolynomial.eval (fun k : GL3Theta.FrV D N => (M k.1 * y k.1) k.2.1 k.2.2) (MvPolynomial.map (P.iL w) Q)
  map_add' a b := by
    funext y
    simp
  map_smul' a b := by
    funext y
    simp [MvPolynomial.smul_eq_C_mul]
def srcFun (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl) (i : ℕ) (c : (D.chTw u μ).cls i) :
    polV D u i →ₛₗ[P.iL w] (FrP D w (D.R.N i) → Cw D w) :=
  ((∏ τ, (B u μ w i c τ).det ^ (-(D.chTw u μ).sSharp i τ)) • (LinearMap.id : (FrP D w (D.R.N i) → Cw D w) →ₗ[Cw D w] _)).comp
    ((atBas P w (B u μ w i c)).comp
      ((LinearMap.mulRight D.what₂.LL (∏ τ, frDet D.what₂.LL (D.R.N i) τ ^ ((D.chTw u μ).sSharp i τ - twB D u μ i τ).toNat)).comp (polV D u i).subtype))
def prSC (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl) (i : ℕ) (c : (D.chTw u μ).cls i) :
    ValQ O u μ i →ₛₗ[P.iL w] Module.Dual (Cw D w) (MvPolynomial ((Bool × HH D) × ℕ × Fin (D.R.N i)) (Cw D w)) :=
  (canInv D w (D.R.N i) (nuD D u i)).comp ((srcFun P B u μ w i c).comp (secC O u μ i))
def tgtFun (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl) (i : ℕ) (c' : (D.chTw u μ).cls (i + 1)) :
    polV D u (i + 1) →ₛₗ[P.iL w] (FrP D w (D.R.N (i + 1)) → Cw D w) :=
  ((∏ τ, (B u μ w (i + 1) c' τ).det ^ (-(D.chTw u μ).sDiv i τ)) • (LinearMap.id : (FrP D w (D.R.N (i + 1)) → Cw D w) →ₗ[Cw D w] _)).comp
    ((atBas P w (B u μ w (i + 1) c')).comp (polV D u (i + 1)).subtype)
def tgtPh (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl) (i : ℕ) (c' : (D.chTw u μ).cls (i + 1)) :
    ValQ O u μ (i + 1) →ₛₗ[P.iL w] Module.Dual (Cw D w) (MvPolynomial ((Bool × HH D) × ℕ × Fin (D.R.N (i + 1))) (Cw D w)) :=
  (canInv D w (D.R.N (i + 1)) (nuD D u i)).comp ((tgtFun P B u μ w i c').comp (secC O u μ (i + 1)))
def prTC (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl) (i : ℕ) (c' : (D.chTw u μ).cls (i + 1)) :
    ValQ O u μ (i + 1) →ₛₗ[P.iL w] (KM.ColChoice (D.R.N (i + 1)) (nuD D u i) → Cw D w) :=
  (onMin D w (D.R.N (i + 1)) (nuD D u i)).comp (tgtPh P O B u μ w i c')
def unF (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl) (i : ℕ) (c : (D.chTw u μ).cls i) (c' : (D.chTw u μ).cls (i + 1)) : Cw D w :=
  (lamC (P.lam w) ((GL3Theta.rhoOf D (O u μ).mt i ((O u μ).dt i c) : ℂˣ) : ℂ) * ∏ τ, (B u μ w i c τ).det ^ ((D.chTw u μ).sSharp i τ)) *
    (lamC (P.lam w) ((GL3Theta.rhoOf' D (O u μ).mt i ((O u μ).dt (i + 1) c') : ℂˣ) : ℂ) *
      ∏ τ, (B u μ w (i + 1) c' τ).det ^ (-(D.chTw u μ).sDiv i τ))
def unC (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl) (i : ℕ) (c : (D.chTw u μ).cls i) (c' : (D.chTw u μ).cls (i + 1)) : Cw D w :=
  if unF P O B u μ w i c c' = 0 then 1 else unF P O B u μ w i c c'
def CanS : Prop :=
  ∀ u μ (w : D.what₂.places.Pl) i, i < D.R.m → ∀ (c : (D.chTw u μ).cls i) (v : polV D u i),
    srcFun P B u μ w i c v ∈ LinearMap.range (canM D w (D.R.N i) (nuD D u i))
def CanT : Prop :=
  ∀ u μ (w : D.what₂.places.Pl) i, i < D.R.m → ∀ (c' : (D.chTw u μ).cls (i + 1)) (v : polV D u (i + 1)),
    tgtFun P B u μ w i c' v ∈ LinearMap.range (canM D w (D.R.N (i + 1)) (nuD D u i))
def NuFits (D : D7) {N : ℕ} (nu : Bool × HH D → YoungDiagram) (ν : D.what₂.Tau → Fin N → ℕ) : Prop :=
  (∀ z (r : Fin N), (nu z).rowLen r = ν (tauPl D z) r) ∧ ∀ z r, N ≤ r → (nu z).rowLen r = 0
def CanOnto : Prop :=
  ∀ (w : D.what₂.places.Pl) (N : ℕ) (nu : Bool × HH D → YoungDiagram) (ν : D.what₂.Tau → Fin N → ℕ), NuFits D nu ν →
    ∀ Q ∈ WtPol D.what₂.LL ν, ∀ M : FrP D w N, atBas P w M Q ∈ LinearMap.range (canM D w N nu)
def TwLe (D : D7) : Prop := ∀ u μ i, i < D.R.m → ∀ τ, twB D u μ i τ ≤ (D.chTw u μ).sSharp i τ
variable (Dx : DivX D) (Tw : TwForms D)
structure KerEntHyp : Prop where
  val : ∀ u μ w, LevFree Dx u μ w → ∀ i, i < D.R.m → ∀ c' (v' : ValQ O u μ (i + 1)) I,
    ∃ b : D.what₂.LL, ‖prTC P O B u μ w i c' v' I‖ = ‖P.iL w b‖
  latS : ∀ u μ w, LevFree Dx u μ w → ∀ i, i < D.R.m → ∀ φ : (D.chTw u μ).cls i → (D.chTw u μ).Y i → ℂ,
    (∃ x ∈ locW D.what₂.places w ((Tw.fm u μ).lat i).L, (Tw.fm u μ).emb i x = φ) ↔
      (φ ∈ (Tw.fm u μ).Fi i ∧ ∀ c, ∃ v : ValQ O u μ i, evC O u μ i v = φ c ∧
        ∀ J : KM.ColChoice (D.R.N i) (nuD D u i),
          ‖prSC P O B u μ w i c v (MvPolynomial.map (Int.castRingHom _) (KM.nablaX (D.R.N i) (nuD D u i) J))‖ ≤ 1)
  latT : ∀ u μ w, LevFree Dx u μ w → ∀ i, i < D.R.m →
    ∀ φ : (D.chTw u μ).cls (i + 1) → (D.chTw u μ).Y (i + 1) → ℂ,
    (∃ y ∈ locW D.what₂.places w ((Tw.fm u μ).lat (i + 1)).L, (Tw.fm u μ).emb (i + 1) y = φ) ↔
      (φ ∈ (Tw.fm u μ).Fi (i + 1) ∧ ∀ c', ∃ v' : ValQ O u μ (i + 1), evC O u μ (i + 1) v' = φ c' ∧
        ∀ I, ‖prTC P O B u μ w i c' v' I‖ ≤ 1)
  kform : ∀ u μ w, LevFree Dx u μ w → ∀ i, i < D.R.m → ∀ (c : (D.chTw u μ).cls i) (c' : (D.chTw u μ).cls (i + 1))
    (v : ValQ O u μ i) (v' : ValQ O u μ (i + 1)),
    evC O u μ (i + 1) v' = (D.chTw u μ).Kmap i c c' (evC O u μ i v) →
    ∀ I, prTC P O B u μ w i c' v' I =
      unC P O B u μ w i c c' *
        prSC P O B u μ w i c v (KM.applyAt0 (D.R.N i) (D.R.N (i + 1)) (D.what₂.places.resChar w) (thAtW P O B u μ w i c c')
          (KM.Gxz (D.R.N i) (D.R.N (i + 1)) (nuD D u i) I))
theorem evC_inj (u : D.what₂.Word) (μ : D.what₂.Tup) (i : ℕ) : Function.Injective (evC O u μ i) := by
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
theorem unC_ne (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl) (i : ℕ) (c : (D.chTw u μ).cls i) (c' : (D.chTw u μ).cls (i + 1)) :
    unC P O B u μ w i c c' ≠ 0 := by
  unfold unC
  split_ifs with h
  · exact one_ne_zero
  · exact h
variable {Dx Tw}
def kerEntC (h : KerEntHyp P O B Dx Tw) : KerEnt D Dx Tw where
  lam := P.lam
  iL := P.iL
  iL_lam := P.iL_lam
  iL_int := P.iL_int
  Th := thAtW P O B
  VQ := fun u μ i _ => ValQ O u μ i
  ev := fun u μ i _ => evC O u μ i
  ev_inj := fun u μ i _ => evC_inj O u μ i
  prS := prSC P O B
  prT := prTC P O B
  prT_val := h.val
  lat_S := h.latS
  levelFree_lattice_condition := h.latT
  un := unC P O B
  un_ne := unC_ne P O B
  kform := h.kform
end Obj
end Formalism.L2.Ker
end


