-- Prove2me | Definitions.hex_09.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBaseFrame
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBaseFrame
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T12:26:54.140821+00:00
-- url     : https://prove2.me/theorems/09090025-65c0-55dc-b214-bd5793e28ed0
-- title:
--   Is Base Frame
-- statement:
--   Definitions and structural lemmas for Is Base Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBaseFrame.lean

import Mathlib
import Definitions.hex_0d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopPairDForm
import Definitions.hex_f3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeSpectrumDualNumberEq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (ev frX frVec)
open GlobalTheory.FlagTan (psiSet HIx VIx TIx IsDef IsVert KSIso)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
namespace GlobalTheory.LogPole
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
abbrev toBase (TF : TorFlag Xo c) (Z : Comp Xo c) : Y₀ TF.X Z ⟶ TF.Y.X := inc₀ TF.X Z ≫ TF.X.π
def IsEigBasis (TF : TorFlag Xo c) (U : TF.Y.X.affineOpens) {n : ℕ} (e : (Σ τ : E →+* ℂ, Fin (Dw.mult τ)) ≃ Fin n)
    (v : Fin n → (Sp (DualNumber Γ(TF.Y.X, U.1)) ⟶ TF.Y.t.G.left)) : Prop :=
  (∀ i, IsTanAtG TF.Y.t (LogKS.chart U) (v i)) ∧
    (∀ w', IsTanAtG TF.Y.t (LogKS.chart U) w' →
      ∃! cf : Fin n → Γ(TF.Y.X, U.1), IsCombAtG TF.Y.t (LogKS.chart U) v cf w') ∧
    ∀ (a : 𝓞 E) (τ : E →+* ℂ) (i : Fin (Dw.mult τ)), IsCombAtG TF.Y.t (LogKS.chart U) v
      (Pi.single (e ⟨τ, i⟩) (algX TF.Y.s U.1 (embK c τ a))) (v (e ⟨τ, i⟩) ≫ (TF.Y.t.act.act a).left)
def IsCell (TF : TorFlag Xo c) (Z : Comp Xo c) (U : TF.Y.X.affineOpens) {n : ℕ}
    (e : (Σ τ : E →+* ℂ, Fin (Dw.mult τ)) ≃ Fin n) (v : Fin n → (Sp (DualNumber Γ(TF.Y.X, U.1)) ⟶ TF.Y.t.G.left))
    (W : (Y₀ TF.X Z).Opens) (k : TF.X.F.J)
    (L N : ∀ σ : E →+* ℂ, Matrix (Fin (Dw.mult σ)) (Fin (Dw.mult σ)) Γ(Y₀ TF.X Z, W)) : Prop :=
  IsAffineOpen W ∧ W ≤ toBase TF Z ⁻¹ᵁ U.1 ∧ W ≤ inc₀ TF.X Z ⁻¹ᵁ TF.X.F.U k ∧
    (∀ σ i j, i < j → L σ i j = 0) ∧ (∀ σ i, IsUnit (L σ i i)) ∧
    (∀ σ i j, j < i → N σ i j = 0) ∧ (∀ σ i, N σ i i = 1) ∧
    ∀ (S : Type) [CommRing S] (z : Sp S ⟶ Y₀ TF.X Z) (hz : ⊤ ≤ z ⁻¹ᵁ W) (hU : ⊤ ≤ (z ≫ toBase TF Z) ⁻¹ᵁ U.1)
      (hk : ⊤ ≤ (z ≫ inc₀ TF.X Z) ⁻¹ᵁ TF.X.F.U k) (hx : (z ≫ inc₀ TF.X Z) ≫ TF.X.π = z ≫ toBase TF Z)
      (σ : E →+* ℂ) (i : Fin (Dw.mult σ)),
      IsCombAtG TF.Y.t (z ≫ toBase TF Z)
        (fun j => spMap (dualMap (ev (z ≫ toBase TF Z) U.1 hU)) ≫ v (e ⟨σ, j⟩))
        (fun j => ev z W hz ((L σ * N σ) i j)) (tv (TF.X.F.vecAt k (z ≫ inc₀ TF.X Z) hk hx σ i)).left
def cellCoord {R : Type} (N : ∀ σ : E →+* ℂ, Matrix (Fin (Dw.mult σ)) (Fin (Dw.mult σ)) R) (a : VIx Dw) : R :=
  N a.1 a.2.1.1 a.2.1.2
def IsBaseFrame (TF : TorFlag Xo c) (U : TF.Y.X.affineOpens) {n : ℕ} (e : (Σ τ : E →+* ℂ, Fin (Dw.mult τ)) ≃ Fin n)
    (v : Fin n → (Sp (DualNumber Γ(TF.Y.X, U.1)) ⟶ TF.Y.t.G.left)) {K : Type} [CommRing K] [Algebra c.F K]
    (P : FrPt Xo c K) (hU : ⊤ ≤ (frX P ≫ TF.Y.j) ⁻¹ᵁ U.1) : Prop :=
  ∀ σ i, (tv (frVec TF.Y P rfl σ i)).left = spMap (dualMap (ev (frX P ≫ TF.Y.j) U.1 hU)) ≫ v (e ⟨σ, i⟩)
def KSCompare (TF : TorFlag Xo c) (s : ℚ) : Prop :=
  ∀ (U : TF.Y.X.affineOpens) (n : ℕ) (e : (Σ τ : E →+* ℂ, Fin (Dw.mult τ)) ≃ Fin n)
    (v : Fin n → (Sp (DualNumber Γ(TF.Y.X, U.1)) ⟶ TF.Y.t.G.left)), IsEigBasis TF U e v →
    ∀ (D : LogKS.logDer TF.Y.s (Scheme.IdealSheafData.vanishingIdeal (LogKS.interior TF.Y).compl) U)
      (Θ : Matrix (Fin n) (Fin n) Γ(TF.Y.X, U.1)), LogKS.IsKS TF.Y.t (LogKS.interior TF.Y) U v D.1 Θ →
    ∀ (K : Type) [Field K] [Algebra c.F K] (P : FrPt Xo c K) (hU : ⊤ ≤ (frX P ≫ TF.Y.j) ⁻¹ᵁ U.1),
      IsBaseFrame TF U e v P hU →
    ∀ (y' : Sp (DualNumber K) ⟶ Xo.XF c) (hU' : ⊤ ≤ (y' ≫ TF.Y.j) ⁻¹ᵁ U.1),
      y' ≫ pullback.snd _ _ = spMap (algebraMap c.F (DualNumber K)) →
      (∀ r, ev (y' ≫ TF.Y.j) U.1 hU' r = TrivSqZeroExt.inl (ev (frX P ≫ TF.Y.j) U.1 hU r) +
        TrivSqZeroExt.inr (ev (frX P ≫ TF.Y.j) U.1 hU (D.1 r))) →
      FlagTan.IsKS (psiSet H) P (y' ≫ pullback.fst _ _) fun k =>
        (s : K) * ev (frX P ≫ TF.Y.j) U.1 hU (Θ (e ⟨k.1.1, k.2.2⟩) (e ⟨conjEmb k.1.1, k.2.1⟩))
def logDet {R : Type} [CommRing R] {m : ℕ} (b : Fin m → Derivation ℤ R R) (x : Fin m → R) : R :=
  (Matrix.of fun i j => b j (x i)).det
end GlobalTheory.LogPole


