-- Prove2me | Definitions.hex_4a.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MiPinnedWithFinIff
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_MiPinnedWithFinIff
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T06:42:30.89378+00:00
-- url     : https://prove2.me/theorems/4a4c26eb-e1fe-56cb-8530-81122ecc09de
-- title:
--   Mi Pinned With Fin Iff
-- statement:
--   Definitions and structural lemmas for Mi Pinned With Fin Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/MiPinnedWithFinIff.lean

import Mathlib
import Definitions.hex_1d.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_SpectralTiesReal
import Definitions.hex_f6.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ColDict
import Definitions.hex_17.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowDict
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_cd.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnfoldingConstantsPos
import Definitions.hex_d7.hex_91.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StepsOnto
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_53.hex_1e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_reindex
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_21.hex_95.Thm_Formalism_L2_Forms_Joint_to0
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_99.hex_56.Thm_Formalism_MainNotions_S_ThB_LocOk_to0
import Theorems.hex_9a.hex_7e.Thm_Formalism_MainNotions_S_ThB_StdHyp_to0
import Theorems.hex_a9.hex_18.Thm_Formalism_MainNotions_S_TieN_JtOrbOKN_ok
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_97.hex_0b.Thm_GlobalTheory_GalTheta_Period_period
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex
import Theorems.hex_fc.hex_a0.Thm_PI_WeylForKWork_DimensionInduction_into

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option genSizeOfSpec false
set_option genInjectivity false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.L2.SG.PackageTie2 Formalism.L2.SG.SpectralTiesReal
open scoped TensorProduct
namespace GlobalTheory.Core.Rk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
structure Link (D : D7) (u : D.what₂.Word) (W : Tower D) where

  P : W.Lv

  eT : (D.mem u).P.Mt →ₗ[ℂ] W.CXP P
  eT_onto : Function.Surjective eT

  jE : W.CP P 0 →ₗ⋆[ℂ] D.s.HH
  jE_onto : Function.Surjective jE

  Θ : Desc D u
  Θ_eq : ∀ F, ∃ T₀ : W.CP P 0, W.IsDn (eT F) T₀ ∧ Θ F = jE T₀
namespace Link
variable {D : D7} {u : D.what₂.Word} {W : Tower D} (L : Link D u W)
open Classical in

def TopPin {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i} (Tf : Formalism.L2.Forms.FormsTiedSym D u Ch chOf) : Prop :=
  ∃ J : SmT W.MX →ₗ[ℂ] (Formalism.L2.Forms.FrP D → ℂ), Function.Injective J ∧
    (∀ v, J v ∈ Formalism.L2.Forms.ValC (Formalism.L2.Forms.gramC (Formalism.L2.Forms.gramP D) (Formalism.L2.Forms.embT D)) (Formalism.L2.Forms.sgT u)) ∧
    (∀ τ, ∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D D.sp.X' τ), ∀ (v : W.MX.Vec) (w : W.MX.sm τ), (w : W.MX.H τ) = W.MX.rep τ g (v τ) →
      ∀ y y' : Formalism.L2.Forms.FrP D,
        Formalism.L2.Forms.IsTr (Function.update (fun _ => 1) τ
          (g.reindex (finCongr (Formalism.L2.Forms.rankP D)) (finCongr (Formalism.L2.Forms.rankP D)))) y' y →
        J (PiTensorProduct.tprod ℂ (Function.update v τ w)) y = J (PiTensorProduct.tprod ℂ v) y') ∧
    ∀ (F : (D.mem u).P.Mt) (c : (D.fm u).clsP) (v : SmT W.MX) (h : GA D D.sp.X'), h ∈ GfC D.sp.X' →
      (∀ i j, (Formalism.UG.bc (Lev.swapAE D) (finHom D.sp.X' h)).1 i j =
        (Tf.clsP.y c).1.1 (finCongr (Formalism.L2.Forms.rankP D) i) (finCongr (Formalism.L2.Forms.rankP D) j)) →
      (L.eT F).1 v h = (Nat.card ((D.fm u).stabilizer₂ c) : ℂ) *
        (D.mem u).P.period (Tf.valP.eW.symm (Pi.single c (J v))) F
def RowPinAt (S : STies D) (hF : FinX S.Y) (v₀ : (W.MY 0).Vec) (t : GA D (Yc D 0)) : Prop :=
  (∀ τ, ‖(v₀ τ : (W.MY 0).H τ)‖ = 1) ∧ S.X.B.I = RationalEmbedding.inst D ∧
    ∃ ι : GA D (Yc D 0) ≃* S.X.B.I.GA, HEq ι (RationalEmbedding.iota D).toMulEquiv ∧ ∀ T : W.CP L.P 0,
      (((show Formalism.L2.SG.PoincareInHH.PoincareSetting.HHX S.X from (S.hI hF).eHH (L.jE T)) : Formalism.L2.SG.RowDict.L2X S.X) : S.X.B.I.GA → ℂ)
        =ᵐ[Formalism.L2.SG.RowDict.muX S.X] fun x => star (T.1 (PiTensorProduct.tprod ℂ v₀) (ι.symm x * t))
def RowPin (S : STies D) (hF : FinX S.Y) : Prop := ∃ v₀ t, L.RowPinAt S hF v₀ t
def RowPinE (S : STies D) (hF : FinX S.Y) : Prop := (∀ x : S.X.B.I.E, HEq (S.X.ιE x) x) ∧ L.RowPin S hF
end Link
structure STrue0 (D : D7) (F₀ : ∀ u, Formalism.L2.Forms.Forms0 D u) extends STies D where
  tr : ∀ u, Formalism.L2.SG.ColDict.Transport X u (F₀ u)
  into : ∀ u, Formalism.L2.SG.ColDict.ColDictInto X (tr u) Y.hK
  bij : ∀ u, Formalism.L2.SG.ColDict.ColDictBij X (tr u) Y.hK
  lev : ∀ u, Formalism.L2.SG.ColDict.LevelMatch X (tr u) Y.hK
  colPin : ∀ (hF : FinX Y) (u : D.what₂.Word) (x : D.s.Cu u),
    Formalism.L2.SG.ColDict.colDict X (tr u) Y.hK (into u) (bij u) ((hI hF).eCu u x) = D.s_Cu u x
  inst : X.B.I = RationalEmbedding.inst D
  locTied : Formalism.L2.SG.Pf.LocCP.LocTied D

  pin : ∀ x : X.B.I.E, HEq (X.ιE x) x
structure STrue (D : D7) (F₀ : ∀ u, Formalism.L2.Forms.Forms0 D u) extends STies D where

  hF : FinX Y
  tr : ∀ u, Formalism.L2.SG.ColDict.Transport X u (F₀ u)
  into : ∀ u, Formalism.L2.SG.ColDict.ColDictInto X (tr u) Y.hK
  bij : ∀ u, Formalism.L2.SG.ColDict.ColDictBij X (tr u) Y.hK
  lev : ∀ u, Formalism.L2.SG.ColDict.LevelMatch X (tr u) Y.hK
  colPin : ∀ (u : D.what₂.Word) (x : D.s.Cu u),
    Formalism.L2.SG.ColDict.colDict X (tr u) Y.hK (into u) (bij u) ((hI hF).eCu u x) = D.s_Cu u x
  inst : X.B.I = RationalEmbedding.inst D
  locTied : Formalism.L2.SG.Pf.LocCP.LocTied D

  pin : ∀ x : X.B.I.E, HEq (X.ιE x) x
section Bare
variable {D : D7} {F₀ : ∀ u, Formalism.L2.Forms.Forms0 D u}
def STrue.bare (S : STrue D F₀) : STrue0 D F₀ where
  toSTies := S.toSTies
  tr := S.tr
  into := S.into
  bij := S.bij
  lev := S.lev
  colPin := fun _ => S.colPin
  inst := S.inst
  locTied := S.locTied
  pin := S.pin
def STrue0.withFin (S : STrue0 D F₀) (hF : FinX S.Y) : STrue D F₀ where
  toSTies := S.toSTies
  hF := hF
  tr := S.tr
  into := S.into
  bij := S.bij
  lev := S.lev
  colPin := S.colPin hF
  inst := S.inst
  locTied := S.locTied
  pin := S.pin
def STrue.equivBare : STrue D F₀ ≃ {S : STrue0 D F₀ // FinX S.Y} where
  toFun S := ⟨S.bare, S.hF⟩
  invFun S := S.1.withFin S.2
  left_inv _ := rfl
  right_inv _ := rfl
end Bare
section Built
open GlobalTheory.Mem GlobalTheory.Mem.Col2
structure World {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (Z : TC.Later B (I.cols l)) where
  ok : I.Ok
  pins : TC.Pins B X
  C : Formalism.L2.Forms.ColsTiedSym (I.rec7 l Z)
  std : I.StdC l Z C
  S : STrue (I.rec7 l Z) fun u => (C.forms u).to0
def TrueD (D : D7) : Prop :=
  ∃ (B : Base) (X : PreX B.toPre) (I : TC B X) (l : I.Laws) (Z : TC.Later B (I.cols l)), D = I.rec7 l Z ∧ Nonempty (World I l Z)
structure World0 {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (Z : TC.Later B (I.cols l)) where
  ok : I.Ok
  pins : TC.Pins B X
  C : Formalism.L2.Forms.ColsTiedSym (I.rec7 l Z)
  std : I.StdC l Z C
  S : STrue0 (I.rec7 l Z) fun u => (C.forms u).to0
def IsTrueColumnDatum (D : D7) : Prop :=
  ∃ (B : Base) (X : PreX B.toPre) (I : TC B X) (l : I.Laws) (Z : TC.Later B (I.cols l)), D = I.rec7 l Z ∧ Nonempty (World0 I l Z)
section Maps
variable {B : Base} {X : PreX B.toPre} {I : TC B X} {l : I.Laws} {Z : TC.Later B (I.cols l)}
def World.bare (w : World I l Z) : World0 I l Z := ⟨w.ok, w.pins, w.C, w.std, w.S.bare⟩
def World0.withFin (w : World0 I l Z) (hF : FinX w.S.Y) : World I l Z := ⟨w.ok, w.pins, w.C, w.std, w.S.withFin hF⟩
end Maps
end Built
variable (D : D7) (u : D.what₂.Word)
def MITower : Prop := ∃ (W : Tower D) (L : Link D u W), W.Is ∧ MIMap D u L.Θ
def MIKerTower : Prop := ∃ (W : Tower D) (L : Link D u W), W.Is ∧ MIKer D u L.Θ
def OntoTower : Prop := ∀ W : Tower D, W.Is → ∀ P : W.Lv, W.Onto P
def MIPinned {B : GlobalTheory.Mem.Base} {X : GlobalTheory.Mem.PreX B.toPre} {I : GlobalTheory.Mem.Col2.TC B X} {l : I.Laws}
    {Z : GlobalTheory.Mem.Col2.TC.Later B (I.cols l)} (w : World I l Z) (u : (I.rec7 l Z).what₂.Word) : Prop :=
  ∃ (W : Tower (I.rec7 l Z)) (L : Link (I.rec7 l Z) u W), W.Is ∧ L.TopPin (w.C.forms u) ∧ L.RowPinE w.S.toSTies w.S.hF ∧
    MIMap (I.rec7 l Z) u L.Θ
def MIPinned0 {B : GlobalTheory.Mem.Base} {X : GlobalTheory.Mem.PreX B.toPre} {I : GlobalTheory.Mem.Col2.TC B X} {l : I.Laws}
    {Z : GlobalTheory.Mem.Col2.TC.Later B (I.cols l)} (w : World0 I l Z) (u : (I.rec7 l Z).what₂.Word) : Prop :=
  ∃ (W : Tower (I.rec7 l Z)) (L : Link (I.rec7 l Z) u W), W.Is ∧ L.TopPin (w.C.forms u) ∧
    (∀ hF : FinX w.S.Y, L.RowPinE w.S.toSTies hF) ∧ MIMap (I.rec7 l Z) u L.Θ
def thetaRec (V : D.what₂.EE →ₗ[ℂ] D.what₂.EE) : Desc D u :=
  D.sEE.toLinearMap ∘ₛₗ (V ∘ₗ D.iota0 ∘ₗ (D.eMt u).toLinearMap)
def RowsAll : Prop := Function.Surjective D.sEE
end GlobalTheory.Core.Rk
end


