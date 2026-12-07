-- Prove2me | Definitions.hex_6f.hex_07.Def_Development_WeilBound_ThetaLifts_SmallCones_KerPol
-- name    : Development_WeilBound_ThetaLifts_SmallCones_KerPol
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:11:50.886617+00:00
-- url     : https://prove2.me/theorems/6f0733d4-b78c-5030-8031-8954dd5e8806
-- title:
--   Ker Pol
-- statement:
--   Definitions and structural lemmas for Ker Pol, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/KerPol.lean

import Definitions.hex_c8.hex_22.Def_Development_WeilBound_ThetaLifts_SmallCones_KerGeo
import Definitions.hex_20.hex_21.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MCSpan
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PositivityTheory.ThKCT.Ker
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.Mix
open GlobalTheory.Doubling (absE)
open Matrix (vecMulVec)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d n₁ d₁ m : ℕ} {B : Base F E} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
def vL (n : ℕ) (b : Fin d → E) : (Fin n → E) →ₗ[E] Matrix (Fin n) (Fin d) E where
  toFun x := vecMulVec x b
  map_add' x y := Matrix.add_vecMulVec _ _ _
  map_smul' a x := Matrix.smul_vecMulVec _ _ _
def vR (d : ℕ) (a : Fin n → E) : (Fin d → E) →ₗ[E] Matrix (Fin n) (Fin d) E where
  toFun y := vecMulVec a y
  map_add' x y := Matrix.vecMulVec_add _ _ _
  map_smul' c x := Matrix.vecMulVec_smul _ _ _
def vA (a : Fin n → E) (b : Fin d → E) (ι' : Matrix (Fin d) (Fin d₁) E) : ((Fin n → E) × (Fin d₁ → E)) →ₗ[E] Matrix (Fin n) (Fin d) E :=
  (vL n b).coprod ((vR d a).comp ι'.mulVecLin)
def vB (a : Fin n → E) (b : Fin d → E) (ι : Matrix (Fin n) (Fin n₁) E) : ((Fin d → E) × (Fin n₁ → E)) →ₗ[E] Matrix (Fin n) (Fin d) E :=
  (vR d a).coprod ((vL n b).comp ι.mulVecLin)
def isoX (d : ℕ) (H : Plane E n n₁) : Set (Ten F E n d) := {u | ∃ z, u = vecMulVec (incV F H.x) z}
def sumA (H : Plane E n n₁) (H' : Plane E d d₁) : Set (Ten F E n d) :=
  {u | ∃ y z, u = vecMulVec y (incV F H'.x) + vecMulVec (incV F H.x) (incM F H'.ι *ᵥ z)}
def sumB (H : Plane E n n₁) (H' : Plane E d d₁) : Set (Ten F E n d) :=
  {u | ∃ z y, u = vecMulVec (incV F H.x) z + vecMulVec (incM F H.ι *ᵥ y) (incV F H'.x)}
variable (σ X W X₁ W₁) in

def PolT {T : Type} [AddCommGroup T] [Module E T] [Module F T] (ι : Matrix (Fin n) (Fin n₁) E) (ι' : Matrix (Fin d) (Fin d₁) E)
    (I : Set (Ten F E n d)) (U : T →ₗ[E] Matrix (Fin n) (Fin d) E) : Prop :=
  ∃ (m : ℕ) (b : Module.Basis (Fin m) F T) (z : Fin m → Matrix (Fin n) (Fin d) E), Polar σ X W X₁ W₁ ι ι' I (fun j => U (b j)) z
variable {H : Plane E n n₁} {H' : Plane E d d₁} {ε ε' : ℤ}
variable {M : Model σ X W} {M₁ : Model σ X₁ W₁} {e : Fn F n d →ₗ[ℂ] Fn F n₁ d₁}
section T
variable {T : Type} [AddCommGroup T] [Module E T] [Module F T] [IsScalarTower F E T] {ι : Matrix (Fin n) (Fin n₁) E}
  {ι' : Matrix (Fin d) (Fin d₁) E} {I : Set (Ten F E n d)} {U : T →ₗ[E] Matrix (Fin n) (Fin d) E}
end T
end PositivityTheory.ThKCT.Ker
end


