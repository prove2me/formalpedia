-- Prove2me | solution 1 for GlobalTheory.SupEq.oneT_smul_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:41:17.623165+00:00
-- url     : https://prove2.me/submissions/970e89ef-c440-47c7-9f47-215c45cd8e00

import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_32.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedFormSupLatticeFullGroupStableOfEqRational
import Theorems.hex_3d.hex_b5.Thm_GlobalTheory_SupEq_oneT_smul
import Theorems.hex_73.hex_53.Thm_Formalism_FrobeniusOrbits_DiscrB_rdF
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SupEq
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} [NumberField what₂.LL] [StarRing what₂.LL]
  {LL0 : IntermediateField ℚ what₂.LL} {N : NData R H what₂} {tw : NTw R H what₂ LL0 N} (S : NX.RatDat tw)
open NX
variable (i : tw.Tw) (j : ℕ) (b : Bool)
namespace GlobalTheory.SupEq
theorem _root_.solution (c : 𝓞 S.Ks) (y : S.WL j) (h : y ∈ (S.A j).WK) (h' : c • y ∈ (S.A j).WK) (o : tw.O i)
    (ho : algebraMap (tw.O i) (FractionRing (tw.O i)) o = (ιK S i b (c : S.Ks) : KB S i b)) :
    oneT S i j b (mkF S j (c • y) h') = o • oneT S i j b (mkF S j y h) := by
  have h1 : (mkF S j (c • y) h') = (c : S.Ks) • (mkF S j y h) :=
    Subtype.ext (algebraMap_smul S.Ks c y).symm
  have ho' : algebraMap (tw.O i) (FractionRing (tw.O i)) o = rdF S i b (c : S.Ks) := ho
  rw [h1, oneT_smul, ← ho', algebraMap_smul]
end GlobalTheory.SupEq
