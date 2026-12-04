-- Prove2me | Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
-- name    : Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T07:09:41.395674+00:00
-- url     : https://prove2.me/theorems/a5f511e8-46b6-5bfe-b0ad-5e62f791d6f2
-- title:
--   Dict Inf
-- statement:
--   Definitions and structural lemmas for Dict Inf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinContinuation/DictInf.lean

import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_2a.hex_4b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_AdelicHomeomorphisms_IsTopologicalGroupG2
import Definitions.hex_46.hex_c2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_SiegelGrowthForms_IsGrowFormEvAt
import Definitions.hex_ab.hex_79.Def_GroundTheory_IdeleRoots_TorusPowers_HeckeTensor
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_24.hex_fa.Thm_GlobalTheory_ThK_Dbl_An_BC_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.RgEis
open scoped TensorProduct NNReal Matrix NumberField.AdeleRing
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GroundTheory.Global GroundTheory.Global.AdeleBaseChange in

def eqv : AE F E ≃+* 𝔸[E] := (GroundTheory.BlockD.ThmBHecke.adeleEquiv F E).toRingEquiv
variable {F E}
def adCM (σ : E →ₐ[F] E) (χ : Chr F E) : Ad E (AE F E) where
  i := inclR (F := F) (AF F)
  σ := (cA σ).toRingHom
  O := (intAd E).comap (eqv F E).toRingHom
  W := InfinitePlace E
  φ w := ((adStd E).φ w).comp (eqv F E).toRingHom
  lg x := (adStd E).lg (Units.map (eqv F E).toRingHom.toMonoidHom x)
  χ := χ
def ForCM (Q : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E],
    (E →ₐ[F] E) → Chr F E → Prop) : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (χ : Chr F E) (c : ℕ),
    IsCMExt F E σ → Algebra.Unramified (𝓞 F) (𝓞 E) → IsHecke F E χ →
    ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range χ c → Q σ χ
def Dict : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E],
    Continuous (eqv F E) ∧ Continuous (eqv F E).symm ∧ (∀ x : E, eqv F E (inclR (F := F) (AF F) x) = algebraMap E 𝔸[E] x) ∧
    (∀ z : AE F E, eqv F E z ∈ intAd E ↔ finOne F • z ∈ intHat F E) ∧
    (∀ x : (AE F E)ˣ, (GroundTheory.Global.IdeleGroup.ideleModule E (Units.map (eqv F E).toRingHom.toMonoidHom x) : ℝ) = absE F E x)
def DictInf : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    (∀ (w : InfinitePlace E) (z : AE F E), (adStd E).φ w (eqv F E (cA σ z)) = starRingEnd ℂ ((adStd E).φ w (eqv F E z))) ∧
    ∀ τ : ∀ w : InfinitePlace F, EmbOver E w,
      (∀ w, ∃ w' : InfinitePlace E, (∀ z, piInf (τ w) z = (adStd E).φ w' (eqv F E z)) ∨
        ∀ z, piInf (τ w) z = starRingEnd ℂ ((adStd E).φ w' (eqv F E z))) ∧
      ∀ w' : InfinitePlace E, ∃ w, (∀ z, piInf (τ w) z = (adStd E).φ w' (eqv F E z)) ∨
        ∀ z, piInf (τ w) z = starRingEnd ℂ ((adStd E).φ w' (eqv F E z))
def CMGood : Prop := ForCM fun σ χ => (adCM σ χ).Good
def CMMir : Prop := ForCM fun σ χ => (adCM σ χ).MirGL
def SgOne : Prop := ForCM fun σ χ => ∀ (ε : ℤˣ) (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = 1 → (adCM σ χ).Sg ε ι
def SgAll : Prop := ForCM fun σ χ => ∀ (ε : ℤˣ) (ι : Type) [Fintype ι] [DecidableEq ι], 1 ≤ Fintype.card ι → (adCM σ χ).Sg ε ι
end PositivityTheory.RgEis


