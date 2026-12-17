-- Prove2me | Definitions.hex_89.hex_6b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchS
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchS
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:07:52.470763+00:00
-- url     : https://prove2.me/theorems/896b67b2-c6b7-5035-9b38-e669cd27a244
-- title:
--   Match S
-- statement:
--   Definitions and structural lemmas for Match S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/MatchS.lean

import Definitions.hex_d3.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviOf
import Definitions.hex_dc.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_SymIdx
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcN.F2
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Rg.BcB.F.MS
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n a b : ℕ}
def gpow {w : Pl E} (f : GLw n w → ℂ) : ℕ → GLw n w → ℂ
  | 0 => f
  | N + 1 => gconv f (gpow f N)
def mpow {w : Pl E} (X : Finset (GLw n w)) (Φ : GLw n w → GLw n w → GLw a w × GLw b w → ℂ) :
    ℕ → GLw n w → GLw n w → GLw a w × GLw b w → ℂ
  | 0 => Φ
  | N + 1 => fun x z m => ((X.card : ℂ))⁻¹ * ∑ y ∈ X, mconv (Φ x y) (mpow X Φ N y z) m
def splitPlaceMackeyTraceTwist (h : a + b = n) (w : Pl E) (μ : (w.adicCompletion E)ˣ →* ℂˣ) (X : Finset (GLw n w)) (f : GLw n w → ℂ) (N : ℕ)
    (m : GLw a w × GLw b w) : ℂ :=
  (μ ((-1) ^ (a * b) * GeneralLinearGroup.det m.1 ^ b * GeneralLinearGroup.det m.2 ^ a) : ℂ) *
    (((X.card : ℂ))⁻¹ * ∑ x ∈ X, mpow X (phi3 h w f) N x x m)
def SplitPlaceConstantTermPowers : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n a b : ℕ) (h : a + b = n) (w : Pl E)
    (K' : Subgroup (GLw n w)), IsOpen (K' : Set (GLw n w)) → K' ≤ GlobalTheory.LFun.KGL w n →
    (∀ k ∈ GlobalTheory.LFun.KGL w n, ∀ k' ∈ K', k * k' * k⁻¹ ∈ K') →
    ∀ X : Finset (GLw n w), (∀ x ∈ X, x ∈ GlobalTheory.LFun.KGL w n) → (∀ k ∈ GlobalTheory.LFun.KGL w n, ∃! x ∈ X, x⁻¹ * k ∈ K') →
    ∀ f : GLw n w → ℂ, IsHk K' f → ∀ (N : ℕ) (m : GLw a w × GLw b w),
      ct h w (gpow f N) m = ((X.card : ℂ))⁻¹ * ∑ x ∈ X, mpow X (phi3 h w f) N x x m
def MatchSplitPlace : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ (n a : ℕ) (w : Pl E), IsSplitAt w →
    (∀ g : GLw n w, g ∈ UL n w) → ∀ (μ : (w.adicCompletion E)ˣ →* ℂˣ) (K' : Subgroup (GLw n w)),
    IsOpen (K' : Set (GLw n w)) → K' ≤ GlobalTheory.LFun.KGL w n → (∀ k ∈ GlobalTheory.LFun.KGL w n, ∀ k' ∈ K', k * k' * k⁻¹ ∈ K') →
    IsLevel (MonoidHom.id _) (KL n w) (K'.subgroupOf (UL n w)) →
    ∀ X : Finset (GLw n w), (∀ x ∈ X, x ∈ GlobalTheory.LFun.KGL w n) → (∀ k ∈ GlobalTheory.LFun.KGL w n, ∃! x ∈ X, x⁻¹ * k ∈ K') →
    ∀ f : GLw n w → ℂ, IsHk K' f → ∀ (ha : a ≤ n) (N : ℕ),
      Match n a (n - a) w μ (fun u : UL n w => gpow f N (u : GLw n w)) (splitPlaceMackeyTraceTwist (Nat.add_sub_cancel' ha) w μ X f N)
end PositivityTheory.Rg.BcB.F.MS
end


