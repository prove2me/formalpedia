-- Prove2me | Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDetProdConstAt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDetProdConstAt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T22:37:13.615491+00:00
-- url     : https://prove2.me/theorems/8ff0e1e4-8b67-5fd1-bb7b-e6b588703665
-- title:
--   Is Det Prod Const At
-- statement:
--   Definitions and structural lemmas for Is Det Prod Const At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsDetProdConstAt.lean

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil
namespace GlobalTheory.ThK.DetProd
section Local
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def twoDet (x x' : ℕ) (χ₁ χ₂ : kˣ →* ℂˣ) : Levi k (fun a : Fin 2 => Fin (![x, x'] a)) →* ℂˣ :=
  (detChar _ χ₁).comp (Pi.evalMonoidHom (fun a : Fin 2 => GL (Fin (![x, x'] a)) k) 0) *
    (detChar _ χ₂).comp (Pi.evalMonoidHom (fun a : Fin 2 => GL (Fin (![x, x'] a)) k) 1)
def IsDetProdConst {n : ℕ} (x x' : ℕ) (χ₁ χ₂ : kˣ →* ℂˣ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin n) k) V) : Prop :=
  ∃ e : (Σ a : Fin 2, Fin (![x, x'] a)) ≃ Fin n, IsSubquotient π (parInd e (ofChar (twoDet x x' χ₁ χ₂)))
def RatioGap (χ₁ χ₂ : kˣ →* ℂˣ) : Prop :=
  ∃ c : ℝ, 1 < |c| ∧ ∀ y : kˣ, ‖((χ₁ y : ℂˣ) : ℂ) / ((χ₂ y : ℂˣ) : ℂ)‖ = nabs k y ^ c
end Local
section Place
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E]
def IsUnramAt (w : HeightOneSpectrum (𝓞 E)) (χ : (w.adicCompletion E)ˣ →* ℂˣ) : Prop := IsUnram χ
def IsDetProdConstAt (w : HeightOneSpectrum (𝓞 E)) {n : ℕ} (x x' : ℕ) (χ₁ χ₂ : (w.adicCompletion E)ˣ →* ℂˣ) {V : Type}
    [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) (w.adicCompletion E)) V) : Prop :=
  IsDetProdConst x x' χ₁ χ₂ π
def RatioGapAt (w : HeightOneSpectrum (𝓞 E)) (χ₁ χ₂ : (w.adicCompletion E)ˣ →* ℂˣ) : Prop := RatioGap χ₁ χ₂
end Place
end GlobalTheory.ThK.DetProd


