-- Prove2me | solution 1 for GlobalTheory.RecT.Model.isRecT_of_isRec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:48:13.773669+00:00
-- url     : https://prove2.me/submissions/f105faa4-4743-4628-82a9-dc19ee08e97e

import Mathlib
import Definitions.hex_42.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RecTExists
import Definitions.hex_d1.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRecTOfIsRec
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_0e.hex_69.Thm_GlobalTheory_LocLanglands_Laws_nu_eq
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_53.hex_2b.Thm_PI_CharIdemW_central


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.GLq
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.RecT GlobalTheory.RecT.Model
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
namespace GlobalTheory.RecT.Model
theorem _root_.solution (hT : GlobalTheory.Published.DepthZeroTypeInertia) {rc : IrrGL (w.adicCompletion E) → WD h}
    (hrec : IsRec h rc) : IsRecT h rc := by
  obtain ⟨a, ha, ε, hε, H⟩ := hrec
  refine ⟨a, ha, ?_⟩
  exact
    { dim := H.dim
      one := H.one
      langlands := fun l x hx => H.langlands l x hx
      cusp := fun x hx => (H.cusp x).1 hx
      nu := fun x s => H.nu_eq x s
      absCentral := fun x ω hω σ => by rw [H.central x ω hω σ]
      twist := fun x χ hχ _ => H.twist x χ hχ
      central := fun x ω _ hω => H.central x ω hω
      dual := fun n π π' _ e => H.dual n π π' e
      inj := fun x y _ hxy => H.bij.1 hxy
      depth := fun x _ hx => (H.depth x).1 hx
      type := by
        intro E' _ _ _ _ _ _ g _ w' h'
        exact hT E E' Ω g A w h w' h' rc ⟨a, ha, ε, hε, H⟩ }
end GlobalTheory.RecT.Model
