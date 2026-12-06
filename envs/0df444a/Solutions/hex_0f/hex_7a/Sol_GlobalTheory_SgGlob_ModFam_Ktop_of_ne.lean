-- Prove2me | solution 1 for GlobalTheory.SgGlob.ModFam.Ktop_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:27:38.214948+00:00
-- url     : https://prove2.me/submissions/45ac588e-7dc4-485b-a4d7-b7c0fba89e42

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_6e.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FractionFieldToGenericStalkAlgebraMapEq
import Theorems.hex_fe.hex_d3.Thm_GlobalTheory_SgGlob_KtopLoc_last_one
import Theorems.hex_42.hex_95.Thm_GlobalTheory_SgGlob_ModFam_blocksMod_concat
import Theorems.hex_98.hex_6f.Thm_GlobalTheory_SgGlob_ModFam_nonempty_place
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open ValuativeRel IsDedekindDomain NumberField ComplexConjugate Formalism.MainNotions.S.Loc
open scoped Classical
namespace GlobalTheory.SgGlob
namespace ModFam
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {g₁ g₂ : ℕ} (X : ModFam F E sig g₁ g₂)
include X
end ModFam
end GlobalTheory.SgGlob
end
end
section
noncomputable section
open ValuativeRel IsDedekindDomain NumberField ComplexConjugate Formalism.MainNotions.S.Loc
open scoped Classical
namespace GlobalTheory.SgGlob
namespace ModFam
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {g₁ g₂ : ℕ} (X : ModFam F E sig g₁ g₂)
end ModFam
end GlobalTheory.SgGlob
end
end
section
noncomputable section
open ValuativeRel IsDedekindDomain NumberField ComplexConjugate Formalism.MainNotions.S.Loc
open scoped Classical
namespace GlobalTheory.SgGlob
namespace ModFam
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {g₁ g₂ : ℕ} (X : ModFam F E sig g₁ g₂)
end ModFam
end GlobalTheory.SgGlob
end
end
section
noncomputable section
open ValuativeRel IsDedekindDomain NumberField ComplexConjugate Formalism.MainNotions.S.Loc
open scoped Classical
namespace GlobalTheory.SgGlob
namespace ModFam
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {g₁ g₂ : ℕ} (X : ModFam F E sig g₁ g₂)
end ModFam
end GlobalTheory.SgGlob
end
end
section
noncomputable section
open ValuativeRel IsDedekindDomain NumberField ComplexConjugate Formalism.MainNotions.S.Loc
open scoped Classical
namespace GlobalTheory.SgGlob
namespace ModFam
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {g₁ g₂ : ℕ} (X : ModFam F E sig g₁ g₂)
end ModFam
end GlobalTheory.SgGlob
end
end
section
noncomputable section
open ValuativeRel IsDedekindDomain NumberField ComplexConjugate Formalism.MainNotions.S.Loc
open scoped Classical
namespace GlobalTheory.SgGlob
namespace ModFam
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {g₁ g₂ : ℕ} (X : ModFam F E sig g₁ g₂)
end ModFam
end GlobalTheory.SgGlob
end
end
section
noncomputable section
open ValuativeRel IsDedekindDomain NumberField ComplexConjugate Formalism.MainNotions.S.Loc
open scoped Classical
namespace GlobalTheory.SgGlob
namespace ModFam
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {g₁ g₂ : ℕ} (X : ModFam F E sig g₁ g₂)
end ModFam
end GlobalTheory.SgGlob
end
end
section
noncomputable section
open ValuativeRel IsDedekindDomain NumberField ComplexConjugate Formalism.MainNotions.S.Loc
open scoped Classical
namespace GlobalTheory.SgGlob
namespace ModFam
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {g₁ g₂ : ℕ} (X : ModFam F E sig g₁ g₂)
end ModFam
end GlobalTheory.SgGlob
end
end
section
noncomputable section
open ValuativeRel IsDedekindDomain NumberField ComplexConjugate Formalism.MainNotions.S.Loc
open scoped Classical
namespace GlobalTheory.SgGlob
namespace ModFam
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {g₁ g₂ : ℕ} (X : ModFam F E sig g₁ g₂)
theorem tmod_injective (ν : ℤ) (s : ℕ) (p : HeightOneSpectrum (𝓞 F)) : Function.Injective (X.tmod ν s p) := by
  haveI : Nontrivial (X.A p).Ep :=
    Module.nontrivial_of_finrank_pos (R := (X.A p).Fp) (by rw [(X.A p).rank]; norm_num)
  intro t t' h
  rw [tmod_eq, tmod_eq] at h
  exact (X.A p).ιE.injective ((IsUnit.of_mul_eq_one _ (X.tfac_mul ν s p)).mul_left_cancel h)
end ModFam
end GlobalTheory.SgGlob
end
end
section
noncomputable section
open ValuativeRel IsDedekindDomain NumberField ComplexConjugate Formalism.MainNotions.S.Loc
open scoped Classical
namespace GlobalTheory.SgGlob
namespace ModFam
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {g₁ g₂ : ℕ} (X : ModFam F E sig g₁ g₂)
theorem tmodU_injective (ν : ℤ) (s : ℕ) (p : HeightOneSpectrum (𝓞 F)) : Function.Injective (X.tmodU ν s p) := by
  intro t t' h
  apply Units.ext
  apply X.tmod_injective ν s p
  rw [← coe_tmodU, ← coe_tmodU, h]
end ModFam
end GlobalTheory.SgGlob
end
end
section
noncomputable section
open ValuativeRel IsDedekindDomain NumberField ComplexConjugate Formalism.MainNotions.S.Loc
open scoped Classical
namespace GlobalTheory.SgGlob
namespace ModFam
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {g₁ g₂ : ℕ} (X : ModFam F E sig g₁ g₂)
theorem KtopLoc_ptMod_last_one (r : ℕ) (p : HeightOneSpectrum (𝓞 F)) (τ : (X.A p).Ep) {w w' : Pt E (r + 1)}
    {h h' : Pt E r} {t t' : Eˣ} (hw : w.blocks = h.blocks ++ [(t, 1)]) (hw' : w'.blocks = h'.blocks ++ [(t', 1)]) :
    KtopLoc (X.M p) τ (X.ptMod r p w) (X.ptMod r p w') =
      if t = t' then (X.M p).CuspSpanExtension (X.tmod (nu r r 1) 1 p t - τ) (X.ptMod r p h) (X.ptMod r p h') else 0 := by
  have key : ∀ {w : Pt E (r + 1)} {h : Pt E r} {t : Eˣ}, w.blocks = h.blocks ++ [(t, 1)] →
      (X.ptMod r p w).blocks = (X.ptMod r p h).blocks ++ [(X.tmodU (nu r r 1) 1 p t, 1)] := by
    intro w h t hw
    change X.blocksMod r p w.blocks = _
    rw [hw, blocksMod_concat, h.size]
    rfl
  rw [KtopLoc_last_one _ _ (key hw) (key hw'), coe_tmodU]
  simp only [(X.tmodU_injective _ _ p).eq_iff]
end ModFam
end GlobalTheory.SgGlob
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsDedekindDomain NumberField ComplexConjugate Formalism.MainNotions.S.Loc
open scoped Classical
open GlobalTheory GlobalTheory.SgGlob
open GlobalTheory.SgGlob.ModFam
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {g₁ g₂ : ℕ} (X : ModFam F E sig g₁ g₂)
theorem solution (r : ℕ) (T T' : F) {w w' : Pt E (r + 1)} {h h' : Pt E r} {t t' : Eˣ}
    (hw : w.blocks = h.blocks ++ [(t, 1)]) (hw' : w'.blocks = h'.blocks ++ [(t', 1)]) (hne : t ≠ t') :
    X.Ktop r T T' w w' = 0 := by
  obtain ⟨p⟩ := nonempty_place (F := F)
  exact if_pos ⟨p, by rw [X.KtopLoc_ptMod_last_one r p _ hw hw', if_neg hne]⟩
