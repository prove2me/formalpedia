-- Prove2me | Definitions.hex_30.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormConsMul
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormConsMul
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T10:48:49.193995+00:00
-- url     : https://prove2.me/theorems/30c4e6eb-a175-5e08-be75-8161661bbdb6
-- title:
--   Form Cons Mul
-- statement:
--   Definitions and structural lemmas for Form Cons Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormConsMul.lean

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT CrystallineSemistableComparison.Onto
noncomputable section
namespace GlobalTheory.CompanionTheory.RelKill
section Abs
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
  {F₁ F₂ F₃ : C ⥤ ModuleCat.{0} R}
def pairU (P : CH.Pairing F₁ F₂ F₃) (W : ObjectProperty C) :
    CH.Pairing (W.ι ⋙ F₁) (W.ι ⋙ F₂) (W.ι ⋙ F₃) :=
  ⟨fun T => P.μ T.obj, fun φ => P.nat φ.hom⟩
def incl (F : C ⥤ ModuleCat.{0} R) (W : ObjectProperty C) {Q : ObjectProperty C} (hQ : Cosieve Q) :
    Cx.Hom (RC F W hQ) (CH.cx (W.ι ⋙ F)) (RingHom.id R) :=
  ⟨fun n => Submodule.subtype _, fun _ _ => rfl⟩
theorem cup_mem_rel (P : CH.Pairing F₁ F₂ F₃) (W : ObjectProperty C) {Q : ObjectProperty C} (hQ : Cosieve Q)
    {p n m : ℕ} (h : p + n = m) (b : CH.Cn (W.ι ⋙ F₁) p) (x : (RC F₂ W hQ).X n) :
    (pairU P W).cupC h b x.1 ∈ relS (W.ι ⋙ F₃) (fun T => Q T.obj) m := by
  intro s hs
  have hx : x.1 ((CH.back_mono h).functor ⋙ s) = 0 :=
    x.2 _ (cosieve_res hQ W (s.map (homOfLE (Fin.zero_le _))) hs)
  change (pairU P W).μ _ _ (CH.term (W.ι ⋙ F₂) s x.1 (CH.back h) (CH.back_mono h)) = 0
  unfold CH.term
  rw [hx, map_zero, map_zero]
def relCup (P : CH.Pairing F₁ F₂ F₃) (W : ObjectProperty C) {Q : ObjectProperty C} (hQ : Cosieve Q)
    {p n m : ℕ} (h : p + n = m) (b : CH.Cn (W.ι ⋙ F₁) p) : (RC F₂ W hQ).X n →ₗ[R] (RC F₃ W hQ).X m :=
  (((pairU P W).cupC h b).comp (Submodule.subtype _)).codRestrict _ fun x => cup_mem_rel P W hQ h b x
end Abs
section Cone
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
  {F₁ F₂ F₃ : C ⥤ ModuleCat.{0} R} {ι : Type} [DecidableEq ι]
theorem capU_le (U : ι → ObjectProperty C) (S : Finset ι) {α : ι} (hα : α ∈ S) : capU U S ≤ U α :=
  fun _ h => h.2 α hα
def rhoS (P : CH.Pairing F₁ F₂ F₃) (U : ι → ObjectProperty C) {Q : ObjectProperty C} (hQ : Cosieve Q)
    (r : CH.Cn F₁ 2) (S : Finset ι) (n : ℕ) :
    ((covSy F₂ U hQ).K S).X n →ₗ[R] ((covSy F₃ U hQ).K S).X (n + 2) :=
  relCup P (capU U S) hQ (by omega : 2 + n = n + 2) ((CH.Mor.restrict F₁ (capU U S).ι).pullC 2 r)
def etaS (P : CH.Pairing F₁ F₂ F₃) (U : ι → ObjectProperty C) {Q : ObjectProperty C} (hQ : Cosieve Q)
    (β : ∀ α, CH.Cn ((U α).ι ⋙ F₁) 1) (α : ι) (S : Finset ι) (hS : α ∈ S) (n : ℕ) :
    ((covSy F₂ U hQ).K S).X n →ₗ[R] ((covSy F₃ U hQ).K S).X (n + 1) :=
  relCup P (capU U S) hQ (by omega : 1 + n = n + 1) ((resU F₁ (capU_le U S hS)).pullC 1 (β α))
end Cone
section Top
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
end Top
section Forms
variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
end Forms
section abelian₂
variable {K : Type} [CommRing K]
variable {A : Type} [CommRing A] [Algebra K A]
end abelian₂
end GlobalTheory.CompanionTheory.RelKill


