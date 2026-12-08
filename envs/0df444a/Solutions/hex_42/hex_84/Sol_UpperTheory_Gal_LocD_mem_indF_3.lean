-- Prove2me | solution 3 for UpperTheory.Gal.LocD.mem_indF
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:18:06.822506+00:00
-- url     : https://prove2.me/submissions/9a2f8dc0-2511-459f-ab86-018e1bd023b7

import Mathlib
import Definitions.hex_3b.hex_3a.Def_GroundTheory_AutomorphicForms_WhittakerOrbit
import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Definitions.hex_93.hex_8e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalDoubleCosets_SgMemUnipB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL ValuativeRel Matrix MeasureTheory UpperTheory.ConvolutionTheory.Loc
open UpperTheory UpperTheory.Gal UpperTheory.Gal.LocD
variable {G : Type} [Group G] [TopologicalSpace G]
theorem solution {B : Subgroup G} {χ : B →* ℂˣ} {f : G → ℂ} :
    f ∈ indF B χ ↔ (∀ (b : B) (g : G), f (b * g) = (χ b : ℂ) * f g) ∧
      ∃ K : Subgroup G, IsOpen (K : Set G) ∧ ∀ k ∈ K, ∀ g : G, f (g * k) = f g := by
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
