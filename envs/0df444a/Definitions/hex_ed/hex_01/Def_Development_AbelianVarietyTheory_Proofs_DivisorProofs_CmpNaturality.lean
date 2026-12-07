-- Prove2me | Definitions.hex_ed.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmpNaturality
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmpNaturality
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:23:56.131983+00:00
-- url     : https://prove2.me/theorems/ed017fee-348f-562a-89c4-3de2752cc824
-- title:
--   Cmp Naturality
-- statement:
--   Definitions and structural lemmas for Cmp Naturality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmpNaturality.lean

import Mathlib
import Definitions.hex_4a.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoGenResMapSmulHom
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_5d.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsoOfEqualSublinesShortExact
import Definitions.hex_8a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveOfFrames
import Definitions.hex_1a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagExtensionOfSubbundle
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.VB
namespace GlobalTheory.LineQuot
variable {S T Y B : Scheme.{0}}
def cmp (g' : T ⟶ Y) (π : Y ⟶ B) {g : T ⟶ B} (w : g' ≫ π = g) :
    Scheme.Modules.pullback π ⋙ Scheme.Modules.pullback g' ≅ Scheme.Modules.pullback g :=
  Scheme.Modules.pullbackComp g' π ≪≫ Scheme.Modules.pullbackCongr w
def IsLineQuot (π : Y ⟶ B) (E : B.Modules) {Q : Y.Modules} (p : (Scheme.Modules.pullback π).obj E ⟶ Q) : Prop :=
  IsVB Q 1 ∧ Epi p ∧ ∀ (T : Scheme.{0}) (g : T ⟶ B) (Q' : T.Modules) (p' : (Scheme.Modules.pullback g).obj E ⟶ Q'),
    IsVB Q' 1 → Epi p' → ∃! g' : T ⟶ Y, ∃ (w : g' ≫ π = g) (e : (Scheme.Modules.pullback g').obj Q ⟶ Q'),
      (Scheme.Modules.pullback g').map p ≫ e = (cmp g' π w).hom.app E ≫ p'
variable {R : Type} [CommRing R] {N : ℕ} {L Q : T.Modules}
def Rel (φ : T ⟶ PSpace R N) (s : Fin (N + 1) → (L ⟶ Q)) : Prop :=
  ∀ (i j : Fin (N + 1)) (W : T.Opens) (h : W ≤ φ ⁻¹ᵁ ProjSpace.chart R N i) (t : Γ(L, W)),
    (s j).app W t = ProjSpace.pullRatio φ W i h j • (s i).app W t
def Gen {ι : Type} (s : ι → (L ⟶ Q)) : Prop :=
  ∀ x : T, ∃ (j : ι) (W : T.Opens), x ∈ W ∧ ∀ V : T.Opens, V ≤ W → Function.Bijective ((s j).app V)
def JointEpi {ι : Type} (s : ι → (L ⟶ Q)) : Prop :=
  ∀ (Z : T.Modules) (a : Q ⟶ Z), (∀ j, s j ≫ a = 0) → a = 0
end GlobalTheory.LineQuot
end


