-- Prove2me | solution 2 for GlobalTheory.PlaceInt.uu_through_moves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:30:11.373871+00:00
-- url     : https://prove2.me/submissions/c6ee2db7-8cde-46c6-976c-69fbc6970f4a

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_79.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueSymmetricTranslateOddLevel
import Definitions.hex_d8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricTranslatesMultiplicationPullbackDescrip
import Theorems.hex_9b.hex_44.Thm_GlobalTheory_PlaceInt_TwoLifts_uu_iff
import Theorems.hex_7b.hex_dc.Thm_GlobalTheory_PlaceInt_TwoLifts_triv_cast
import Theorems.hex_96.hex_63.Thm_GlobalTheory_PlaceInt_TwoLifts_act_natCast_eq
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_77.hex_73.Thm_GlobalTheory_existsUnique_moves
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (endT IsNormEnd zCast)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.PlaceInt
open TwoLifts
namespace GlobalTheory.PlaceInt
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (S : Type) [CommRing S] (x : Sp S ⟶ Xo.X) (N : ℕ), Odd N → ∀ (s : SecN Xo x 1), (∀ (x₁ x₂ : (ptO Xo x ⟶ Xo.univ.t.G)) (F), x₁ ^ (N ^ 2) = 1 → x₂ ^ (N ^ 2) = 1 → (IsUUOver Xo.univ.t.G Xo.univ.t.PP N s x₁ x₂ F ↔ ∃ F₀ F₁ : SecN Xo x (N ^ 2), Pulls Xo (N : 𝓞 E) s F₀ ∧ Moves Xo x₁ F₀ F₁ ∧ Moves Xo x₂ F₁ (sqN Xo N F))) ∧ ∀ (ok : (ptO Xo x ⟶ Xo.univ.t.G) → Prop) (t : (ptO Xo x ⟶ Xo.univ.t.G)) (F), t ^ N = 1 → IsVtOver Xo.univ.t.G Xo.univ.t.PP N ok s t F → ∃ t' : (ptO Xo x ⟶ Xo.univ.t.G), t' ^ N = t ∧ ok t' ∧ IsUUOver Xo.univ.t.G Xo.univ.t.PP N s 1 t' F := by
  intro E _ _ _ H Dw l Xo S _ x N hN s
  refine ⟨fun x₁ x₂ F h₁ h₂ => ?_, fun ok t F _ hV => ?_⟩
  · rw [uu_iff _ _ N s x₁ x₂ F ((N ^ 2 : ℕ) : ℤ) (Nat.cast_pow N 2).symm]
    unfold Pulls Moves IsSymAct sqN
    rw [act_natCast_eq]
    exact ⟨fun ⟨F₀, F₁, a, b, c⟩ => ⟨F₀, F₁, a, ⟨h₁, b⟩, h₂, c⟩,
      fun ⟨F₀, F₁, a, ⟨_, b⟩, _, c⟩ => ⟨F₀, F₁, a, b, c⟩⟩
  · obtain ⟨t', α₀, α, s₁, U, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hV
    obtain ⟨U₁, b1, b2⟩ := triv_cast Xo.univ.t.G Xo.univ.t.PP (N ^ 2) (Nat.cast_pow N 2)
      (fun G => (GlobalTheory.existsUnique_moves E H Dw l Xo S x (N ^ 2) hN.pow 1 (one_pow _) G).2.2) s₁
    exact ⟨t', a1, a2, α₀, α, s₁, s₁, U₁, U, a3, a4, a5, a6, b1, b2, a7, a8⟩
end GlobalTheory.PlaceInt
