-- Prove2me | solution 1 for GlobalTheory.HeckeFrCompare.isog_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:41:14.788984+00:00
-- url     : https://prove2.me/submissions/b444bf20-8e48-408a-a891-624ec05d0cbf

import Mathlib
import Definitions.hex_0e.hex_65.Def_Formalism_LocalToGlobal_ProjectiveLattices_HeckeFr
import Definitions.hex_e5.hex_99.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_FibrePushforward
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_11.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HkRelFrOfTransportIff
import Theorems.hex_78.hex_b0.Thm_GlobalTheory_HeckeFrCompare_over_iff
import Theorems.hex_bc.hex_bb.Thm_GlobalTheory_HeckeFrCompare_sends_unique
import Theorems.hex_6b.hex_1b.Thm_GlobalTheory_HeckeFrCompare_sends_conj_iff
import Theorems.hex_51.hex_27.Thm_GlobalTheory_HeckeFrCompare_exists_pointHom
import Theorems.hex_cb.hex_dc.Thm_GlobalTheory_HeckeFrCompare_isLinHom_of_pointHom
import Theorems.hex_7b.hex_fa.Thm_GlobalTheory_HeckeFrCompare_eta_level
import Theorems.hex_07.hex_95.Thm_GlobalTheory_HeckeFrCompare_etaA_level
import Theorems.hex_c9.hex_32.Thm_GlobalTheory_HeckeFrCompare_level_iff
import Theorems.hex_37.hex_0b.Thm_GlobalTheory_HeckeFrCompare_level_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeFrCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
namespace GlobalTheory.HeckeFrCompare
theorem _root_.solution {Ω : Type} [Field Ω] [IsAlgClosed Ω] {p : ℕ} (hp : p.Coprime l.M') (x x' : Sp Ω ⟶ Xo.X)
    (C : Subgroup (Over.mk x ⟶ Xo.univ.t.G)) (ψ : pullback Xo.univ.t.G.hom x ⟶ pullback Xo.univ.t.G.hom x') :
    (∃ ψp, IsHkIsog p x x' C ψ ψp) ↔ IsHeckeIsog p C (conj x x' ψ) := by
  have lev := fun g : (Over.mk x ⟶ Xo.univ.t.G) → (Over.mk x' ⟶ Xo.univ.t.G) =>
    level_iff Xo.univ.eta Xo.univ.eta_add l.M' eta_level hp (level_ne_zero l) (fun e => toUnit _ ≫ e)
      (fun e => toUnit _ ≫ e) g
  have levA := fun g : (Over.mk x ⟶ Xo.univ.t.G) → (Over.mk x' ⟶ Xo.univ.t.G) =>
    level_iff Xo.univ.etaA Xo.univ.etaA_add l.M' etaA_level hp (level_ne_zero l) (fun e => toUnit _ ≫ e)
      (fun e => toUnit _ ≫ e) g
  constructor
  · rintro ⟨ψp, hs, h0, hf, ha, hsurj, hker, hW, hl⟩
    have h0' := (over_iff ψ).2 h0
    have hf' : ∀ a, Sends (conj x x' ψ) a (ψp a) := fun a => (sends_conj_iff ψ _ _).2 (hf a)
    have hiff : ∀ a b, Sends (conj x x' ψ) a b ↔ ψp a = b := fun a b =>
      ⟨fun h => sends_unique (hf' a) h, fun h => h ▸ hf' a⟩
    refine ⟨hs, isLinHom_of_pointHom h0' ψp hf' ha, fun b => ?_, fun a => ?_,
      fun n a₁ a₂ b₁ b₂ e hn h₁ h₂ hw => ?_, fun a => ?_, fun a => ?_⟩
    · obtain ⟨a, rfl⟩ := hsurj b
      exact ⟨a, hf' a⟩
    · rw [hiff, ← hker, MonoidHom.mem_ker]
    · rw [← (hiff _ _).1 h₁, ← (hiff _ _).1 h₂]
      exact hW n a₁ a₂ e hn hw
    · exact (hiff _ _).2 ((lev ψp).1 (fun p' h a => (hl p' h a).1) a)
    · exact (hiff _ _).2 ((levA ψp).1 (fun p' h a => (hl p' h a).2) a)
  · rintro ⟨hs, hlin, hsurj, hker, hW, hl, hlA⟩
    obtain ⟨ψp, hf', ha⟩ := exists_pointHom hlin
    have hiff : ∀ a b, Sends (conj x x' ψ) a b ↔ ψp a = b := fun a b =>
      ⟨fun h => sends_unique (hf' a) h, fun h => h ▸ hf' a⟩
    refine ⟨ψp, hs, (over_iff ψ).1 hlin.1, fun a => (sends_conj_iff ψ _ _).1 (hf' a), ha, fun b => ?_, ?_,
      fun n a₁ a₂ e hn hw => hW n _ _ _ _ e hn (hf' _) (hf' _) hw, fun p' h a => ⟨?_, ?_⟩⟩
    · obtain ⟨a, h⟩ := hsurj b
      exact ⟨a, (hiff _ _).1 h⟩
    · ext a
      rw [MonoidHom.mem_ker, ← hiff, hker]
    · exact (lev ψp).2 (fun a => (hiff _ _).1 (hl a)) p' h a
    · exact (levA ψp).2 (fun a => (hiff _ _).1 (hlA a)) p' h a
end GlobalTheory.HeckeFrCompare
