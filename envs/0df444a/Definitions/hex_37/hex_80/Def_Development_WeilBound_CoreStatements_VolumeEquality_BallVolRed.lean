-- Prove2me | Definitions.hex_37.hex_80.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolRed
-- name    : Development_WeilBound_CoreStatements_VolumeEquality_BallVolRed
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T18:19:56.269128+00:00
-- url     : https://prove2.me/theorems/37809de7-3dfb-5719-8481-991623c036cf
-- title:
--   Ball Vol Red
-- statement:
--   Definitions and structural lemmas for Ball Vol Red, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BallVolRed.lean

import Definitions.hex_6d.hex_a2.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolDefs
import Definitions.hex_a8.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConjugateUniversalFamily
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_de.hex_dc.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_refl
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_f3.hex_3a.Thm_GroundTheory_Automorphic_IsCongr_refl
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_3d.hex_41.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_refl
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace SheetDecomposition
open NumberField Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas
  GlobalTheory.CompanionTheory.Ar.Cusp.ConjFam
open scoped ComplexOrder
section Ball
variable {Ψ : Type} [Fintype Ψ] {j j' n : ℕ} (q : Ψ × Fin j × Fin j' ≃ Fin n)
def permQ (π : Ψ ≃ Ψ) : Ψ × Fin j × Fin j' ≃ Fin n := (π.prodCongr (Equiv.refl _)).trans q
theorem ballDom_permQ (π : Ψ ≃ Ψ) : ballDom (permQ q π) = ballDom q :=
  Set.ext fun t => ⟨fun h τ => by
    obtain ⟨τ, rfl⟩ := π.surjective τ
    exact h τ, fun h τ => h (π τ)⟩
theorem ballPot_permQ (π : Ψ ≃ Ψ) (t : Fin n → ℂ) : ballPot (permQ q π) t = ballPot q t :=
  congrArg Neg.neg (π.sum_comp fun τ => Real.log (1 - (ballMat q t τ)ᴴ * ballMat q t τ).det.re)
end Ball
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Ψ : Type} [Fintype Ψ] {j j' n g : ℕ} {Λ : Type}
  [AddCommGroup Λ] [Module (𝓞 E) Λ]
def permFam (F : UnivFam E Ψ j j' n g Λ) (π : Ψ ≃ Ψ) : UnivFam E Ψ j j' n g Λ where
  q := permQ F.q π
  σ τ := F.σ (π τ)
  cm := ⟨F.cm.1.comp π.injective, fun s => by
    rw [π.exists_congr_right (q := fun τ => F.σ τ = s),
      π.exists_congr_right (q := fun τ => F.σ τ = (starRingEnd ℂ).comp s)]
    exact F.cm.2 s⟩
  form := F.form
  R := F.R
  form_eq := F.form_eq
  hol := by rw [ballDom_permQ]; exact F.hol
  sig t ht τ := F.sig t (ballDom_permQ F.q π ▸ ht) (π τ)
  b τ := F.b (π τ)
  frames := by
    rw [ballDom_permQ]
    exact ⟨fun τ => F.frames.1 (π τ), fun t ht τ => F.frames.2 t ht (π τ)⟩
  logDet_eq t ht := by
    rw [ballPot_permQ, ← F.logDet_eq t (ballDom_permQ F.q π ▸ ht)]
    exact π.sum_comp fun τ => Real.log ((F.R t).gram fun i => F.b τ i t).det.re
  univ R' hf hs := by
    rw [ballDom_permQ]
    exact F.univ R' hf fun τ => by
      obtain ⟨τ, rfl⟩ := π.surjective τ
      exact hs τ
end SheetDecomposition


