-- Prove2me | Definitions.hex_ea.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModules
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModules
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:48:32.735174+00:00
-- url     : https://prove2.me/theorems/ea68f36c-06a9-44df-a5bf-1f3a57f25f56
-- title:
--   Herm Frame Pair Ideal Kills Discriminant Modules
-- statement:
--   Definitions and structural lemmas for Herm Frame Pair Ideal Kills Discriminant Modules, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermFramePairIdealKillsDiscriminantModules.lean

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_61.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfForall
import Definitions.hex_94.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFlagPairingCramerOfLeadingCoeffs
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1b.hex_07.Thm_GlobalTheory_DegCnt_IdealPow_star_mem
import Theorems.hex_0f.hex_46.Thm_GlobalTheory_UnimodQuot_star_mem_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks


set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
namespace GlobalTheory.DegCnt.Kill
open GlobalTheory.DegCnt.IdealPow GlobalTheory.DegCnt.BlockMinor GlobalTheory.DegCnt.FrameCramer GlobalTheory.DegCnt.Monomial GlobalTheory.UnimodQuot
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] {H : HermSpace K V} {r : ℕ}
def Absorbs (𝔡 𝔠 : Ideal (𝓞 K)) (m : ℤ) (g : K) : Prop := g ≠ 0 → ∀ γ ∈ 𝔠,
  (∀ u ∈ ipow 𝔡 m, (γ : K) * u * g ∈ (1 : Submodule (𝓞 K) K)) ∧
  (∀ u ∈ ipow 𝔡 (-m), (γ : K) * u / g ∈ (1 : Submodule (𝓞 K) K))
theorem Absorbs.star {𝔡 𝔠 : Ideal (𝓞 K)} {m m' : ℤ} {x y : V} (h : 𝔡 ≠ ⊥)
    (hs : ∀ x ∈ 𝔡, ∃ y ∈ 𝔡, (y : K) = star (x : K)) (hc : ∀ x ∈ 𝔠, ∃ y ∈ 𝔠, (y : K) = star (x : K))
    (hg : Absorbs 𝔡 𝔠 m (H.B x y)) (hm : m' = m) : Absorbs 𝔡 𝔠 m' (H.B y x) := by
  subst hm
  rw [← H.herm]
  intro h0 γ hγ
  obtain ⟨γ', hγ', e⟩ := hc γ hγ
  have := hg (fun h => h0 (by rw [h, star_zero])) γ' hγ'
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · have := star_mem_one (this.1 _ (star_mem h hs hu))
    simpa [e, mul_comm, mul_left_comm] using this
  · have := star_mem_one (this.2 _ (star_mem h hs hu))
    simpa [e, mul_comm, mul_left_comm] using this
variable [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
def vec (N : NF H r) : Fin r ⊕ {a : Fin r // a.val < N.j} ⊕ Unit ⊕ {a : Fin r // N.j ≤ a.val} → V :=
  Sum.elim (fun a => N.F.e a.castSucc) (Sum.elim (fun a => N.F'.e a.1.castSucc)
    (Sum.elim (fun _ => N.F.z) fun a => N.ist a.1))
def expo (N : NF H r) : Fin r ⊕ {a : Fin r // a.val < N.j} ⊕ Unit ⊕ {a : Fin r // N.j ≤ a.val} → ℤ :=
  Sum.elim (fun a => -((r : ℤ) - a.val)) (Sum.elim (fun a => -((r : ℤ) - a.1.val))
    (Sum.elim (fun _ => 0) fun a => (r : ℤ) - a.1.val))
variable [FiniteDimensional K V]
end GlobalTheory.DegCnt.Kill


