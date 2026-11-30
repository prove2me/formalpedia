-- Prove2me | solution 1 for GlobalTheory.UnipStab.sub_mem_II
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:11:37.381797+00:00
-- url     : https://prove2.me/submissions/22e6749a-903b-4068-af04-15f8f4509878

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Theorems.hex_94.hex_90.Thm_GlobalTheory_UnipStab_e_mem_X
import Theorems.hex_4c.hex_94.Thm_GlobalTheory_UnipStab_mem_R
import Theorems.hex_d6.hex_a1.Thm_GlobalTheory_HermLat_mem_perp_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.UnipStab
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)
open NumberField
open scoped Pointwise ENNReal Classical
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  {H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V} {r : ℕ} (N : _root_.GlobalTheory.DegCnt.NF H r)
omit [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.UnipStab
namespace _root_.GlobalTheory.UnipStab
theorem _root_.solution {s : V ≃ₗ[K] V}
    (hs : s ∈ N.R) {y : V}
    (hy : y ∈ _root_.GlobalTheory.HermLat.uPerp N.F N.F') :
    s y - y ∈ _root_.Formalism.HermitianLatticeCounting.S6.II N.F N.F' := by
  obtain ⟨h1, h2⟩ := (_root_.GlobalTheory.UnipStab.mem_R N s).1 hs
  unfold _root_.GlobalTheory.HermLat.uPerp at hy
  rw [_root_.GlobalTheory.HermLat.mem_perp_iff] at hy
  have hF : ∀ a : Fin r, H.B (N.F.e a.castSucc) y = 0 := fun a => by
    rw [← H.herm, hy _ (Submodule.mem_sup_left (_root_.GlobalTheory.UnipStab.e_mem_X _ a)),
      star_zero]
  have hF' : ∀ a : Fin r, H.B (N.F'.e a.castSucc) y = 0 := fun a => by
    rw [← H.herm, hy _ (Submodule.mem_sup_right (_root_.GlobalTheory.UnipStab.e_mem_X _ a)),
      star_zero]
  unfold _root_.Formalism.HermitianLatticeCounting.S6.II
  unfold _root_.Formalism.HermitianLatticeCounting.S6.FlagD.InN at h1 h2
  exact Submodule.mem_inf.mpr ⟨h1.2.2.2 y hF, h2.2.2.2 y hF'⟩
end _root_.GlobalTheory.UnipStab
end GlobalTheory.UnipStab
