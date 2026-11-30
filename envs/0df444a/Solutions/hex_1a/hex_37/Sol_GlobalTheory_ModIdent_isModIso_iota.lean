-- Prove2me | solution 1 for GlobalTheory.ModIdent.isModIso_iota
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:05:42.28939+00:00
-- url     : https://prove2.me/submissions/5d40508a-1d7d-416e-98e1-961b35c0ab83

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_60.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHermIsometryGraphModScalarFlagPairIota
import Theorems.hex_9e.hex_5e.Thm_GlobalTheory_ModIdent_jointSpan_comm
import Theorems.hex_07.hex_6c.Thm_GlobalTheory_ModIdent_iota_swap
import Theorems.hex_c4.hex_60.Thm_GlobalTheory_ModIdent_isAdm_symm
import Theorems.hex_84.hex_35.Thm_GlobalTheory_ModIdent_iota_ker
import Theorems.hex_85.hex_02.Thm_GlobalTheory_ModIdent_iota_form
import Theorems.hex_e0.hex_b2.Thm_GlobalTheory_ModIdent_iota_total
import Theorems.hex_1b.hex_96.Thm_GlobalTheory_ModIdent_smul_prod_le
import Theorems.hex_96.hex_0b.Thm_Formalism_HermitianLatticeCounting_P_jointSpan_comm
import Theorems.hex_04.hex_d7.Thm_GlobalTheory_T_hermFramePairNormalForm_geometry_summary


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
open GlobalTheory GlobalTheory.ModIdent
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ}
namespace GlobalTheory.ModIdent
theorem _root_.solution : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (H : HermSpace K V), Formalism.HermitianLatticesTheory.IsCMUnram K → ∀ (r : ℕ) (N : NF H r), ∀ (g : ℕ) (Λ : Submodule (𝓞 K) V), 1 ≤ g → N.IsTerm g Λ → IsModIso H (g : 𝓞 K) (flagPairDefinitePartLattice N.F' N.F Λ) (flagPairDefinitePartLattice N.F N.F' Λ) (iotaGraph N.F N.F' Λ (g : 𝓞 K)) := by
  intro K V _ _ _ _ _ _ _ _ H hK r N g Λ hg ⟨⟨hU, hF, hF'⟩, hA⟩
  obtain ⟨-, -, -, -, -, -, -, hl, hl'⟩ := (GlobalTheory.T.hermFramePairNormalForm_geometry_summary K V H hK r N).1
  have hA' : IsAdm N.F' N.F Λ (g : 𝓞 K) := by
    refine isAdm_symm (fun a => ?_) hA
    refine Fin.lastCases ?_ (fun b => ?_) a
    · rw [hF.2, hF'.2]
    · rw [hF.1, hF'.1]
  refine ⟨inf_le_left, smul_prod_le _ _ _ _, fun y' hy' => iota_total hg hU hA' hl hy', fun y hy => ?_,
    fun y hy => iota_ker hg hA hy, fun y hy => iota_ker hg hA' (iota_swap hy), fun p hp q hq => iota_form hU hp hq⟩
  obtain ⟨y', h⟩ := iota_total hg hU hA (by rw [jointSpan_comm]; exact hl') hy
  exact ⟨y', iota_swap h⟩
end GlobalTheory.ModIdent
