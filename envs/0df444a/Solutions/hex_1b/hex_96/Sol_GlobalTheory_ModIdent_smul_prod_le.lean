-- Prove2me | solution 1 for GlobalTheory.ModIdent.smul_prod_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:43:51.541945+00:00
-- url     : https://prove2.me/submissions/32e9a267-ab7a-4734-8c3b-ff19218d2c24

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_60.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHermIsometryGraphModScalarFlagPairIota
import Theorems.hex_a5.hex_b0.Thm_GlobalTheory_ModIdent_mem_smulLat
import Theorems.hex_ec.hex_15.Thm_GlobalTheory_ModIdent_gsmul_mem
import Theorems.hex_16.hex_4b.Thm_GlobalTheory_ModIdent_mem_perp_lattice_flag_iff
import Theorems.hex_f4.hex_85.Thm_GlobalTheory_ModIdent_mem_iota
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open GlobalTheory GlobalTheory.ModIdent
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ}
omit [NumberField K]
namespace GlobalTheory.ModIdent
theorem _root_.solution (F F' : FlagD H r) (Λ : Submodule (𝓞 K) V) (g : ℕ) :
    (smulLat (g : 𝓞 K) (flagPairDefinitePartLattice F' F Λ)).prod (smulLat (g : 𝓞 K) (flagPairDefinitePartLattice F F' Λ)) ≤ iotaGraph F F' Λ (g : 𝓞 K) := by
  rintro ⟨y', y⟩ ⟨h', h⟩
  obtain ⟨w', hw', rfl⟩ := (mem_smulLat g _ y').1 h'
  obtain ⟨w, hw, rfl⟩ := (mem_smulLat g _ y).1 h
  obtain ⟨-, l', hl', k'⟩ := (mem_perp_lattice_flag_iff _ _ _ _).1 hw'
  obtain ⟨-, l, hl, k⟩ := (mem_perp_lattice_flag_iff _ _ _ _).1 hw
  refine (mem_iota F F' Λ g _ _).2 ⟨gsmul_mem g hw', gsmul_mem g hw, _, gsmul_mem g hl', l - l',
    Λ.sub_mem hl hl', ?_, ?_⟩
  · rw [← smul_sub]; exact F'.X.smul_mem _ k'
  · have := F.X.smul_mem (g : K) k
    convert this using 1
    simp [smul_sub]
end GlobalTheory.ModIdent
