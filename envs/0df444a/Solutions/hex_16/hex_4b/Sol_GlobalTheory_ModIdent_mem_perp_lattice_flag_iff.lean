-- Prove2me | solution 1 for GlobalTheory.ModIdent.mem_perp_lattice_flag_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:42:36.719419+00:00
-- url     : https://prove2.me/submissions/5a8a6f82-1a47-4bff-a35b-296edb675e5a

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_60.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHermIsometryGraphModScalarFlagPairIota
import Theorems.hex_5f.hex_8e.Thm_GlobalTheory_ModIdent_hermFlagPair_isotropic_sup_le_commonSpace
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d6.hex_a1.Thm_GlobalTheory_HermLat_mem_perp_iff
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
theorem _root_.solution (F F' : FlagD H r) (Λ : Submodule (𝓞 K) V) (y : V) :
    y ∈ flagPairDefinitePartLattice F F' Λ ↔ (∀ v ∈ V0 F F', H.B y v = 0) ∧ ∃ l ∈ Λ, y - l ∈ F.X := by
  unfold flagPairDefinitePartLattice latL uPerp wSp
  simp only [Submodule.mem_inf, Submodule.restrictScalars_mem, mem_perp_iff]
  constructor
  · rintro ⟨⟨-, h⟩, h'⟩
    obtain ⟨l, hl, x, hx, rfl⟩ := Submodule.mem_sup.1 h
    exact ⟨h', l, hl, by simpa using hx⟩
  · rintro ⟨h, l, hl, hx⟩
    exact ⟨⟨fun v hv => h v (hermFlagPair_isotropic_sup_le_commonSpace F F' hv), Submodule.mem_sup.2 ⟨l, hl, y - l, hx, by abel⟩⟩, h⟩
end GlobalTheory.ModIdent
