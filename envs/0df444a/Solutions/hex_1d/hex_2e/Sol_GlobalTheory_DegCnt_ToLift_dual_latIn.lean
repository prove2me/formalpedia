-- Prove2me | solution 1 for GlobalTheory.DegCnt.ToLift.dual_latIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:47:33.436188+00:00
-- url     : https://prove2.me/submissions/f905d100-20f0-42f9-a060-6359cb174258

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_eb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeOfLatMod
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_3e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefinitePartLatticeDiscriminantEqQuotienStatement
import Definitions.hex_86.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHermIsometryGraphModScalarFlagPairIotaStatement
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefiniteThetaLatticeLeFixedIndexBoundStatement
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLiftEmbeddedDatumOfTerm
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a5.hex_ab.Thm_GlobalTheory_HermLat_mem_dual_iff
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
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.ToLift
open GlobalTheory.Mass GlobalTheory.DegCnt.DelScale
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {S I C : Submodule K V}
namespace GlobalTheory.DegCnt.ToLift
theorem _root_.solution (hS : S = C ⊔ I) (H : HermSpace K V) (H' : HermSpace K C)
    (hH : ∀ x y, H'.B x y = H.B x y) (ho : ∀ y ∈ S, ∀ i ∈ I, H.B y i = 0) {M : Submodule (𝓞 K) V}
    (hM : IsLatMod M S I) : rs (𝓞 K) I ≤ dual H M ∧ dual H M ≤ rs (𝓞 K) S ∧
      latIn C (dual H M) = Formalism.HermitianLatticesTheory.dual H'.B.flip (latIn C M) := by
  obtain ⟨⟨N, -, hMN⟩, hspan⟩ := hM
  have hIM : rs (𝓞 K) I ≤ M := hMN ▸ le_sup_right
  have hMS : ∀ x ∈ M, x ∈ S := fun x hx => hspan ▸ Submodule.subset_span hx
  have hCS : C ≤ S := hS ▸ le_sup_left
  have hIS : I ≤ S := hS ▸ le_sup_right
  have memD : ∀ x, x ∈ dual H M ↔ x ∈ S ∧ ∀ y ∈ M, H.B x y ∈ (1 : Submodule (𝓞 K) K) := by
    intro x
    rw [GlobalTheory.HermLat.mem_dual_iff, hspan]
  have memR : ∀ y : C, y ∈ Formalism.HermitianLatticesTheory.dual H'.B.flip (latIn C M) ↔
      ∀ z : C, z ∈ latIn C M → H'.B y z ∈ (1 : Submodule (𝓞 K) K) := by
    intro y
    simp only [Formalism.HermitianLatticesTheory.dual, Formalism.E.hdual, Submodule.mem_iInf, Submodule.mem_comap,
      LinearMap.restrictScalars_apply, LinearMap.flip_apply]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [memD]
    refine ⟨hIS hi, fun y hy => ?_⟩
    have hiy : H.B i y = 0 := by rw [← H.herm, ho y (hMS y hy) i hi, star_zero]
    rw [hiy]
    exact Submodule.zero_mem _
  · intro x hx
    exact ((memD x).1 hx).1
  · ext y
    change (y : V) ∈ dual H M ↔ _
    rw [memD, memR]
    constructor
    · rintro ⟨-, hy⟩ z hz
      rw [hH]
      exact hy _ hz
    · intro hy
      refine ⟨hCS y.2, fun x hx => ?_⟩
      have hxS := hMS x hx
      rw [hS] at hxS
      obtain ⟨c, hc, i, hi, rfl⟩ := Submodule.mem_sup.1 hxS
      have hcM : c ∈ M := by simpa using M.sub_mem hx (hIM hi)
      have h1 := hy ⟨c, hc⟩ hcM
      rw [hH] at h1
      rw [map_add, ho _ (hCS y.2) i hi, add_zero]
      exact h1
end GlobalTheory.DegCnt.ToLift
