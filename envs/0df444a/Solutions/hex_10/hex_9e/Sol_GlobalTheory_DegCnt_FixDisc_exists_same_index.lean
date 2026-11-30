-- Prove2me | solution 1 for GlobalTheory.DegCnt.FixDisc.exists_same_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:09:41.979293+00:00
-- url     : https://prove2.me/submissions/32fb7fb6-c728-4363-a19b-96bc97a0d123

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodula
import Definitions.hex_57.hex_ac.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_MinkowskiNumberDvdFactorial
import Definitions.hex_28.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscriminantOrderCommonFixedLatticeEmbeddedData
import Theorems.hex_3d.hex_70.Thm_GlobalTheory_DegCnt_FixDisc_lattice_of_idx
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c0.hex_01.Thm_GlobalTheory_Mass_DiscOrder_idxN_ne_zero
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
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.FixDisc
open GlobalTheory.Mass GlobalTheory.Mass.DiscOrder Formalism.HermitianLatticesTheory
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
omit [StarRing K] [FiniteDimensional K V]
namespace GlobalTheory.DegCnt.FixDisc
theorem _root_.solution {U : Submodule K V} (p : V →ₗ[K] U) (p1 : ∀ t : U, p t = t)
    {D : Submodule (𝓞 K) V} (hD : Submodule.IsLattice K D) :
    ∃ B C : Submodule (𝓞 K) V, Submodule.IsLattice K B ∧ Submodule.IsLattice K C ∧ B ≤ C ∧ D ≤ C ∧
      idxN C B = idxN C D ∧ ∀ b ∈ B, ∃ m : U, (m : V) ∈ D ∧ ∃ y ∈ D, b = m + (y - p y) := by
  set P : V →ₗ[𝓞 K] V := (U.subtype ∘ₗ p).restrictScalars (𝓞 K) with hP
  have hPx : ∀ x, P x = p x := fun _ => rfl
  set B : Submodule (𝓞 K) V := (D ⊓ U.restrictScalars (𝓞 K)) ⊔ D.map (LinearMap.id - P) with hB
  have hBm : ∀ b ∈ B, ∃ m : U, (m : V) ∈ D ∧ ∃ y ∈ D, b = m + (y - p y) := by
    intro b hb
    obtain ⟨m, ⟨hm1, hm2⟩, _, ⟨y, hy, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hb
    exact ⟨⟨m, hm2⟩, hm1, y, hy, rfl⟩
  have hC : Submodule.IsLattice K (D.map P ⊔ D) :=
    Submodule.IsLattice.of_le_of_isLattice_of_fg K le_sup_right ((hD.fg.map P).sup hD.fg)
  have e1 : D.map P ⊔ B = D.map P ⊔ D := by
    refine le_antisymm (sup_le le_sup_left (sup_le (inf_le_left.trans le_sup_right) ?_))
      (sup_le le_sup_left fun y hy => ?_)
    · rintro _ ⟨y, hy, rfl⟩
      exact Submodule.sub_mem _ (Submodule.mem_sup_right hy) (Submodule.mem_sup_left ⟨y, hy, rfl⟩)
    · have : y = P y + (LinearMap.id - P : V →ₗ[𝓞 K] V) y := by simp
      rw [this]
      exact Submodule.add_mem_sup ⟨y, hy, rfl⟩ (Submodule.mem_sup_right ⟨y, hy, rfl⟩)
  have e2 : B ⊓ D.map P = D ⊓ D.map P := by
    refine le_antisymm ?_ ?_
    · rintro b ⟨hb, z, hz, rfl⟩
      refine ⟨?_, z, hz, rfl⟩
      obtain ⟨m, hm, y, hy, e⟩ := hBm _ hb
      have := congrArg p e
      rw [hPx, map_add, map_sub, p1, p1, p1, sub_self, add_zero] at this
      rw [SetLike.mem_coe, hPx, this]
      exact hm
    · rintro b ⟨hb, z, hz, rfl⟩
      exact ⟨Submodule.mem_sup_left ⟨hb, (p z).2⟩, z, hz, rfl⟩
  have k : ∀ X : Submodule (𝓞 K) V, idxN (D.map P ⊔ X) X = idxN (D.map P) (X ⊓ D.map P) := by
    intro X
    unfold idxN
    rw [Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_right]
    exact (AddSubgroup.inf_relIndex_right _ _).symm
  have e3 : idxN (D.map P ⊔ D) B = idxN (D.map P ⊔ D) D := by
    rw [k D, ← e1, k B, e2]
  have hBC : B ≤ D.map P ⊔ D := e1 ▸ le_sup_right
  exact ⟨B, _, lattice_of_idx hC hBC (e3 ▸ idxN_ne_zero hD hC.fg), hC, hBC, le_sup_right, e3, hBm⟩
end GlobalTheory.DegCnt.FixDisc
