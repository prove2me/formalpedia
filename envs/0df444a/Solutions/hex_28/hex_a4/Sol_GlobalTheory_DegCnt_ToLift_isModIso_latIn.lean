-- Prove2me | solution 1 for GlobalTheory.DegCnt.ToLift.isModIso_latIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:49:41.259745+00:00
-- url     : https://prove2.me/submissions/24ad5ab7-d834-4af3-9421-cd2bda25d8b9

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
import Theorems.hex_c3.hex_f4.Thm_GlobalTheory_DegCnt_ToLift_le_smulLat
import Theorems.hex_56.hex_27.Thm_GlobalTheory_DegCnt_ToLift_mem_smulLat_latIn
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
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.ToLift
open GlobalTheory.Mass GlobalTheory.DegCnt.DelScale
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {S I C : Submodule K V}
namespace GlobalTheory.DegCnt.ToLift
theorem _root_.solution (hS : S = C ⊔ I) (H : HermSpace K V) (H' : HermSpace K C)
    (hH : ∀ x y, H'.B x y = H.B x y) {g : ℕ} (hg : 1 ≤ g) {L' L : Submodule (𝓞 K) V}
    {Γ : Submodule (𝓞 K) (V × V)} (a' : rs (𝓞 K) I ≤ L') (b' : L' ≤ rs (𝓞 K) S) (a : rs (𝓞 K) I ≤ L)
    (b : L ≤ rs (𝓞 K) S) (h : IsModIso H (g : 𝓞 K) L' L Γ) :
    IsModIso H' (g : 𝓞 K) (latIn C L') (latIn C L)
      (Γ.comap ((C.subtype.prodMap C.subtype).restrictScalars (𝓞 K))) := by
  unfold IsModIso at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hIL : rs (𝓞 K) I ≤ smulLat (g : 𝓞 K) L := le_smulLat hg a
  have hIL' : rs (𝓞 K) I ≤ smulLat (g : 𝓞 K) L' := le_smulLat hg a'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨y', y⟩ hp
    exact h1 hp
  · rintro ⟨y', y⟩ ⟨hy', hy⟩
    exact h2 ⟨(mem_smulLat_latIn hg y').1 hy', (mem_smulLat_latIn hg y).1 hy⟩
  · intro y' hy'
    obtain ⟨y, hy⟩ := h3 (y' : V) hy'
    have hyS : y ∈ S := b (Submodule.mem_prod.1 (h1 hy)).2
    rw [hS] at hyS
    obtain ⟨c, hc, i, hi, rfl⟩ := Submodule.mem_sup.1 hyS
    refine ⟨⟨c, hc⟩, ?_⟩
    have h0i : ((0 : V), i) ∈ Γ := h2 (Submodule.mem_prod.2 ⟨Submodule.zero_mem _, hIL hi⟩)
    show ((y' : V), c) ∈ Γ
    simpa using Γ.sub_mem hy h0i
  · intro y hy
    obtain ⟨y', hy'⟩ := h4 (y : V) hy
    have hyS : y' ∈ S := b' (Submodule.mem_prod.1 (h1 hy')).1
    rw [hS] at hyS
    obtain ⟨c, hc, i, hi, rfl⟩ := Submodule.mem_sup.1 hyS
    refine ⟨⟨c, hc⟩, ?_⟩
    have hi0 : (i, (0 : V)) ∈ Γ := h2 (Submodule.mem_prod.2 ⟨hIL' hi, Submodule.zero_mem _⟩)
    show (c, (y : V)) ∈ Γ
    simpa using Γ.sub_mem hy' hi0
  · intro y hy
    exact (mem_smulLat_latIn hg y).2 (h5 (y : V) hy)
  · intro y hy
    exact (mem_smulLat_latIn hg y).2 (h6 (y : V) hy)
  · rintro ⟨p1, p2⟩ hp ⟨q1, q2⟩ hq
    obtain ⟨t, ht⟩ := h7 _ hp _ hq
    exact ⟨t, by simpa [hH] using ht⟩
end GlobalTheory.DegCnt.ToLift
