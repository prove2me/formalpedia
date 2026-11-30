-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.PinB.locF_span_consBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:00:03.254568+00:00
-- url     : https://prove2.me/submissions/25185250-2429-43b8-a6e9-9247aa61c484

import Definitions.hex_53.hex_a5.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_LocFEqLocFAdjoinCut
import Definitions.hex_9b.hex_06.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_EqBlockOfFix
import Definitions.hex_d6.hex_5e.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsExactLift
import Definitions.hex_7a.hex_73.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_RedEqOfSubMem
import Definitions.hex_59.hex_15.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_LocFSpanConsBasis
import Theorems.hex_77.hex_fb.Thm_Formalism_HermitianLattices_Ext_L3_PinB_consBasis_inl
import Theorems.hex_8d.hex_02.Thm_Formalism_HermitianLattices_Ext_L3_PinB_consBasis_inr
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ad.hex_56.Thm_Formalism_HermitianLatticesTheory_genusCovol_le_locS
import Theorems.hex_ba.hex_55.Thm_Formalism_HermitianLatticesTheory_genusCovol_locS_idem
import Theorems.hex_aa.hex_dc.Thm_Formalism_HermitianLatticesTheory_genusCovol_locS_mono
import Theorems.hex_14.hex_5c.Thm_Formalism_HermitianLatticesTheory_genusCovol_mem_locS
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero



set_option autoImplicit false
open NumberField Module Matrix
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.PinB
open idealPowerSpanBounds integralBasisSpans
variable {K F V V' : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F]
  [Algebra F K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {h' : V' →ₗ⋆[K] V' →ₗ[K] K}
omit [FiniteDimensional K V] [FiniteDimensional K V']
namespace Formalism.HermitianLattices.Ext.L3.PinB
theorem _root_.solution (S : VecSplit h h') {κ : Type} (b' : Basis κ K V')
    {T : Submodule (𝓞 K) V'} (hbT : ∀ i, b' i ∈ T) {𝔭 : Ideal (𝓞 F)} (h𝔭 : 𝔭.IsMaximal)
    (hb' : locF 𝔭 (spanO b') = locF 𝔭 T) :
    locF 𝔭 (spanO (consBasis S b')) = locF 𝔭 (S.adjoin T) := by
  have key : ∀ {A B : Submodule (𝓞 K) V}, A ≤ locF 𝔭 B → B ≤ locF 𝔭 A →
      locF 𝔭 A = locF 𝔭 B := by
    intro A B hAB hBA
    apply le_antisymm
    · exact (Formalism.HermitianLatticesTheory.genusCovol_locS_mono _ hAB).trans (Formalism.HermitianLatticesTheory.genusCovol_locS_idem _ _)
    · exact (Formalism.HermitianLatticesTheory.genusCovol_locS_mono _ hBA).trans (Formalism.HermitianLatticesTheory.genusCovol_locS_idem _ _)
  unfold VecSplit.adjoin
  apply key
  · refine le_trans ?_ (Formalism.HermitianLatticesTheory.genusCovol_le_locS _ _)
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rcases j with u | i
    · rw [consBasis_inl]
      exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
    · rw [consBasis_inr]
      exact Submodule.mem_sup_right ⟨b' i, hbT i, rfl⟩
  · apply sup_le
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      apply Formalism.HermitianLatticesTheory.genusCovol_le_locS
      rw [← consBasis_inl S b' ()]
      exact Submodule.subset_span ⟨Sum.inl (), rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      have ht' : t ∈ locF 𝔭 (spanO b') := by
        rw [hb']
        exact Formalism.HermitianLatticesTheory.genusCovol_le_locS _ _ ht
      obtain ⟨s, hs, hst⟩ := (Formalism.HermitianLatticesTheory.genusCovol_mem_locS _ _ _).1 ht'
      have hmap : ∀ y ∈ spanO b', S.ι y ∈ spanO (consBasis S b') := by
        intro y hy
        refine Submodule.span_induction (p := fun y _ => S.ι y ∈ spanO (consBasis S b'))
          ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨i, rfl⟩
          rw [← consBasis_inr S b' i]
          exact Submodule.subset_span ⟨Sum.inr i, rfl⟩
        · simp
        · intro x y _ _ hx hy
          rw [map_add]
          exact Submodule.add_mem _ hx hy
        · intro a x _ hx
          have e : S.ι (a • x) = a • S.ι x := (S.ι.restrictScalars (𝓞 K)).map_smul a x
          rw [e]
          exact Submodule.smul_mem _ a hx
      refine (Formalism.HermitianLatticesTheory.genusCovol_mem_locS _ _ _).2 ⟨s, hs, ?_⟩
      have e : S.ι (s • t) = s • S.ι t := (S.ι.restrictScalars (𝓞 K)).map_smul s t
      have := hmap _ hst
      rw [e] at this
      exact this
end Formalism.HermitianLattices.Ext.L3.PinB
