-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.U0.exists_isASD_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:59:32.532151+00:00
-- url     : https://prove2.me/submissions/95ac93de-d901-4b0d-b5d8-71deebac17b4

import Definitions.hex_90.hex_04.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_IsUnimodularAtIffVd
import Definitions.hex_e4.hex_10.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsOrthTransfer
import Definitions.hex_c1.hex_f5.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsIsASDOfTuple
import Definitions.hex_b8.hex_ab.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsFracOfFixed
import Definitions.hex_89.hex_88.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsIsomLocFOfVdZero
import Theorems.hex_aa.hex_1e.Thm_Formalism_HermitianLattices_Ext_L3_U0_isLatIn_loc
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f9.hex_55.Thm_Formalism_HermitianLatticesTheory_locBasic_le_locS
import Theorems.hex_ea.hex_a3.Thm_Formalism_HermitianLatticesTheory_locBasic_mem_locS
import Theorems.hex_88.hex_9d.Thm_Formalism_HermitianLattices_Ext_L3_LocF_exists_gram
import Theorems.hex_46.hex_0d.Thm_Formalism_HermitianLattices_Ext_L3_LocF_isUnitIn_algebraMap_iff
import Theorems.hex_ce.hex_f5.Thm_Formalism_HermitianLattices_Ext_L3_LocF_isUnitIn_mul
import Theorems.hex_3f.hex_60.Thm_Formalism_HermitianLattices_Ext_L3_LocF_isUnitIn_prod
import Theorems.hex_9c.hex_b9.Thm_Formalism_HermitianLattices_Ext_L3_SplitA_conjO_mem_hcompl
import Theorems.hex_c4.hex_c2.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mul_left
import Theorems.hex_e0.hex_fb.Thm_Formalism_HermitianLattices_Ext_L3_U0_exists_isASD_of_tuple
import Theorems.hex_fe.hex_e2.Thm_Formalism_HermitianLattices_Ext_L3_U0_gram_det_orth
import Theorems.hex_d9.hex_da.Thm_Formalism_HermitianLattices_Ext_L3_U0_gram_det_smul_orth
import Theorems.hex_4c.hex_39.Thm_Formalism_HermitianLattices_Ext_L3_WA_algebraMap_conjO
import Theorems.hex_e1.hex_cc.Thm_Formalism_HermitianLattices_Ext_L3_WA_conjO_mem_hcompl
import Theorems.hex_11.hex_30.Thm_Formalism_HermitianLattices_Ext_L3_WA_isHermSemilocal_locRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply



set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
open Formalism.HermitianLattices.Ext.L3.U0
open WA
namespace Formalism.HermitianLattices.Ext.L3.U0
theorem _root_.solution {h : V →ₗ⋆[K] V →ₗ[K] K} (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) (hs : h.IsSymm)
    (hd : ∀ x, h x x = 0 → x = 0) {L : Submodule (𝓞 K) V} (hL : Submodule.IsLattice K L)
    (hLi : Formalism.HermitianLatticesTheory.IsIntegralLat h L) {P : Ideal (𝓞 K)} (hP : P.IsMaximal)
    (hv : vd h L (P.comap (algebraMap (𝓞 F) (𝓞 K))) = 1) {π : K} (hπ : IsUnif (locRing P) π)
    (h1 : ∀ z ∈ extP K (P.comap (algebraMap (𝓞 F) (𝓞 K))),
      Dv (locRing P) π (algebraMap (𝓞 K) K z))
    (h2 : ∀ z : 𝓞 K, Dv (locRing P) π (algebraMap (𝓞 K) K z * π⁻¹) →
      z ∈ extP K (P.comap (algebraMap (𝓞 F) (𝓞 K))) ^ 2) :
    ∃ z, IsASD (locRing P) π h ⊤ (Formalism.HermitianLatticesTheory.loc (K := K) P L).toAddSubgroup z := by
  have hPp := hP.isPrime
  have hb : BddAbove {e : ℕ | discrIdeal h L ≤ extP K (P.comap (algebraMap (𝓞 F) (𝓞 K))) ^ e} := by
    by_contra hnb
    unfold vd at hv
    rw [Nat.sSup_of_not_bddAbove hnb] at hv
    omega
  have hmem := Nat.sSup_mem (s := {e : ℕ | discrIdeal h L ≤
    extP K (P.comap (algebraMap (𝓞 F) (𝓞 K))) ^ e}) ⟨0, by simp⟩ hb
  have hle : discrIdeal h L ≤ extP K (P.comap (algebraMap (𝓞 F) (𝓞 K))) := by
    change discrIdeal h L ≤ _ ^ vd h L (P.comap (algebraMap (𝓞 F) (𝓞 K))) at hmem
    rwa [hv, pow_one] at hmem
  have hn2 : ¬ discrIdeal h L ≤ extP K (P.comap (algebraMap (𝓞 F) (𝓞 K))) ^ 2 := by
    intro hle2
    have h3 : 2 ≤ vd h L (P.comap (algebraMap (𝓞 F) (𝓞 K))) := le_csSup hb hle2
    omega
  unfold discrIdeal at hn2
  rw [Ideal.span_le, Set.not_subset] at hn2
  obtain ⟨z, ⟨x, hx, hz⟩, hzn⟩ := hn2
  refine exists_isASD_of_tuple (isHermSemilocal_locRing hK hP) hπ hs hd (isLatIn_loc hL hLi hPp) x
    (fun i => Formalism.HermitianLatticesTheory.locBasic_le_locS _ L (hx i)) ?_ ?_
  · intro hdv
    apply hzn
    apply h2
    rw [hz]
    exact hdv
  · intro t ht horth
    choose s hs' hst using fun i => Formalism.HermitianLatticesTheory.locBasic_mem_locS.mp
      (show t i ∈ Formalism.HermitianLatticesTheory.locS (Formalism.HermitianLatticesTheory.hcompl (K := K) P) L from ht i)
    obtain ⟨g, -, hdet⟩ := LocF.exists_gram hLi (fun i => s i • t i) hst
    have hmem : g.det ∈ discrIdeal h L := Ideal.subset_span ⟨_, hst, hdet⟩
    have hdv := h1 _ (hle hmem)
    have e : (Matrix.of fun i j => h (s i • t i) (s j • t j)) =
        gram h fun i => algebraMap (𝓞 K) K (s i) • t i := by
      ext i j
      simp only [gram, Matrix.of_apply, algebraMap_smul]
    rw [hdet, e, gram_det_smul_orth horth, ← gram_det_orth horth] at hdv
    have hu : IsUnitIn (locRing P)
        (∏ i, star (algebraMap (𝓞 K) K (s i)) * algebraMap (𝓞 K) K (s i)) := by
      apply LocF.isUnitIn_prod
      intro i _
      refine LocF.isUnitIn_mul ?_ ?_
      · rw [← algebraMap_conjO, LocF.isUnitIn_algebraMap_iff hPp]
        exact conjO_mem_hcompl (hs' i)
      · rw [LocF.isUnitIn_algebraMap_iff hPp]
        exact hs' i
    have h3 := hdv.mul_left hu.2.2
    rwa [← mul_assoc, inv_mul_cancel₀ hu.1, one_mul] at h3
end Formalism.HermitianLattices.Ext.L3.U0
