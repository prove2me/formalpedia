-- Prove2me | solution 1 for Formalism.L2.Col.FunAt.exists_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:31:01.816723+00:00
-- url     : https://prove2.me/submissions/b6e4ca97-13b5-4edd-a992-3b4ee85c38fd

import Mathlib
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_a8.hex_e5.Def_Formalism_LocalToGlobal_Columns_SmulMemTrpSet
import Definitions.hex_47.hex_2e.Def_Formalism_HermitianLattices_HermitianLatticesProofs_NeighbourConstruct
import Definitions.hex_28.hex_2d.Def_Formalism_LocalToGlobal_Columns_DecoOwed
import Theorems.hex_6e.hex_75.Thm_Formalism_L2_Col_localization_linear_extension_exists
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
namespace FunAt
theorem _root_.solution (N : Submodule (𝓞 E) (Sp E n)) (P : HeightOneSpectrum (𝓞 E))
    (f0 : N →ₗ[𝓞 E] (𝓞 E ⧸ P.asIdeal)) : ∃ F : Sp E n → 𝓞 E ⧸ P.asIdeal,
      FunAt P N F ∧ ∀ x (hx : x ∈ N), F x = f0 ⟨x, hx⟩ := by
  classical
  let F : Sp E n → 𝓞 E ⧸ P.asIdeal := fun x =>
    if h : x ∈ localization₂ P.asIdeal N then (localization_linear_extension_exists N P f0 x h).choose else 0
  have hF : ∀ x (_ : x ∈ localization₂ P.asIdeal N) (s : 𝓞 E) (_ : s ∉ P.asIdeal) (h : s • x ∈ N),
      Ideal.Quotient.mk P.asIdeal s * F x = f0 ⟨s • x, h⟩ := by
    intro x hx s hs h
    simp only [F, dif_pos hx]
    exact (localization_linear_extension_exists N P f0 x hx).choose_spec s hs h
  refine ⟨F, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx y hy
    obtain ⟨s, hs, h⟩ := (mem_locP _ _ _).1 hx
    obtain ⟨t, ht, h'⟩ := (mem_locP _ _ _).1 hy
    have hst : s * t ∉ P.asIdeal := fun h' => (P.isPrime.mem_or_mem h').elim hs ht
    have m1 : (s * t) • x ∈ N := by rw [mul_comm, mul_smul]; exact N.smul_mem _ h
    have m2 : (s * t) • y ∈ N := by rw [mul_smul]; exact N.smul_mem _ h'
    have m3 : (s * t) • (x + y) ∈ N := by rw [smul_add]; exact N.add_mem m1 m2
    apply mul_left_cancel₀ (mk_ne_zero hst)
    rw [mul_add, hF _ hx _ hst m1, hF _ hy _ hst m2, hF _ (Submodule.add_mem _ hx hy) _ hst m3, ← map_add]
    congr 1
    exact Subtype.ext (smul_add _ _ _)
  · intro a x hx
    obtain ⟨s, hs, h⟩ := (mem_locP _ _ _).1 hx
    have m1 : s • (a • x) ∈ N := by rw [smul_comm]; exact N.smul_mem _ h
    apply mul_left_cancel₀ (mk_ne_zero hs)
    rw [hF _ (Submodule.smul_mem _ a hx) _ hs m1, mul_left_comm, hF _ hx _ hs h]
    have : (⟨s • a • x, m1⟩ : N) = a • ⟨s • x, h⟩ := Subtype.ext (smul_comm _ _ _)
    rw [this, map_smul, Algebra.smul_def]; rfl
  · intro x hx
    simp only [F, dif_neg hx]
  · intro x hx
    have := hF x (le_locP _ _ hx) 1 (one_notMem P) (by simpa using hx)
    rw [map_one, one_mul] at this
    rw [this]; congr 1; exact Subtype.ext (one_smul _ _)
end FunAt
end Formalism.L2.Col
