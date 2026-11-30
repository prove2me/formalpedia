-- Prove2me | solution 1 for P2M_Formalism_L2_GlobalTheoryTheory_FamRec_exists_mul_mem__4e6524d5d1f4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:00:39.840144+00:00
-- url     : https://prove2.me/submissions/326ac936-3002-4e2c-a7bc-6ba18470a65f

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_21.hex_8f.Thm_P2M_Formalism_L2_GlobalTheoryTheory_FamRec_int_smul__d0ec9294b898
import Theorems.hex_ee.hex_f1.Thm_P2M_Formalism_L2_GlobalTheoryTheory_FamRec_algMap_ne__a20387bbf805
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K)) K
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (L : Submodule (𝓞 K) V) (v : V) (hv : v ∈ Submodule.span K (L : Set V)) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ d • v ∈ L := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by rw [one_smul]; exact hx⟩
  | zero => exact ⟨1, one_ne_zero, by rw [smul_zero]; exact L.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨d1, h1, m1⟩ := hx
    obtain ⟨d2, h2, m2⟩ := hy
    refine ⟨d1 * d2, mul_ne_zero h1 h2, ?_⟩
    have e : (d1 * d2) • (x + y) = d2 • (d1 • x) + d1 • (d2 • y) := by
      rw [smul_add, smul_smul, smul_smul, mul_comm d2 d1]
    rw [e]
    exact L.add_mem (L.smul_mem _ m1) (L.smul_mem _ m2)
  | smul a x _ hx =>
    obtain ⟨d, h1, m1⟩ := hx
    obtain ⟨n, m, hm, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) a
    have hm0 : m ≠ 0 := nonZeroDivisors.ne_zero hm
    refine ⟨m * d, mul_ne_zero hm0 h1, ?_⟩
    have e : (m * d) • ((algebraMap (𝓞 K) K n / algebraMap (𝓞 K) K m) • x) = n • (d • x) := by
      rw [int_smul' (m * d), int_smul' n, int_smul' d, smul_smul, smul_smul, map_mul]
      congr 1
      field_simp [algMap_ne' hm0]
    rw [e]
    exact L.smul_mem _ m1
end Formalism.L2.GlobalTheoryTheory.FamRec
