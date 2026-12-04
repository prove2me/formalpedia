-- Prove2me | solution 1 for PositivityTheory.ThK.isCompact_latW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:41:20.459512+00:00
-- url     : https://prove2.me/submissions/658af934-302c-4127-911d-2959077206cc

import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_d3.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Kcompact
import Theorems.hex_7a.hex_81.Thm_PositivityTheory_ThK_kc_cont_atPlace
import Theorems.hex_b1.hex_67.Thm_PositivityTheory_ThK_kc_eq_atPlace
import Theorems.hex_13.hex_86.Thm_PositivityTheory_ThK_kc_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_14.hex_69.Thm_GlobalTheory_AdelicUnitaryTop_compactSpace_adicCompletionIntegers
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK
open scoped Matrix Pointwise
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.EmbChart (atPlace atPlace_mul_right evFin_atPlace)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
attribute [local instance] kc_ring adele_t2Space kc_smul
namespace PositivityTheory.ThK
theorem _root_.solution (W : Spc F E d) (hW : W.L.FG) (v : Pl F) : IsCompact (latW W v : Set (Fin d → AE F E)) := by
  have hZ : (W.L.restrictScalars ℤ).FG := hW.restrictScalars
  obtain ⟨m, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hZ
  have hsL : ∀ j, s j ∈ W.L := fun j => by
    have : s j ∈ W.L.restrictScalars ℤ := hs ▸ Submodule.subset_span ⟨j, rfl⟩
    exact this
  haveI := GlobalTheory.AdelicUnitaryTop.compactSpace_adicCompletionIntegers F v
  let f : (Fin m → v.adicCompletionIntegers F) →+ (Fin d → AE F E) :=
    AddMonoidHom.mk' (fun a => ∑ j, fun i => atPlace v (a j : Fv F v) • inclR (F := F) (AF F) (s j i)) fun a b => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => funext fun i => ?_
      have : ((a + b) j : Fv F v) = a j + b j := rfl
      rw [this, map_add, add_smul]; rfl
  have hf : Continuous f := by
    change Continuous fun a : Fin m → v.adicCompletionIntegers F =>
      ∑ j, fun i => atPlace v (a j : Fv F v) • inclR (F := F) (AF F) (s j i)
    refine continuous_finsetSum _ fun j _ => continuous_pi fun i => ?_
    have h1 : Continuous fun a : Fin m → v.adicCompletionIntegers F => (a j : Fv F v) :=
      Continuous.subtype_val (continuous_apply j)
    have h2 : Continuous fun a : Fin m → v.adicCompletionIntegers F => atPlace v (a j : Fv F v) :=
      (kc_cont_atPlace v).comp h1
    exact h2.fun_smul continuous_const
  have e : latW W v = f.range := by
    refine le_antisymm ((AddSubgroup.closure_le _).2 ?_) ?_
    · rintro _ ⟨a, ha, ha', y, hy, rfl⟩
      have hy' : y ∈ Submodule.span ℤ (Set.range s) := by rw [hs]; exact hy
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hy'
      refine ⟨fun j => c j • ⟨_, ha'⟩, funext fun i => ?_⟩
      change (∑ j, fun i => atPlace v (c j • evFin F v a) • inclR (F := F) (AF F) (s j i)) i = _
      rw [Finset.sum_apply, Finset.sum_apply, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, ← kc_eq_atPlace ha, Pi.smul_apply, map_zsmul, smul_assoc, smul_comm]
    · rintro _ ⟨a, rfl⟩
      change (∑ j, fun i => atPlace v (a j : Fv F v) • inclR (F := F) (AF F) (s j i)) ∈ latW W v
      exact sum_mem fun j _ => kc_mem W v (a j).2 (hsL j)
  rw [e, AddMonoidHom.coe_range]
  exact isCompact_range hf
end PositivityTheory.ThK
