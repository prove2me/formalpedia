-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rlv_latS_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:13:30.659025+00:00
-- url     : https://prove2.me/submissions/d8ca60db-aaf0-4a30-b907-a5cd70ac8386

import Definitions.hex_76.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRUpLoc
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_c6.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrLoc
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Theorems.hex_75.hex_5f.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_unit
import Theorems.hex_8e.hex_8a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_incl_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) {n : Type} [Fintype n] [DecidableEq n]
    {L M : Submodule (𝓞 E) (n → E)}
    (h : ∀ x ∈ L, ∃ r : 𝓞 F, r ∉ v.asIdeal ∧ (algebraMap (𝓞 F) (𝓞 E) r) • x ∈ M) :
    latS (F := F) (v.adicCompletion F) (intV E v) L ≤ latS (F := F) (v.adicCompletion F) (intV E v) M := by
  apply Submodule.span_le.2
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hrx⟩ := h x hx
  obtain ⟨s, hs, hsr⟩ := rlv_unit (E := E) v r hr
  have hm : (fun i => inclE (F := F) (v.adicCompletion F) (((algebraMap (𝓞 F) (𝓞 E) r) • x) i)) ∈
      latS (F := F) (v.adicCompletion F) (intV E v) M :=
    Submodule.subset_span ⟨_, hrx, rfl⟩
  have h2 := (latS (F := F) (v.adicCompletion F) (intV E v) M).smul_mem ⟨s, hs⟩ hm
  have e : (fun i => inclE (F := F) (v.adicCompletion F) (x i)) = (⟨s, hs⟩ : intV E v) •
      (fun i => inclE (F := F) (v.adicCompletion F) (((algebraMap (𝓞 F) (𝓞 E) r) • x) i)) := by
    funext i
    show inclE (F := F) (v.adicCompletion F) (x i) = s * inclE (F := F) (v.adicCompletion F) (((algebraMap (𝓞 F) (𝓞 E) r) • x) i)
    rw [Pi.smul_apply, rlv_incl_smul]
    calc inclE (F := F) (v.adicCompletion F) (x i) = inclE (F := F) (v.adicCompletion F) (x i) * 1 := (mul_one _).symm
      _ = _ := by rw [← hsr]; ring
  show (fun i => inclE (F := F) (v.adicCompletion F) (x i)) ∈ (latS (F := F) (v.adicCompletion F) (intV E v) M : Set _)
  rw [e]; exact h2
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
