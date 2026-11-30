-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.span_MramL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:11:55.454524+00:00
-- url     : https://prove2.me/submissions/10a2a162-108c-4de4-b226-6318f57f8f94

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_21.hex_8f.Thm_P2M_Formalism_L2_GlobalTheoryTheory_FamRec_int_smul__d0ec9294b898
import Theorems.hex_ee.hex_f1.Thm_P2M_Formalism_L2_GlobalTheoryTheory_FamRec_algMap_ne__a20387bbf805
import Theorems.hex_0d.hex_43.Thm_P2M_Formalism_L2_GlobalTheoryTheory_FamRec_exists_mul_mem__4e6524d5d1f4
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (u : D.what₂.Word) :
    Submodule.span D.what₂.LL (DV.MramL D u : Set (D.div.Nu u).V) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : D.nuIn u x ∈ Submodule.span D.what₂.LL (((D.fm u).lat 0).L : Set ((D.fm u).lat 0).V) := by
    rw [((D.fm u).lat_good 0).2.2]; trivial
  obtain ⟨d, hd, hdx⟩ := exists_mul_mem' _ _ hx
  have hmem : d • x ∈ DV.MramL D u := by
    show (D.nuIn u).restrictScalars (𝓞 D.what₂.LL) (d • x) ∈ ((D.fm u).lat 0).L
    rw [map_smul]
    exact hdx
  have h2 : x = (algebraMap (𝓞 D.what₂.LL) D.what₂.LL d)⁻¹ • (d • x) := by
    rw [int_smul' d x, smul_smul, inv_mul_cancel₀ (algMap_ne' hd), one_smul]
  rw [h2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)
end Formalism.L2.GlobalTheoryTheory.FamRec
