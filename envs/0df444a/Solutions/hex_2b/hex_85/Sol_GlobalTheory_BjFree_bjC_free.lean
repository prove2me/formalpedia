-- Prove2me | solution 1 for GlobalTheory.BjFree.bjC_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:43:47.893824+00:00
-- url     : https://prove2.me/submissions/9f30bac6-8b48-40a0-af9b-5c7b9351f8d2

import Mathlib
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_66.hex_1c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightFamilies
import Definitions.hex_f2.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeBaseChangeFreeOverLocalisationCoeffRing
import Theorems.hex_53.hex_27.Thm_GlobalTheory_FreeDedekindQuotient_free_quot
import Theorems.hex_3a.hex_ef.Thm_GlobalTheory_FreeDedekindQuotient_exists_proj
import Theorems.hex_46.hex_a5.Thm_GlobalTheory_FreeDedekindQuotient_dedekind_of_concrete
import Theorems.hex_02.hex_51.Thm_GlobalTheory_BjFree_latRel_torsionFree
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC GlobalTheory.HeckeLocN
open GlobalTheory GlobalTheory.BjFree
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.BjFree
theorem _root_.solution : ∀ (D : D7) (B : LocBase0 D.host D.what₂) (hI : OsInt B), (Function.Injective D.what₂.OtoLL ∧ ∃ F : Subfield D.what₂.LL, ∀ x, x ∈ D.what₂.OtoLL.range ↔ x ∈ F ∧ IsIntegral ℤ x) → ∀ i, Module.Free (OOf B i) (BjC B hI i) := by
  intro D B hI hO i
  classical
  haveI := GlobalTheory.FreeDedekindQuotient.dedekind_of_concrete D hO
  obtain ⟨e, he1, he2⟩ := GlobalTheory.FreeDedekindQuotient.exists_proj (Formalism.L2.latRelSub (D.what₂.MjLat (jOf B i)))
    (fun a ha x hx => latRel_torsionFree D hO.1 _ a ha x hx)
  haveI : IsPrincipalIdealRing (OOf B i) := inferInstance
  have hF := GlobalTheory.FreeDedekindQuotient.free_quot (sOfC B hI i) _ e he1 he2
  exact hF
end GlobalTheory.BjFree
