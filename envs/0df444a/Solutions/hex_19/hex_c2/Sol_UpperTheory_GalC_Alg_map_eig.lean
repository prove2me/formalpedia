-- Prove2me | solution 1 for UpperTheory.GalC.Alg.map_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:34:32.898932+00:00
-- url     : https://prove2.me/submissions/2a721ae4-8093-449c-ae46-315c0a353ca0

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
import Theorems.hex_1b.hex_21.Thm_UpperTheory_GalC_Alg_qK_surj
import Theorems.hex_18.hex_ff.Thm_UpperTheory_GalC_Alg_qK_act
import Theorems.hex_d1.hex_55.Thm_UpperTheory_GalC_Alg_mem_eig
import Theorems.hex_20.hex_81.Thm_UpperTheory_GalC_Alg_exists_sep
import Theorems.hex_bd.hex_3a.Thm_UpperTheory_GalC_Alg_sep_mem
import Theorems.hex_9e.hex_7a.Thm_UpperTheory_GalC_Alg_qK_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Alg
open Formalism.BasicNotions TensorProduct
variable {O X M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
  (T : Subalgebra O (X → O)) (act : T →ₐ[O] Module.End O M) (S : Set X)
variable [Fintype X] (hs : ∀ x y : X, x ≠ y → ∃ f ∈ T, (f : X → O) x ≠ (f : X → O) y)
include hs
namespace UpperTheory.GalC.Alg
theorem _root_.solution (x : S) : (heckeEig T act x.1).map (qK T act S) = heckeEig (cutT T S) (cutAct T act S) x := by
  refine le_antisymm (by rintro _ ⟨v, hv, rfl⟩; exact qK_mem T act S hv) fun u hu => ?_
  obtain ⟨f, h0, h1⟩ := exists_sep T hs x.1
  obtain ⟨v, rfl⟩ := qK_surj T act S u
  have c0 := (map_ne_zero_iff _ (IsFractionRing.injective O (FractionRing O))).2 h0
  refine ⟨(algebraMap O (FractionRing O) ((f : X → O) x.1))⁻¹ • (act f).baseChange (FractionRing O) v,
    Submodule.smul_mem _ _ (sep_mem T act h1 v), ?_⟩
  rw [map_smul, ← qK_act, (mem_eig _ _).1 hu, resT_apply, smul_smul, inv_mul_cancel₀ c0, one_smul]
end UpperTheory.GalC.Alg
