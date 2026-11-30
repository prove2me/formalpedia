-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.span_eq_of_commens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:22:44.926149+00:00
-- url     : https://prove2.me/submissions/94ab21c5-917e-400b-9678-d655dba9b84f

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_21.hex_8f.Thm_P2M_Formalism_L2_GlobalTheoryTheory_FamRec_int_smul__d0ec9294b898
import Theorems.hex_ee.hex_f1.Thm_P2M_Formalism_L2_GlobalTheoryTheory_FamRec_algMap_ne__a20387bbf805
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
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K)) K
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution {M N : Submodule (𝓞 K) V} (hNM : N ≤ M) {c : 𝓞 K} (hc : c ≠ 0)
    (hcM : ∀ y ∈ M, c • y ∈ N) : Submodule.span K (N : Set V) = Submodule.span K (M : Set V) := by
  apply le_antisymm (Submodule.span_mono hNM)
  refine Submodule.span_le.2 (fun y hy => ?_)
  have h1 : c • y ∈ Submodule.span K (N : Set V) := Submodule.subset_span (hcM y hy)
  have h2 : y = (algebraMap (𝓞 K) K c)⁻¹ • (c • y) := by
    rw [int_smul' c y, smul_smul, inv_mul_cancel₀ (algMap_ne' hc), one_smul]
  rw [h2]
  exact Submodule.smul_mem _ _ h1
end Formalism.L2.GlobalTheoryTheory.FamRec
