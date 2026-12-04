-- Prove2me | solution 1 for GlobalTheory.Orb.eventually_exists_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:28:31.784779+00:00
-- url     : https://prove2.me/submissions/da5b082d-7f56-4276-b046-cc037e067a18

import Mathlib
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_46.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormEqFixedUnitHenselian
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormEqXModMonicOfAdicCompleteInvolution
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_06.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCyclicOfFiniteQuotient
import Theorems.hex_29.hex_b5.Thm_Formalism_MainNotions_Lnk_Mod_mem_lifts
import Theorems.hex_d6.hex_d6.Thm_GlobalTheory_ClassParam_exists_cyclic
import Theorems.hex_c6.hex_11.Thm_GlobalTheory_ClassParam_krylov_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Matrix Polynomial GlobalTheory.AdelicU NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.ClassParam (krylov exists_cyclic krylov_map)
open Formalism.UG (cT IsHerm cT_mul cT_one)
open scoped TensorProduct Topology Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.Orb
theorem _root_.solution (p : E[X]) : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite,
    ∃ q : (intLoc F E v)[X], q.map (intLoc F E v).subtype = p.map (inclR (Fv F v)) := by
  filter_upwards [(eventually_all_finset p.support).2 fun i _ => eventually_one_tmul_mem_intLoc (F := F) (p.coeff i)]
    with v hv
  refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => ?_)
  rw [coeff_map]
  by_cases hi : i ∈ p.support
  · exact ⟨⟨_, hv i hi⟩, rfl⟩
  · exact ⟨0, by rw [notMem_support_iff.1 hi, map_zero, map_zero]⟩
end GlobalTheory.Orb
