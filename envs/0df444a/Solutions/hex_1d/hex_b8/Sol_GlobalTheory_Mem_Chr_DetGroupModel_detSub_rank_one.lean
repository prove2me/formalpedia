-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.DetGroupModel.detSub_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:49:27.880158+00:00
-- url     : https://prove2.me/submissions/1d022293-5f10-4405-84f7-896d87b27b4a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_92.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowEqOneOfUnitary
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DeterminantCharacterUnitaryApply
import Theorems.hex_7a.hex_2f.Thm_GlobalTheory_Mem_Chr_det_mem_detSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Chr.DetGroupModel
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.Mem.Chr.DetGroupModel
theorem _root_.solution (u : L) :
    detSub (Submodule.span (𝓞 L) {(fun _ => u : Fin 1 → L)}) = Submodule.span (𝓞 L) {u} := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro z ⟨x, hx, rfl⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hx 0)
    refine Submodule.mem_span_singleton.2 ⟨a, ?_⟩
    rw [Matrix.det_fin_one]
    exact congrFun ha 0
  · refine Submodule.span_le.2 ?_
    rintro z rfl
    have := det_mem_detSub (M := Submodule.span (𝓞 L) {(fun _ => z : Fin 1 → L)}) (fun _ _ => z)
      (fun _ => Submodule.mem_span_singleton_self _)
    rwa [Matrix.det_fin_one] at this
end GlobalTheory.Mem.Chr.DetGroupModel
