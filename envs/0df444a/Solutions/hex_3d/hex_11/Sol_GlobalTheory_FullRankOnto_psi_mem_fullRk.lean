-- Prove2me | solution 1 for GlobalTheory.FullRankOnto.psi_mem_fullRk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:53:45.312412+00:00
-- url     : https://prove2.me/submissions/7d5e3926-cf59-4deb-8bb3-98b5b6a819b8

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_d9.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaStdMaxParab
import Definitions.hex_ea.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankZetaSurjective
import Theorems.hex_b8.hex_a1.Thm_GlobalTheory_FullRankOnto_psi_eq_zero
import Theorems.hex_c6.hex_90.Thm_GlobalTheory_FullRankOnto_isLocallyConstant_psi
import Theorems.hex_80.hex_39.Thm_GlobalTheory_FullRankOnto_hasCompactSupport_psi
import Theorems.hex_da.hex_96.Thm_GlobalTheory_FullRankOnto_rank_zeroth_component_eq
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.SplitWeil
open scoped Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.FullRankOnto
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}
local notation "Yo" => GlobalTheory.FullRankCoinv.Y0 k n d
variable {ν : kˣ →* ℂˣ} {f : GL (Fin d) k → ℂ}
namespace GlobalTheory.FullRankOnto
theorem _root_.solution (hnd : n ≤ d) (hf : f ∈ GlobalTheory.FullRankCoinv.indSp k n d ν) :
    psi f ∈ GlobalTheory.FullRankCoinv.fullRk k n d := by
  refine ⟨⟨isLocallyConstant_psi hnd hf, hasCompactSupport_psi⟩, fun Y hY => psi_eq_zero ?_⟩
  rintro ⟨κ, _, rfl⟩
  exact hY (by rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).1 κ.isUnit), rank_zeroth_component_eq hnd])
end GlobalTheory.FullRankOnto
