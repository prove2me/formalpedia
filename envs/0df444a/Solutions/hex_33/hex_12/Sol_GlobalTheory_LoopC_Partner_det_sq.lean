-- Prove2me | solution 1 for GlobalTheory.LoopC.Partner.det_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:41:05.92735+00:00
-- url     : https://prove2.me/submissions/58ded026-f0b0-426a-be86-8da36dc56cad

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLatticeDiscriminantModuleCardDetSq
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_b6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLeOfSpan
import Definitions.hex_a5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPartnerLift
import Theorems.hex_43.hex_88.Thm_Formalism_HermitianLatticesTheory_dualBasic_mem_dual
import Theorems.hex_a9.hex_65.Thm_GlobalTheory_LoopC_DetCard_idxN_dualInH
import Theorems.hex_04.hex_c6.Thm_GlobalTheory_LoopC_DetCard_isLattice_latIn_span
import Theorems.hex_b4.hex_d7.Thm_GlobalTheory_LoopC_DetCard_main
import Theorems.hex_87.hex_28.Thm_GlobalTheory_Mass_DetAgree_genIdxH_eq_idxN
import Theorems.hex_89.hex_ac.Thm_GlobalTheory_Mass_DetAgree_idxN_dualInH
import Theorems.hex_8f.hex_11.Thm_GlobalTheory_Mass_DetAgree_main
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_8e.hex_ea.Thm_GlobalTheory_Mass_RowPerp_main
import Theorems.hex_b4.hex_01.Thm_GlobalTheory_Mass_RowPerp_swap_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.Partner
open GlobalTheory.Mass GlobalTheory.LoopC.DetCard Formalism.HermitianLatticesTheory
namespace GlobalTheory.LoopC.Partner
theorem _root_.solution {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K)
    (hK : IsCMUnram K) (hs : h.IsSymm) (M : Submodule (𝓞 K) V) (hM : M.FG) (hI : IsIntegralLat h M)
    (hn : ∀ x ∈ Submodule.span K (M : Set V), (∀ y ∈ Submodule.span K (M : Set V), h y x = 0) → x = 0) :
    idxN (dualInH h M) M ≠ 0 ∧ latDetH h M = Real.sqrt (idxN (dualInH h M) M : ℝ) := by
  set U := Submodule.span K (M : Set V) with hU
  have hsU : (hRes h U).IsSymm := ⟨fun x y => hs.eq x y⟩
  have hnU : (hRes h U).Nondegenerate :=
    ⟨fun x hx => Subtype.ext (hn x x.2 fun y hy => RowPerp.swap_zero hs (hx ⟨y, hy⟩)),
      fun x hx => Subtype.ext (hn x x.2 fun y hy => hx ⟨y, hy⟩)⟩
  have a : IsIntLat (hRes h U) (latIn U M) :=
    ⟨isLattice_latIn_span hM rfl, fun x hx y hy => hI x hx y hy⟩
  have n0 := (DiscOrder.main K U _ hK hsU hnU _ a).1
  rw [← idxN_dualInH h hU.symm] at n0
  refine ⟨n0, ?_⟩
  rw [latDetH, DetAgree.genIdxH_eq_idxN _ n0]
  intro x hx
  exact ⟨(dualBasic_mem_dual _ _ _).2 fun y hy => hI y hy x hx, Submodule.subset_span hx⟩
end GlobalTheory.LoopC.Partner
