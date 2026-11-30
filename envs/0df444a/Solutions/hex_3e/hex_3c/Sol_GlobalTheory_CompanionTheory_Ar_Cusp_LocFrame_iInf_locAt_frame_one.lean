-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.iInf_locAt_frame_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:59:26.008313+00:00
-- url     : https://prove2.me/submissions/7b29aaa9-b850-462a-9ca5-edccc2830380

import Mathlib
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_b2.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_SemilocalProjection_HidaSetting
import Definitions.hex_8c.hex_b9.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ExistsIntSmulIsAdicIntegralInTensorBasis
import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Theorems.hex_17.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_place_le_one_iff
import Theorems.hex_f1.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_place_int_le_one
import Theorems.hex_34.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_mem_locAt_frame_one
import Theorems.hex_0b.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_mem_frame_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
variable {L : Type} [Field L] [NumberField L]
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
theorem _root_.solution : ⨅ v : FinitePlace L, locAt v (frame (1 : Matrix (Fin n) (Fin n) L)) = frame 1 := by
  ext x
  rw [Submodule.mem_iInf, mem_frame_one]
  simp only [mem_locAt_frame_one]
  constructor
  · intro h i
    obtain ⟨r, hr⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 L) (K := L)
      (x := x i) (h := fun w => by
        have := (place_le_one_iff (FinitePlace.mk w) (x i)).mp (h (FinitePlace.mk w) i)
        rwa [FinitePlace.maximalIdeal_mk] at this)
    exact ⟨r, hr.symm⟩
  · intro h w i
    obtain ⟨r, hr⟩ := h i
    rw [hr]
    exact place_int_le_one w r
end GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
