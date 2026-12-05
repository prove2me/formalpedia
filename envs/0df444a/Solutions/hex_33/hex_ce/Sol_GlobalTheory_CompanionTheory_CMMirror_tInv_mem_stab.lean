-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CMMirror.tInv_mem_stab
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:40:31.698166+00:00
-- url     : https://prove2.me/submissions/27ed4a73-1dba-4e2b-acc0-33a764da9958

import Mathlib
import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Definitions.hex_bc.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantMultiplierMirabolic
import Theorems.hex_d6.hex_ed.Thm_GlobalTheory_CompanionTheory_CMMirror_tInv_coe
import Theorems.hex_2b.hex_be.Thm_GlobalTheory_CompanionTheory_CMMirror_tInv_inv_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CMMirror
open Matrix PositivityTheory.RgEis
open scoped NumberField.AdeleRing
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
variable {R R' : Type} [CommRing R] [CommRing R'] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem solution (g : GL ι R) (s : Set ι) : tInv g ∈ stab R s ↔ g ∈ stab R sᶜ := by
  constructor
  · intro h r hr c hc
    have hr' : r ∈ s := by simpa using hr
    have := h c hc r hr'
    rw [tInv_inv_coe, tInv_coe] at this
    exact ⟨this.2, this.1⟩
  · intro h r hr c hc
    have := h c (by simpa using hc) r hr
    rw [tInv_inv_coe, tInv_coe]
    exact ⟨this.2, this.1⟩
