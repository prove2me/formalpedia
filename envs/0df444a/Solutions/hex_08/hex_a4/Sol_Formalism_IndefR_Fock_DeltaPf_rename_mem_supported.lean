-- Prove2me | solution 1 for Formalism.IndefR.Fock.DeltaPf.rename_mem_supported
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:10:14.524698+00:00
-- url     : https://prove2.me/submissions/43722226-5b3f-4d5f-8752-259fd684062a

import Definitions.hex_57.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_SquareNormIntegralNonneg
import Definitions.hex_f7.hex_f9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HookBound
import Definitions.hex_2d.hex_4c.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_DeltaPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.DeltaPf
open Formalism.REAL
namespace Formalism.IndefR.Fock.DeltaPf
theorem _root_.solution {σ τ : Type*} (i : σ → τ) (f : MvPolynomial σ ℂ) :
    rename i f ∈ supported ℂ (Set.range i) := by
  classical
  rw [MvPolynomial.mem_supported]
  intro v hv
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename i f (Finset.mem_coe.1 hv))
  exact ⟨w, rfl⟩
end Formalism.IndefR.Fock.DeltaPf
