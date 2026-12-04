-- Prove2me | Definitions.hex_ff.hex_b8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMConj
-- name    : Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMConj
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T10:02:25.198032+00:00
-- url     : https://prove2.me/theorems/ffb878c5-0efe-5a03-b0c6-73a08e8be38a
-- title:
--   MMConj
-- statement:
--   Definitions and structural lemmas for MMConj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMConj.lean

import Definitions.hex_8c.hex_17.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMIsom
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
namespace MMConj
theorem aut_norm {p : ℕ} [Fact p.Prime] (τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : PadicAlgCl p) :
    ‖τ x‖ = ‖x‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  exact (spectralNorm_eq_of_equiv τ x).symm
theorem aut_cont {p : ℕ} [Fact p.Prime] (τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    Continuous ((τ : PadicAlgCl p ≃+* PadicAlgCl p) : PadicAlgCl p →+* PadicAlgCl p) :=
  (AddMonoidHomClass.isometry_of_norm ((τ : PadicAlgCl p ≃+* PadicAlgCl p) : PadicAlgCl p →+* PadicAlgCl p)
    (fun x => aut_norm τ x)).continuous
def extC {p : ℕ} [Fact p.Prime] (τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) : ℂ_[p] →+* ℂ_[p] :=
  UniformSpace.Completion.mapRingHom ((τ : PadicAlgCl p ≃+* PadicAlgCl p) : PadicAlgCl p →+* PadicAlgCl p) (aut_cont τ)
end MMConj
end Formalism.L2.KerInert


