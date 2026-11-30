-- Prove2me | Definitions.hex_fd.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModHomeo
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModHomeo
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T12:55:08.319434+00:00
-- url     : https://prove2.me/theorems/fd7ac0f6-3e78-508e-a3b0-23cda5abb1b9
-- title:
--   Mod Homeo
-- statement:
--   Definitions and structural lemmas for Mod Homeo, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ModHomeo.lean

import Mathlib
import Definitions.hex_0e.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_HeisenbergCoordinatesMul
import Definitions.hex_5a.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModTop
import Theorems.hex_a1.hex_b6.Thm_P2M_PI_VolSemiDirect_W_Md_continuous_toMatrix__L_c61204fe0631
import Theorems.hex_be.hex_6e.Thm_PI_VolSemiDirect_W_Md_continuous_gram_add
import Theorems.hex_39.hex_f8.Thm_PI_VolSemiDirect_W_Md_continuous_gram_shift
import Theorems.hex_fa.hex_bd.Thm_PI_VolSemiDirect_W_Md_continuous_into_HA
import Theorems.hex_85.hex_3d.Thm_PI_VolSemiDirect_W_Md_continuous_phiS_raw
import Theorems.hex_c6.hex_99.Thm_PI_VolSemiDirect_W_Md_continuous_phiW_raw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.VolSemiDirect.W.Md
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
open scoped TensorProduct
section Homeo
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]
  [TopologicalSpace R] [IsTopologicalRing R] [IsTopologicalRing (R ⊗[F] E)]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E} {r : ℕ} {P : Frame E M r} {T : F}
  (hσσ : ∀ x, σ (σ x) = x) (hJ : IsHermND σ J) (hP : P.IsStd σ J T) (h2 : (2 : E) ≠ 0)
theorem continuous_wv_phiW :
    Continuous fun n : FrameUnipotentSubgroup R σ J P => wv (phiW hσσ hJ hP n) :=
  continuous_phiW_raw R σ J P T
theorem continuous_phiW : Continuous fun n : FrameUnipotentSubgroup R σ J P => phiW hσσ hJ hP n :=
  continuous_pi fun b => continuous_induced_rng.2
    ((continuous_apply b).comp (continuous_wv_phiW hσσ hJ hP))
theorem continuous_phiSv : Continuous fun n : FrameUnipotentSubgroup R σ J P => phiSv hσσ hJ hP n :=
  continuous_gram_add R σ J (half F E R) (continuous_wv_phiW hσσ hJ hP)
    (continuous_phiS_raw R σ J P)
theorem continuous_phiS : Continuous fun n : FrameUnipotentSubgroup R σ J P => phiS hσσ hJ hP h2 n :=
  continuous_induced_rng.2 (continuous_phiSv hσσ hJ hP)
theorem continuous_nG :
    Continuous fun p : (Fin r → Wsub R σ J P) × Sk R σ r => nG hσσ hJ hP h2 p.1 p.2 := by
  apply continuous_into_HA hJ
  have hw : Continuous fun p : (Fin r → Wsub R σ J P) × Sk R σ r => wv p.1 :=
    continuous_pi fun a => continuous_subtype_val.comp ((continuous_apply a).comp continuous_fst)
  have hc : Continuous fun p : (Fin r → Wsub R σ J P) × Sk R σ r =>
      (p.2 : Fin r → Fin r → R ⊗[F] E) :=
    continuous_subtype_val.comp continuous_snd
  exact continuous_toMatrix'_L R σ J P T hw (continuous_gram_shift R σ J (half F E R) hw hc)
def coordHomeo : FrameUnipotentSubgroup R σ J P ≃ₜ ((Fin r → Wsub R σ J P) × Sk R σ r) where
  toEquiv := coordEquiv hσσ hJ hP h2
  continuous_toFun :=
    (continuous_phiW hσσ hJ hP).prodMk (continuous_phiS hσσ hJ hP h2)
  continuous_invFun := continuous_induced_rng.2 (continuous_nG hσσ hJ hP h2)
end Homeo
end PI.VolSemiDirect.W.Md


