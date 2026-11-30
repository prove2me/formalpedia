-- Prove2me | solution 1 for GlobalTheory.Mass.finiteClasses_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:04:51.303469+00:00
-- url     : https://prove2.me/submissions/04c4c3af-76ac-44a8-996c-2991758c4c25

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Theorems.hex_54.hex_97.Thm_GlobalTheory_Mass_FiniteClasses_of_isCompact_isOpen
import Theorems.hex_fa.hex_64.Thm_GlobalTheory_Mass_finiteClasses_comap
import Theorems.hex_84.hex_99.Thm_GlobalTheory_Mass_map_swapPts_rat
import Theorems.hex_75.hex_94.Thm_GlobalTheory_Mass_topGroup_fin
import Theorems.hex_be.hex_f3.Thm_GlobalTheory_Mass_isOpen_stdLevel
import Theorems.hex_46.hex_cd.Thm_GlobalTheory_Mass_isCompact_stdLevel
import Theorems.hex_db.hex_c5.Thm_Formalism_UG_Final_AdelicStabFinite
import Theorems.hex_36.hex_58.Thm_Formalism_UG_Final_ClassSetFinite
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG
open GlobalTheory GlobalTheory.Mass
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
variable {σ J}
namespace GlobalTheory.Mass
theorem _root_.solution (hσ : IsCMExt F E σ) (hJ : IsHermND σ J) (hd : IsTotDef σ J)
    {K : Subgroup (HA (Af F) σ J)} (hc : IsCompact (K : Set (HA (Af F) σ J)))
    (ho : IsOpen (K : Set (HA (Af F) σ J))) :
    FiniteClasses (ratIn (Af F) σ J) K := by
  haveI := topGroup_fin σ J
  have hτ : ∀ τ : E →+* ℂ, τ.comp (σ : E →+* E) = (starRingEnd ℂ).comp τ :=
    fun τ => RingHom.ext (hσ.2.2.2 τ)
  have hH : IsHerm (σ : E →+* E) J := Matrix.ext fun i j => hJ.1 i j
  refine FiniteClasses.of_isCompact_isOpen (K := stdLevel σ J) ?_ (isCompact_stdLevel σ J hJ.2)
    (isOpen_stdLevel σ J) hc ho
  rw [stdLevel, finiteClasses_comap _ _ _ (swapPts (Af F) σ J).surjective (swapPts (Af F) σ J).injective.injOn,
    map_swapPts_rat]
  exact ⟨Formalism.UG.Final.ClassSetFinite F E _ σ J hτ hH hJ.2.isUnit hd,
    Formalism.UG.Final.AdelicStabFinite F E _ σ J hτ hH hJ.2.isUnit hd⟩
end GlobalTheory.Mass
