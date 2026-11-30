-- Prove2me | solution 1 for GlobalTheory.ZM.FormsFamily.map_vanIdeal_of_const_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:11:08.882862+00:00
-- url     : https://prove2.me/submissions/77631fbd-cd65-43bc-a45e-9efc98bb101f

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EvalEqZeroOfMemVanIdeal
import Theorems.hex_74.hex_70.Thm_GlobalTheory_ZM_FormsFamily_map_vanIdeal_of_const
import Theorems.hex_c6.hex_6d.Thm_GlobalTheory_ZM_FormsFamily_map_vanIdeal_of_flat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Module
open Function (Injective)
open scoped TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.FormsFamily
variable {R σ Hh : Type} [CommRing R]
namespace GlobalTheory.ZM.FormsFamily
theorem _root_.solution [IsReduced R] [Finite σ] [Finite Hh] (d : ℕ) (p : Hh → σ → R) (ρ : ℚ) (f : R)
    (h : ∀ (K : Type) [Field K] (x : R →+* K), x f ≠ 0 → (dimDeg (vanIdeal d fun h i => x (p h i)) d : ℚ) = ρ)
    (K : Type) [Field K] (x : R →+* K) (hx : x f ≠ 0) :
    (vanIdeal d p).map (map x) = vanIdeal d fun h i => x (p h i) := by
  let A := Localization.Away f
  haveI : Module.Flat R A := IsLocalization.flat A (Submonoid.powers f)
  haveI : IsReduced A := isReduced_localizationPreserves (Submonoid.powers f) A inferInstance
  let x' : A →+* K := IsLocalization.Away.lift f (IsUnit.mk0 _ hx)
  have hx' : x'.comp (algebraMap R A) = x := IsLocalization.Away.lift_comp f _
  have h1 := map_vanIdeal_of_const d (fun h i => algebraMap R A (p h i)) ρ (fun L _ y =>
    h L (y.comp (algebraMap R A)) ((IsLocalization.Away.algebraMap_isUnit (S := A) f).map y).ne_zero) K x'
  rw [← map_vanIdeal_of_flat, Ideal.map_map] at h1
  rw [← hx']
  convert h1 using 2
  · exact RingHom.ext fun F => (map_map _ _ F).symm
  · rfl
end GlobalTheory.ZM.FormsFamily
