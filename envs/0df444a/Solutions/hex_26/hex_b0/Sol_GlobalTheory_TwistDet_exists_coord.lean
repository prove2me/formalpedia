-- Prove2me | solution 1 for GlobalTheory.TwistDet.exists_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:06:47.20437+00:00
-- url     : https://prove2.me/submissions/5bd92f93-cf0a-4a13-ac6d-10500cd1c764

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSpanMatrixEqValDet
import Definitions.hex_61.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubgroupIsUnit
import Definitions.hex_84.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalOneSubOne
import Theorems.hex_cd.hex_f0.Thm_GlobalTheory_TwistDet_specU_rTensor
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_09.hex_1e.Thm_GlobalTheory_TwistDet_exists_coords
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistDet
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  {Y : NExp D.R D.host D.what₂ D.LL0 N X} {i : X.Tw} {j : ℕ} {b : Bool} {n : ℕ}
variable {A : Module.End (X.O i) (Y.Fm i j b)} {bs : Fin n → Y.Fm i j b} {e : Fin n → Y.Dat i j b} {x : X.O i}
namespace GlobalTheory.TwistDet
theorem _root_.solution {Ball : Submodule (X.O i) (Y.Fm i j b)}
    (hA : Ball.map A ≤ Submodule.span (X.O i) (Set.range bs)) {ι : Type} [Fintype ι] (P : ι → PlE D.host)
    (Q : Finset (PlE D.host)) (M : ℕ)
    (hx : ∀ a, x • Y.thU i j b Q M (e a) ∈ LinearMap.range (Ball.subtype.rTensor _)) :
    ∃ m : Matrix (Fin n) (Fin n) (MvPolynomial ι (X.O i)), ∀ (k : ℕ) (u : ι → (X.Ok i k)ˣ)
      (χ : Multiplicative (DelQM D.host (X.l i) Q M) →* (X.Ok i k)ˣ), IsChi P Q u χ →
      Coord A bs e x Q M k χ (m.map (MvPolynomial.aeval fun q => (u q : X.Ok i k) - 1)) := by
  have h1 : ∀ a, A.rTensor _ (x • Y.thU i j b Q M (e a)) ∈
      LinearMap.range ((Submodule.span (X.O i) (Set.range bs)).subtype.rTensor
        (AddMonoidAlgebra (X.O i) (DelQM D.host (X.l i) Q M))) := by
    intro a
    obtain ⟨w, hw⟩ := hx a
    refine ⟨(A.restrict fun v hv => hA (Submodule.mem_map_of_mem hv)).rTensor _ w, ?_⟩
    rw [← hw, ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply]
    rfl
  choose m hm using fun a => exists_coords bs P Q _ (h1 a)
  refine ⟨Matrix.of fun c a => m a c, fun k u χ hχ a => ?_⟩
  have := hm a (X.Ok i k) u χ hχ
  rw [algebraMap_smul, ← (A.baseChange (X.Ok i k)).map_smul_of_tower, ← map_smul, ← specU_rTensor]
  exact this
end GlobalTheory.TwistDet
