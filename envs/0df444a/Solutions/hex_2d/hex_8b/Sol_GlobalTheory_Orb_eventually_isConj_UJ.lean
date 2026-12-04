-- Prove2me | solution 1 for GlobalTheory.Orb.eventually_isConj_UJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:00:14.808042+00:00
-- url     : https://prove2.me/submissions/694ed412-5a46-44bb-a052-0c4e10a0e8ba

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SecondCountableAndT2LocalField
import Definitions.hex_68.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeftMulMatrixTransfer
import Definitions.hex_c7.hex_06.Def_Formalism_RealPlaceAnalysis_InstMeasurableSpaceUJ
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Theorems.hex_6d.hex_91.Thm_GlobalTheory_Orb_IsRegSS_exists_intertwiner
import Theorems.hex_46.hex_4a.Thm_GlobalTheory_Orb_eventually_exists_unitary
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_d6.hex_d6.Thm_GlobalTheory_ClassParam_exists_cyclic
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Matrix Polynomial GlobalTheory.AdelicU NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.ClassParam (krylov exists_cyclic)
open Formalism.UG (cT IsHerm cT_mul cT_one)
open scoped TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable (k : Type) [NontriviallyNormedField k] [CompleteSpace k] {A n : Type} [CommRing A] [Algebra k A]
  [FiniteDimensional k A] [TopologicalSpace A] [IsTopologicalRing A] [ContinuousSMul k A] [T2Space A]
  [Fintype n] [DecidableEq n] {σ : A →+* A} {J : Matrix n n A}
namespace GlobalTheory.Orb
theorem _root_.solution (h2 : (2 : k) ≠ 0) (hk : ∀ (c : k) a, σ (c • a) = c • σ a) (hσ : ∀ a, σ (σ a) = a)
    (hJ : IsHerm σ J) (hd : IsUnit J.det) {g : Formalism.UG.UJ σ J} (hg : IsRegSS g.1.1) :
    ∀ᶠ h : Formalism.UG.UJ σ J in 𝓝 g, h.1.1.charpoly = g.1.1.charpoly → IsConj g h := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k _
  let s : Matrix n n A →ₗ[k] Matrix n n A :=
    { toFun := fun a => J⁻¹ * cT σ a * J
      map_add' := fun a b => by
        rw [show cT σ (a + b) = cT σ a + cT σ b from Matrix.ext fun i j => map_add σ _ _, mul_add, add_mul]
      map_smul' := fun c a => by
        rw [show cT σ (c • a) = c • cT σ a from Matrix.ext fun i j => hk _ _, mul_smul_comm, smul_mul_assoc]; rfl }
  have hs : ∀ a, J * s a = cT σ a * J := fun a => by
    change J * (J⁻¹ * cT σ a * J) = _
    rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ hd]
  have hu := (isUnit_iff_isUnit_det _).2 hd
  have hm : ∀ a b, s (a * b) = s b * s a := fun a b => hu.mul_left_cancel (by
    rw [hs, ← mul_assoc, hs, mul_assoc, hs, _root_.Formalism.UG.cT_mul, mul_assoc])
  have hcc : ∀ a : Matrix n n A, cT σ (cT σ a) = a := fun a => Matrix.ext fun i j => hσ _
  have hss : ∀ a, s (s a) = a := fun a => hu.mul_left_cancel (by
    have := congrArg (cT σ) (hs a)
    rwa [_root_.Formalism.UG.cT_mul, _root_.Formalism.UG.cT_mul, hcc, show cT σ J = J from hJ, ← hs] at this)
  have hU : ∀ u : GL n A, u ∈ Formalism.UG.UJ σ J ↔ s u * u = 1 := fun u => by
    change cT σ u.1 * J * u.1 = J ↔ _
    rw [← hs, mul_assoc, ← hu.mul_right_inj (b := s u * u), mul_one]
  obtain ⟨Y, hY, h1, hi⟩ := hg.exists_intertwiner
  have hc : Tendsto (fun h : Formalism.UG.UJ σ J => Y h.1.1) (𝓝 g) (𝓝 1) :=
    (hY.comp (Units.continuous_val.comp continuous_subtype_val)).tendsto' _ _ h1
  filter_upwards [hc.eventually (eventually_exists_unitary h2 s hm hss (mul_eq_one_comm.1 ((hU _).1 g.2)))]
    with h hh e
  obtain ⟨u, hu1, hu2⟩ := hh _ ((hU _).1 h.2) (hi _ e)
  exact isConj_iff.2 ⟨⟨u, (hU u).2 hu1⟩, mul_inv_eq_iff_eq_mul.2 (Subtype.ext (Units.ext hu2.symm))⟩
end GlobalTheory.Orb
