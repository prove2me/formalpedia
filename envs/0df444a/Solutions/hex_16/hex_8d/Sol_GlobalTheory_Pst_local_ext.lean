-- Prove2me | solution 1 for GlobalTheory.Pst.local_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:55:37.701821+00:00
-- url     : https://prove2.me/submissions/f2d4fdd3-134f-4f2d-8140-f203bd0f8b1c

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_de.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemFiniteCocyclesIffBcrisTensorCoboundary
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Theorems.hex_69.hex_5e.Thm_GlobalTheory_Pst_finrank_DdR_ext
import Theorems.hex_47.hex_34.Thm_GlobalTheory_Pst_isCrys_ext_iff
import Theorems.hex_59.hex_8d.Thm_GlobalTheory_Pst_multV_ext
import Theorems.hex_80.hex_fb.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_exists_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.CoeffExt
open Formalism.MainNotions.N (mapRep iotaOQ LocTie)
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
variable {Gw : Subgroup (Ω ≃ₐ[E] Ω)} (Bw : LocBridge l E Ω Gw O) {m : ℕ}
namespace GlobalTheory.Pst
theorem _root_.solution {L₁ L₂ : FinExt l} (h : L₁.1 ≤ L₂.1) (r : ↥Gw →* GL (Fin m) ↥L₁.1) :
    (Bw.IsCrysE P L₂ (mapRep (IntermediateField.inclusion h).toRingHom r) ↔ Bw.IsCrysE P L₁ r) ∧
    (Bw.IsdRE P L₂ (mapRep (IntermediateField.inclusion h).toRingHom r) ↔ Bw.IsdRE P L₁ r) ∧
    (Bw.IsPotCrysE P L₂ (mapRep (IntermediateField.inclusion h).toRingHom r) ↔ Bw.IsPotCrysE P L₁ r) ∧
    ∀ (τ : ↥Bw.Kw.1 →ₐ[ℚ_[l]] ↥L₁.1) (a : ℤ),
      Bw.multE P L₂ (mapRep (IntermediateField.inclusion h).toRingHom r)
        ((IntermediateField.inclusion h).comp τ) a = Bw.multE P L₁ r τ a := by
  let _ : Algebra ↥L₁.1 ↥L₂.1 := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower ℚ_[l] ↥L₁.1 ↥L₂.1 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := L₂.2
  have : FiniteDimensional ↥L₁.1 ↥L₂.1 := Module.Finite.of_restrictScalars_finite ℚ_[l] _ _
  have hρ : ∀ g, ∃ M : Matrix (Fin m) (Fin m) ↥L₁.1, (∀ x, Bw.repE L₁ r g x = M.mulVec x) ∧
      ∀ x, Bw.repE L₂ (mapRep (IntermediateField.inclusion h).toRingHom r) g x =
        (M.map (algebraMap ↥L₁.1 ↥L₂.1)).mulVec x :=
    fun g => ⟨r (Bw.e.symm g), fun _ => rfl, fun _ => rfl⟩
  refine ⟨isCrys_ext_iff _ hρ, ?_, exists_congr fun K' => exists_congr fun hK =>
    isCrys_ext_iff _ fun g => hρ _, fun τ a => multV_ext _ hρ _ _ (fun _ => rfl) a⟩
  rw [LocBridge.IsdRE, LocBridge.IsdRE, finrank_DdR_ext _ hρ]
end GlobalTheory.Pst
