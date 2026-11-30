-- Prove2me | solution 1 for GlobalTheory.ExportCompare.partBAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:43:39.796102+00:00
-- url     : https://prove2.me/submissions/88265151-cdbb-415f-9a5e-9b6f064a65ca

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_c9.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ToricLatticeDenominators
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_0d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodPartMemBasisSeries
import Theorems.hex_78.hex_de.Thm_GlobalTheory_ExportCompare_sIdx_map
import Theorems.hex_9c.hex_4f.Thm_GlobalTheory_ExportCompare_eq_sIdx_of_isIdx
import Theorems.hex_3c.hex_4f.Thm_GlobalTheory_ExportCompare_isIdx_sIdx
import Theorems.hex_89.hex_09.Thm_GlobalTheory_ExportCompare_isLatIn_span
import Theorems.hex_28.hex_1d.Thm_GlobalTheory_ExportCompare_toFrac_injective
import Theorems.hex_c6.hex_36.Thm_GlobalTheory_ExportCompare_toFrac_surjective
import Theorems.hex_15.hex_6e.Thm_GlobalTheory_ExportCompare_thetaExt_eq
import Theorems.hex_fa.hex_23.Thm_GlobalTheory_ExportCompare_up_eq
import Theorems.hex_7d.hex_af.Thm_GlobalTheory_ExportCompare_thetaPsi_eq
import Theorems.hex_d4.hex_da.Thm_GlobalTheory_ExportCompare_thetaMt_eq
import Theorems.hex_9f.hex_8c.Thm_GlobalTheory_ExportCompare_ext_baseChange
import Theorems.hex_a8.hex_d4.Thm_GlobalTheory_ExportCompare_isLatIn_toFrac
import Theorems.hex_82.hex_ce.Thm_GlobalTheory_ExportCompare_ext_self
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportCompare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  (Y : NExp D.R D.host D.what₂ D.LL0 N X) (i : X.Tw) (j : ℕ) (b : Bool)
namespace GlobalTheory.ExportCompare
theorem _root_.solution (k : ℕ) (Q : Finset (PlE D.host)) (ψ : GE N →* (X.Ok i k)ˣ) (ε : ℝ)
    (hΘ : Formalism.MainNotions.IntegralHeckeForms.IsLatIn (Formalism.MainNotions.IntegralHeckeForms.eTh Y i j b Set.univ)
      ((Formalism.MainNotions.IntegralHeckeForms.V0 Y i j b).restrictScalars (X.O i)))
    (hQ : Formalism.MainNotions.IntegralHeckeForms.ThPsi Y i j b k Q ψ (away Y i j b Q) = Formalism.MainNotions.IntegralHeckeForms.ThPsi Y i j b k Q ψ Set.univ) :
    ToricLatticeDenominators.partBAt Y i j b k Q ψ ε ↔
      Formalism.MainNotions.IntegralHeckeForms.IdxAt Y i j b Set.univ k Q ψ ε ∧
      Formalism.MainNotions.IntegralHeckeForms.IsLatIn (Formalism.MainNotions.IntegralHeckeForms.eThPsi Y i j b k Q ψ Set.univ)
        (((Formalism.MainNotions.IntegralHeckeForms.V0 Y i j b).restrictScalars (X.O i)).baseChange (X.Ok i k)) ∧
      Formalism.MainNotions.IntegralHeckeForms.InclAt Y i j b Set.univ k Q ψ := by
  have hQ' : Formalism.MainNotions.IntegralHeckeForms.eThPsi Y i j b k Q ψ (away Y i j b Q) = Formalism.MainNotions.IntegralHeckeForms.eThPsi Y i j b k Q ψ Set.univ := by
    rw [Formalism.MainNotions.IntegralHeckeForms.eThPsi, hQ]; rfl
  have hup : ∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra (X.O i) O'] [Algebra (X.Ok i k) O']
      [IsScalarTower (X.O i) (X.Ok i k) O'] (L : Submodule (X.Ok i k) (X.Ok i k ⊗[X.O i] Y.Fm i j b)),
      Submodule.span O' ((LinearMap.rTensor (Y.Fm i j b)
        (IsScalarTower.toAlgHom (X.O i) (X.Ok i k) O').toLinearMap) '' (L : Set _)) = ext Y i j b O' k L := by
    intro O' _ _ _ _ _ _ L
    rw [ext, Set.image_congr fun y _ => up_eq Y i j b O' k y]
  constructor
  · intro h
    refine ⟨fun O' _ _ _ _ _ _ hi hf M hM => ?_, ?_, ?_⟩
    · obtain ⟨x, y, hx, hy, hxy⟩ := (h O' hi).2.2 _ ((isLatIn_toFrac Y i j b O' k hi M).2 hM)
      rw [eq_sIdx_of_isIdx hx, eq_sIdx_of_isIdx hy, thetaPsi_eq, thetaExt_eq,
        sIdx_map _ (toFrac_injective _ _ _), sIdx_map _ (toFrac_injective _ _ _), hQ'] at hxy
      rw [hup]; exact hxy
    · have h1 := (h (X.Ok i k) Function.injective_id).1
      rwa [thetaPsi_eq, isLatIn_toFrac Y i j b _ k Function.injective_id, ext_self, hQ'] at h1
    · have h1 := (h (X.Ok i k) Function.injective_id).2.1
      rwa [thetaPsi_eq, thetaMt_eq, Submodule.map_le_map_iff_of_injective (toFrac_injective _ _ _),
        ext_self, ext_self, hQ'] at h1
  · rintro ⟨h1, h2, h3⟩ O' _ _ _ _ _ _ hf hi
    have := X.Ok_fin i k
    have : Module.Finite (X.O i) O' := Module.Finite.trans (X.Ok i k) O'
    have hi' : Function.Injective (algebraMap (X.O i) O') := by
      rw [IsScalarTower.algebraMap_eq (X.O i) (X.Ok i k) O']
      exact hi.comp (X.Ok_inj i k)
    have l1 : ToricLatticeDenominators.IsLatIn (ToricLatticeDenominators.invariantSpanBaseChange Y i j b O')
        ((ToricLatticeDenominators.ThetaPsi Y i j b O' k Q ψ).map (ToricLatticeDenominators.eExt Y i j b O')) := by
      rw [thetaPsi_eq, isLatIn_toFrac Y i j b O' k hi, hQ', ← ext_baseChange Y i j b O' k]
      exact isLatIn_span hi _ h2
    have l2 : ToricLatticeDenominators.IsLatIn (ToricLatticeDenominators.invariantSpanBaseChange Y i j b O')
        ((ToricLatticeDenominators.ThetaExt Y i j b O').map (ToricLatticeDenominators.eExt Y i j b O')) := by
      rw [thetaExt_eq, isLatIn_toFrac Y i j b O' k hi, Submodule.baseChange_eq_span,
        Submodule.baseChange_eq_span]
      exact isLatIn_span hi' _ hΘ
    refine ⟨l1, ?_, fun M hM => ⟨_, _, isIdx_sIdx _ hM l1, isIdx_sIdx _ hM l2, ?_⟩⟩
    · rw [thetaPsi_eq, thetaMt_eq, hQ']
      exact Submodule.map_mono (Submodule.span_mono (Set.image_mono h3))
    · obtain ⟨M, rfl⟩ : ∃ M', M = Submodule.map (toFrac _ _ O') M' :=
        ⟨_, (Submodule.map_comap_eq_of_surjective (toFrac_surjective _ _ O' hi') M).symm⟩
      have := h1 O' hi hf M ((isLatIn_toFrac Y i j b O' k hi M).1 hM)
      rw [thetaPsi_eq, thetaExt_eq, sIdx_map _ (toFrac_injective _ _ _), sIdx_map _ (toFrac_injective _ _ _),
        hQ', ← hup]
      exact this
end GlobalTheory.ExportCompare
