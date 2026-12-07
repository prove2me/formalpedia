-- Prove2me | solution 2 for GlobalTheory.TrEll.BaseChg.exists_isom_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:23:32.903305+00:00
-- url     : https://prove2.me/submissions/0534588f-b21b-4f38-abb1-149a4bbf2b62

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_af.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianIsometryBaseChange
import Theorems.hex_1e.hex_82.Thm_GlobalTheory_TrEll_BaseChg_sigR_map
import Theorems.hex_22.hex_07.Thm_P2M_GlobalTheory_TrEll_BaseChg_mapH_diagH__9122a1f04be4
import Theorems.hex_cd.hex_28.Thm_GlobalTheory_TrEll_BaseChg_exists_natural
import Theorems.hex_68.hex_e7.Thm_GlobalTheory_TrEll_BaseChg_isIsom_map
import Theorems.hex_d8.hex_86.Thm_GlobalTheory_TrEll_BaseChg_torEmb_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_39.hex_94.Thm_P2M_Formalism_DivisionValues_ReductionFirst_InS_star__e6df83696a45


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEll GlobalTheory.TrEll.BaseChg
namespace GlobalTheory.TrEll.BaseChg
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (r n : ℕ) (P : PPol σ r) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (k k' : Type) [CommRing k] [Algebra F k] [CommRing k'] [Algebra F k'] (ψ : k →ₐ[F] k') (x : plusUnits P k) (φ : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)) (h : IsIsom P k J x.1.1 φ), ∃ (x' : plusUnits P k') (φ' : (k' ⊗[F] Fld P) ≃ₗ[k' ⊗[F] E] (Fin n → k' ⊗[F] E)) (h' : IsIsom P k' J x'.1.1 φ'), x'.1.1 = Algebra.TensorProduct.map ψ (AlgHom.id F (Fld P)) x.1.1 ∧ gam h' = mapH σ J ψ (gam h) ∧ ∀ t, torEmb h' (mapH (star' P) (one₁ P) ψ t) = mapH σ J ψ (torEmb h t) := by
  intro F E _ _ _ _ _ σ _ r n P J _ k k' _ _ _ _ ψ x φ h
  obtain ⟨φ', hφ'⟩ := exists_natural P ψ φ
  have hx : sigR k (star' P) x.1.1 = x.1.1 := congrArg Units.val x.2
  let x' : plusUnits P k' := ⟨Units.map (mapL P ψ).toMonoidHom x.1, by
    show Units.map (sigR k' (star' P)).toMonoidHom (Units.map (mapL P ψ).toMonoidHom x.1) = Units.map (mapL P ψ).toMonoidHom x.1
    apply Units.ext
    show sigR k' (star' P) (mapL P ψ x.1.1) = mapL P ψ x.1.1
    rw [sigR_map, hx]⟩
  have h' : IsIsom P k' J x'.1.1 φ' := isIsom_map P ψ h hφ'
  have ht : ∀ t, torEmb h' (mapH (star' P) (one₁ P) ψ t) = mapH σ J ψ (torEmb h t) := torEmb_map P ψ h h' hφ'
  refine ⟨x', φ', h', rfl, ?_, ht⟩
  show torEmb h' (diagH (star' P) (one₁ P) k' (alphaRat P)) = mapH σ J ψ (torEmb h (diagH (star' P) (one₁ P) k (alphaRat P)))
  rw [← mapH_diagH' ψ, ht]
end GlobalTheory.TrEll.BaseChg
