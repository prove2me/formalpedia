-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SatGramActL.nlam_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:32:25.036342+00:00
-- url     : https://prove2.me/submissions/d3249dfc-0e9a-4bb0-b129-d908ee51f68f

import Mathlib
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_5b.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActRRep
import Definitions.hex_50.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLStmt
import Theorems.hex_be.hex_f2.Thm_Formalism_L2_SG_Pf_SatGramActL_fix_xflag
import Theorems.hex_db.hex_a8.Thm_Formalism_L2_SG_Pf_SatGramActL_fix_xsp
import Theorems.hex_e7.hex_3f.Thm_Formalism_L2_SG_Pf_SatGramActL_inv_fix
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.NormCut Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SatGramActL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {Λ : Submodule (𝓞 E) S.V}
  {r : ℕ} {T : E} {F : LFlag S r T}
namespace Formalism.L2.SG.Pf.SatGramActL
theorem _root_.solution {β n : S.V ≃ₗ[E] S.V} (hβ : β ∈ Saturated.AutF Λ F) (hn : n ∈ NLam Λ F) :
    β * n * β⁻¹ ∈ NLam Λ F := by
  unfold NLam at hn ⊢
  obtain ⟨hA, hF, hX⟩ := hn
  have hB := hβ
  unfold Saturated.AutF at hB
  obtain ⟨hBA, -, -⟩ := hB
  unfold IsAutLam at hA hBA
  obtain ⟨hAi, hAg⟩ := hA
  obtain ⟨hBi, hBg⟩ := hBA
  have hmap : ∀ (a b : S.V ≃ₗ[E] S.V) (L : Submodule (𝓞 E) S.V),
      HermitianLatticesTheory.gmap (a * b) L = HermitianLatticesTheory.gmap a (HermitianLatticesTheory.gmap b L) := by
    intro a b L
    unfold HermitianLatticesTheory.gmap
    rw [← Submodule.map_comp]
    rfl
  have hone : ∀ L : Submodule (𝓞 E) S.V, HermitianLatticesTheory.gmap (1 : S.V ≃ₗ[E] S.V) L = L := by
    intro L
    unfold HermitianLatticesTheory.gmap
    have h1 : ((1 : S.V ≃ₗ[E] S.V) : S.V →ₗ[E] S.V).restrictScalars (𝓞 E) = LinearMap.id :=
      LinearMap.ext fun _ => rfl
    rw [h1, Submodule.map_id]
  have hBinv : HermitianLatticesTheory.gmap β⁻¹ Λ = Λ := by
    calc HermitianLatticesTheory.gmap β⁻¹ Λ = HermitianLatticesTheory.gmap β⁻¹ (HermitianLatticesTheory.gmap β Λ) := by rw [hBg]
      _ = Λ := by rw [← hmap, inv_mul_cancel, hone]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact mul_mem (mul_mem hBi hAi) (inv_mem hBi)
  · rw [hmap, hmap, hBinv, hAg, hBg]
  · intro j x hx
    have hx1 : β x = x := fix_xflag hβ (j + 1) x hx
    have hxi : β⁻¹ x = x := inv_fix hx1
    have hd := hF j x hx
    have hfix : β (n x - x) = n x - x := fix_xflag hβ j _ hd
    have hc : (β * n * β⁻¹) x - x = β (n x - x) := by
      rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, hxi, map_sub, hx1]
    rw [hc, hfix]
    exact hd
  · intro x hx
    have hiso : ∀ a b, S.hT (β a) (β b) = S.hT a b := hBi
    have hxo : ∀ v ∈ Xsp F, S.hT v x = 0 := by
      intro v hv
      unfold orth at hx
      have h1 := (Submodule.mem_iInf _).1 hx v
      have h2 := (Submodule.mem_iInf _).1 h1 hv
      exact LinearMap.mem_ker.1 h2
    have hβy : β (β⁻¹ x) = x := by
      rw [← LinearEquiv.mul_apply, mul_inv_cancel]
      rfl
    have hy : β⁻¹ x ∈ orth S (Xsp F) := by
      unfold orth
      rw [Submodule.mem_iInf]
      intro v
      rw [Submodule.mem_iInf]
      intro hv
      rw [LinearMap.mem_ker]
      have hv' : β v = v := fix_xsp hβ v hv
      rw [← hiso v (β⁻¹ x), hv', hβy]
      exact hxo v hv
    have hd := hX (β⁻¹ x) hy
    have hfix : β (n (β⁻¹ x) - β⁻¹ x) = n (β⁻¹ x) - β⁻¹ x := fix_xsp hβ _ hd
    have hc : (β * n * β⁻¹) x - x = β (n (β⁻¹ x) - β⁻¹ x) := by
      rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, map_sub, hβy]
    rw [hc, hfix]
    exact hd
end Formalism.L2.SG.Pf.SatGramActL
