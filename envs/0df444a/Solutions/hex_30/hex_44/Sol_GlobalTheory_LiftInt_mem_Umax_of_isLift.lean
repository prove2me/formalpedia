-- Prove2me | solution 1 for GlobalTheory.LiftInt.mem_Umax_of_isLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:49:50.035993+00:00
-- url     : https://prove2.me/submissions/ad857bbb-ef80-4027-8a73-961cee1cceab

import Mathlib
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_a2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevel
import Definitions.hex_fc.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemMaximalCompactUnitaryOfSplitPlaceLift
import Theorems.hex_7d.hex_a7.Thm_GlobalTheory_LiftInt_det_sub_lt
import Theorems.hex_fa.hex_c8.Thm_GlobalTheory_LiftInt_adjugate_le_one
import Theorems.hex_53.hex_ef.Thm_GlobalTheory_LiftInt_intCast_le_one
import Theorems.hex_87.hex_ee.Thm_GlobalTheory_LiftInt_intCast_eq_one
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ad.hex_a2.Thm_GlobalTheory_TSetFin_mem_Umax_of_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LiftInt
namespace GlobalTheory.LiftInt
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (s : ReciprocityTheory.Aut.SplitPlace L) (g : ℕ), g.Prime → ((g : 𝓞 L) ∈ s.w.asIdeal) → ∀ (x : Formalism.AUTREP.GAf L n) (γ : GL (Fin n) (ZMod g)), GlobalTheory.LabPin.IsLift s x γ → x ∈ ReciprocityTheory.Aut.Umax L n := by
  intro L _ _ _ n s g hp hg x γ hx
  obtain ⟨htriv, hred⟩ := hx
  haveI : Fact g.Prime := ⟨hp⟩
  set A : Matrix (Fin n) (Fin n) (s.v.adicCompletion (maximalRealSubfield L)) :=
    ((s.loc n x : GL (Fin n) (s.v.adicCompletion (maximalRealSubfield L))) :
      Matrix (Fin n) (Fin n) (s.v.adicCompletion (maximalRealSubfield L))) with hAdef
  let M : Matrix (Fin n) (Fin n) ℤ := fun i j => (((γ : Matrix (Fin n) (Fin n) (ZMod g)) i j).val : ℤ)
  let B : Matrix (Fin n) (Fin n) (s.v.adicCompletion (maximalRealSubfield L)) :=
    M.map (Int.castRingHom _)
  have hB : ∀ i j, Valued.v (B i j) ≤ 1 := fun i j => intCast_le_one s _
  have hAB : ∀ i j, Valued.v (A i j - B i j) < 1 := by
    intro i j
    have := hred i j
    have e : B i j = ((((γ : Matrix (Fin n) (Fin n) (ZMod g)) i j).val : ℕ) :
        s.v.adicCompletion (maximalRealSubfield L)) := by
      change (((M i j : ℤ)) : s.v.adicCompletion (maximalRealSubfield L)) = _
      exact Int.cast_natCast _
    rw [e]
    exact this
  have hA : ∀ i j, Valued.v (A i j) ≤ 1 := by
    intro i j
    have e : A i j = (A i j - B i j) + B i j := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le (hAB i j).le (hB i j))
  have hdetB : B.det = ((M.det : ℤ) : s.v.adicCompletion (maximalRealSubfield L)) :=
    (RingHom.map_det (Int.castRingHom (s.v.adicCompletion (maximalRealSubfield L))) M).symm
  have hMγ : M.map (Int.castRingHom (ZMod g)) = (γ : Matrix (Fin n) (Fin n) (ZMod g)) := by
    ext i j
    change (((M i j : ℤ)) : ZMod g) = _
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hdetM : ((M.det : ℤ) : ZMod g) = (γ : Matrix (Fin n) (Fin n) (ZMod g)).det := by
    rw [← hMγ]
    exact RingHom.map_det (Int.castRingHom (ZMod g)) M
  have hne : ¬ (g : ℤ) ∣ M.det := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hdetM]
    exact (Matrix.isUnits_det_units γ).ne_zero
  have hvB : Valued.v B.det = 1 := by rw [hdetB]; exact intCast_eq_one s g hp hg _ hne
  have hvA : Valued.v A.det = 1 := by
    have hd := det_sub_lt Valued.v A B hA hB hAB
    have e : A.det = (A.det - B.det) + B.det := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hvB]; exact hd), hvB]
  refine GlobalTheory.TSetFin.mem_Umax_of_loc s x htriv hA ?_
  intro i j
  rw [map_inv, Matrix.coe_units_inv, ← hAdef, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, map_mul,
    Ring.inverse_eq_inv', map_inv₀, hvA, inv_one, one_mul]
  exact adjugate_le_one Valued.v A hA i j
end GlobalTheory.LiftInt
