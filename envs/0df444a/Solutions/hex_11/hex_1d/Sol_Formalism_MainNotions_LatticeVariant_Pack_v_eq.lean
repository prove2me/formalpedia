-- Prove2me | solution 1 for Formalism.MainNotions.LatticeVariant.Pack.v_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:55:52.429867+00:00
-- url     : https://prove2.me/submissions/ea57d841-dc4b-49a9-bf13-28c566b41426

import Mathlib
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_38.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWHeckeDetFactors
import Definitions.hex_c8.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleySignature
import Definitions.hex_49.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvectorBis
import Definitions.hex_1a.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfMonicRoot
import Definitions.hex_8c.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_LinearIndependentSmulOfNeZero
import Theorems.hex_7c.hex_29.Thm_Formalism_MainNotions_LatticeVariant_isLatIn_spanK
import Theorems.hex_aa.hex_23.Thm_Formalism_MainNotions_LatticeVariant_nval_pow_self
import Theorems.hex_f4.hex_c6.Thm_Formalism_MainNotions_LatticeVariant_isLatIn_vecOf
import Theorems.hex_7e.hex_6d.Thm_Formalism_MainNotions_LatticeVariant_sIdx_of_smul
import Theorems.hex_12.hex_71.Thm_Formalism_MainNotions_LatticeVariant_eq_vecOf_mxB
import Theorems.hex_1a.hex_a8.Thm_Formalism_MainNotions_LatticeVariant_span_basis_eq
import Theorems.hex_b2.hex_d7.Thm_Formalism_MainNotions_LatticeVariant_det_mxB_ne_zero
import Theorems.hex_43.hex_24.Thm_Formalism_MainNotions_LatticeVariant_sIdx_mxB
import Theorems.hex_3a.hex_a5.Thm_Formalism_MainNotions_LatticeVariant_l_ne_zero
import Theorems.hex_12.hex_dc.Thm_Formalism_MainNotions_LatticeVariant_addVal_l_pos_O
import Theorems.hex_47.hex_da.Thm_Formalism_MainNotions_LatticeVariant_Pack_card_eq
import Theorems.hex_62.hex_82.Thm_Formalism_MainNotions_LatticeVariant_Pack_range_es
import Theorems.hex_9b.hex_ff.Thm_Formalism_MainNotions_LatticeVariant_Pack_x_li
import Theorems.hex_7b.hex_1c.Thm_UpperTheory_Reformulated_B_CayleySignature_isLatIn_spanK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeVariant
open Formalism.IrreducibleCountingLemmas.TW
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism.MainNotions.IntegralHeckeForms (HkIdx hkO TwOK T3 IsLatIn sIdx specU)
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
open scoped TensorProduct
open Classical
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} {Y : NExp D.R D.host D.what₂ D.LL0 N X}
  {i : X.Tw} {j : ℕ} {b : Bool} (p : Pack Y i j b)
variable {n : ℕ} (β : Module.Basis (Fin n) (X.O i) p.B) (es : Fin n ≃ ↥p.S)
namespace Formalism.MainNotions.LatticeVariant
namespace Pack
theorem _root_.solution [CharZero (FractionRing (X.O i))] (h12 : AugmentationCompatibility Y) (hi : X.NonzeroIndexPlace i) (hj : j ∈ Finset.Icc 1 D.R.m) :
    p.v = nval (X.O i) (X.l i)
      (mxB β (fun a' => p.x (es a')) (fun a' => p.x_mem h12 hi hj _ (es a').2)).det := by
  have hx := fun a' : Fin n => p.x_mem h12 hi hj _ (es a').2
  have hli := p.x_li es
  have hB : IsLatIn p.B ((Submodule.span (FractionRing (X.O i)) (p.B : Set (Y.Fm i j b))).restrictScalars
      (X.O i)) := isLatIn_spanK p.fg
  have h1 := sIdx_mxB β (X.l i) (fun a' => p.x (es a')) hx hli
  have hzV : IsLatIn (Submodule.span (X.O i) (Set.range fun a' => p.x (es a')))
      ((Submodule.span (FractionRing (X.O i)) (p.B : Set (Y.Fm i j b))).restrictScalars (X.O i)) := by
    rw [eq_vecOf_mxB β (fun a' => p.x (es a')) hx]
    refine isLatIn_vecOf ?_ (det_mxB_ne_zero β _ hx hli)
    rw [span_basis_eq β]
    exact hB
  have hy : ∀ a' : Fin n, p.A (Y.th i j b (es a')) ∈
      (Submodule.span (FractionRing (X.O i)) (p.B : Set (Y.Fm i j b))).restrictScalars (X.O i) := by
    intro a'
    show _ ∈ Submodule.span (FractionRing (X.O i)) (p.B : Set (Y.Fm i j b))
    rw [← p.spn]
    exact Submodule.subset_span ⟨es a', (es a').2, rfl⟩
  have h2 := sIdx_of_smul (y := fun a' : Fin n => p.A (Y.th i j b (es a'))) (z := fun a' => p.x (es a'))
    (X.l i) (pow_ne_zero p.c (l_ne_zero i)) (fun a' => rfl) hli hzV hy hB
  rw [p.range_es es (fun a => p.A (Y.th i j b a))] at h2
  unfold Pack.v Pack.Th
  rw [h2, h1, nval_pow_self _ _ (addVal_l_pos_O i), p.card_eq es]
  ring
end Pack
end Formalism.MainNotions.LatticeVariant
