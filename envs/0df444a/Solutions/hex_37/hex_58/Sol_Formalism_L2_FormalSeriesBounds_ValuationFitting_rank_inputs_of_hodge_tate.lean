-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.ValuationFitting.rank_inputs_of_hodge_tate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:41:14.887808+00:00
-- url     : https://prove2.me/submissions/85aa7393-786b-47b6-88c4-5228ac5db57c

import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_CharacterGerms_CharacteristicFromRanks
import Definitions.hex_ab.hex_00.Def_ReciprocityTheory_DualLattices_LengthDegreeAbelianVariety
import Definitions.hex_46.hex_1f.Def_ReciprocityTheory_DualLattices_U10
import Definitions.hex_9e.hex_96.Def_ReciprocityTheory_DualLattices_KilledGen
import Definitions.hex_0c.hex_62.Def_ReciprocityTheory_DualLattices_IdemGen
import Definitions.hex_45.hex_14.Def_ReciprocityTheory_DualLattices_LenEx
import Definitions.hex_5b.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_FittingIdeal_DetMulMemFitt0
import Definitions.hex_c3.hex_57.Def_Formalism_LocalToGlobal_CharacterGerms_PlugUP
import Theorems.hex_c0.hex_c6.Thm_Formalism_L2_FormalSeriesBounds_ValuationFitting_lenCoker_eq_logb
import Theorems.hex_6b.hex_d3.Thm_Formalism_L2_FormalSeriesBounds_ValuationFitting_frobSum_shift
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_a6.hex_c3.Thm_ReciprocityTheory_PGsh_Up_hasLen_of_equiv
import Theorems.hex_ef.hex_a7.Thm_ReciprocityTheory_PGsh_Up_idemGen
import Theorems.hex_bb.hex_7d.Thm_ReciprocityTheory_PGsh_Up_killedGen
import Theorems.hex_ce.hex_8b.Thm_ReciprocityTheory_PGsh_Up_lenEx
import Theorems.hex_1e.hex_52.Thm_ReciprocityTheory_PGsh_Up_span_mk_top
import Theorems.hex_2c.hex_95.Thm_ReciprocityTheory_PGsh_Up_u7
import Theorems.hex_ea.hex_82.Thm_ReciprocityTheory_PGsh_Up_up_kill
import Theorems.hex_d0.hex_67.Thm_ReciprocityTheory_PGsh_Up_vp_rpow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.ValuationFitting
open ReciprocityTheory.PGsh.Up CharacteristicFromRanks
variable {C : Type} [Field C]
namespace Formalism.L2.FormalSeriesBounds.ValuationFitting
theorem _root_.solution [IsAlgClosed C] [CharZero C] {V : VF C} {d : ℕ}
    {I J : Fin 2 → Type} [∀ g, Fintype (I g)]
    (G : ∀ g, Cart V d (I g) (J g)) (big : Fin 2 → ZMod d → Prop) (rh r : ℕ) (h : Fin 2 → ℕ)
    (ht : ∀ g, Fin (h g) → I g → C) (l_odd : V.l ≠ 2)
    (hr : ∀ g a, big g a → pT G (1 - g) a + pT G g a = r)
    (vm : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C] [Algebra ℤ_[V.l] R]
    (O : Type) [CommRing O] [Algebra ℤ_[V.l] O] (σ : O ≃ₐ[ℤ_[V.l]] O) (cp : R) (gB : ℕ)
    (hS : HodgeTateSetting V.l vm R O σ cp)
    (H : HodgeTateDatum V.l gB vm R O σ cp) (U : UnramData V.l gB vm R O σ cp H)
    (T : Comparison₂ G big rh h ht vm R O σ cp gB H U) :
    ∃ l1 l2 : Fin 2 → ZMod d → ℝ,
      (∀ g a, big g a → S4.CorDET V.l (pT G g) (l1 g) (l2 g) a) ∧
      (∀ g a, big g a → S4.ThmAi V.l r rh (pT G g) (l2 g) a) ∧
      (∀ g a, big g a → S4.ThmAiii V.v (Matrix.of fun c i => ht g i (T.e g a c)) (l1 g a)) := by
  have hcast : algebraMap R C ((V.l : ℕ) : R) = (V.l : C) := map_natCast _ _
  have hb0 : 0 < (vm (V.l : C) : ℝ) := by
    rw [← hcast]; exact NNReal.coe_pos.2 (pos_iff_ne_zero.2 hS.p_ne)
  have hb1 : (vm (V.l : C) : ℝ) < 1 := by
    rw [← hcast]; exact_mod_cast hS.p_lt
  have hL : (1 : ℝ) < V.l := by exact_mod_cast V.l_prime.one_lt
  have hL1 : (V.l : ℝ) - 1 ≠ 0 := by linarith
  have ex1 := fun (g : Fin 2) (a : ZMod d) =>
    lenEx C vm R hS.integers gB H.Ht (U.εL (T.ix g a)) (U.εT (U.cj (T.ix g a)))
  have ex2 := fun (g : Fin 2) (a : ZMod d) =>
    lenEx C vm R hS.integers gB H.Ht (U.εL (U.cj (T.ix g a))) (U.εT (T.ix g a))
  choose W1 hW1 using ex1
  choose W2 hW2 using ex2

  have hA : ∀ g a, (vm (V.l : C) : ℝ) ^ ((U.r (U.cj (T.ix g a)) : ℝ) / ((V.l : ℝ) - 1)) ≤
      (W2 g a : ℝ) := by
    intro g a
    have hidem : U.εL (U.cj (T.ix g a)) * U.εL (U.cj (T.ix g a)) = U.εL (U.cj (T.ix g a)) := by
      rw [U.εL_orth, if_pos rfl]
    obtain ⟨y, hy⟩ := idemGen R gB _ _ hidem (U.rank (U.cj (T.ix g a)))
    have hkg := killedGen C vm R hS.integers _ (W2 g a) _ cp (hW2 g a) ⟨_, span_mk_top _ y hy⟩
      (up_kill hS H U (T.ix g a))
    rw [← hcast, vp_rpow hS]
    exact_mod_cast hkg
  have hW2pos : ∀ g a, 0 < (W2 g a : ℝ) := fun g a =>
    lt_of_lt_of_le (Real.rpow_pos_of_pos hb0 _) (hA g a)
  have h7 : ∀ g a, (W1 g a : ℝ) = W2 g a * (vm (V.l : C) : ℝ) ^
      ((U.r (T.ix g a) : ℝ) / ((V.l : ℝ) - 1) - ReciprocityTheory.PGsh.Up.frobSum U (T.ix g a)) := by
    intro g a
    have := u7 V.l gB C vm R O σ cp l_odd hS H U (T.ix g a) (W1 g a) (W2 g a) (hW1 g a) (hW2 g a)
    rwa [hcast] at this
  have hW1pos : ∀ g a, 0 < (W1 g a : ℝ) := fun g a => by
    rw [h7]; exact mul_pos (hW2pos g a) (Real.rpow_pos_of_pos hb0 _)
  have hrk : ∀ g a, (U.r (T.ix g a) : ℝ) = (pT G g a : ℝ) - rh := fun g a => by
    rw [← T.rank g a]; push_cast; ring
  refine ⟨fun g a => Real.logb (vm (V.l : C) : ℝ) (W1 g a),
    fun g a => Real.logb (vm (V.l : C) : ℝ) (W2 g a), fun g a _ => ?_, fun g a ha => ?_,
    fun g a ha => ?_⟩
  · unfold S4.CorDET
    show Real.logb _ (W1 g a : ℝ) - Real.logb _ (W2 g a : ℝ) = _
    rw [h7, Real.logb_mul (ne_of_gt (hW2pos g a)) (ne_of_gt (Real.rpow_pos_of_pos hb0 _)),
      Real.logb_rpow hb0 (ne_of_lt hb1), frobSum_shift T g a, hrk]
    field_simp
    ring
  · unfold S4.ThmAi
    show Real.logb _ (W2 g a : ℝ) ≤ _
    have h2 := hA g a
    rw [← Real.rpow_logb hb0 (ne_of_lt hb1) (hW2pos g a),
      Real.rpow_le_rpow_left_iff_of_base_lt_one hb0 hb1, T.ix_conj, hrk] at h2
    refine le_trans h2 (le_of_eq ?_)
    congr 1
    rw [← hr g a ha]
    push_cast
    ring
  · unfold S4.ThmAiii
    obtain ⟨E⟩ := T.bad g a ha
    have hN : HasLen vm R ((Fin (pT G g a) → R) ⧸ LinearMap.range (T.αR g a).mulVecLin) (W1 g a) :=
      hasLen_of_equiv E.symm (hW1 g a)
    have hmat : (Matrix.of fun c i => ht g i (T.e g a c)) =
        Matrix.of fun c i => algebraMap R C (T.αR g a c i) := by
      ext c i
      exact (T.αR_eq g a c i).symm
    rw [hmat]
    exact lenCoker_eq_logb T.val hS.integers hb0 hb1 _ hN (hW1pos g a)
end Formalism.L2.FormalSeriesBounds.ValuationFitting
