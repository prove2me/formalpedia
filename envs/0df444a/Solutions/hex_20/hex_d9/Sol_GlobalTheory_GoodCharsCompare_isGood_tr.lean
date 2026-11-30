-- Prove2me | solution 1 for GlobalTheory.GoodCharsCompare.isGood_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:05:05.248669+00:00
-- url     : https://prove2.me/submissions/7e1dbebc-a9f9-41a5-b92c-b36374f9dfb8

import Mathlib
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar
import Definitions.hex_ec.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsTeichmullerMapAlgebraicClosureFiniteField
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_4f.hex_04.Thm_GlobalTheory_GoodCharsCompare_tr_minpoly
import Theorems.hex_83.hex_f3.Thm_GlobalTheory_GoodCharsCompare_exists_tr
import Theorems.hex_47.hex_9f.Thm_GlobalTheory_GoodCharsCompare_Tr_dvd
import Theorems.hex_f5.hex_48.Thm_GlobalTheory_GoodCharsCompare_coeff_zero_iff
import Theorems.hex_3a.hex_9b.Thm_GlobalTheory_GoodCharsCompare_squarefree_iff
import Theorems.hex_b5.hex_04.Thm_GlobalTheory_GoodCharsCompare_primeToPart_map
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_04.hex_5d.Thm_GlobalTheory_GoodCharsCompare_isInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodCharsCompare
open Polynomial Formalism.CyclotomicNorms Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GoodCharsCompare
theorem _root_.solution {N : ℕ} {P J : Type} (β : P → Fbar g ≃* Fbar g) {f f' : P → (ZMod g)[X]} {χ χ' : P → J → (ZMod g)ˣ}
    (h : ∀ v, Tr (β v) (f v) (f' v))
    (hχ : ∀ v j, algebraMap (ZMod g) (Fbar g) (χ' v j) = β v (algebraMap (ZMod g) (Fbar g) (χ v j)))
    (H : IsGood N g f χ) : IsGood N g f' χ' := by
  obtain ⟨h1, h2, h3, h4, h5, v, q, hq, hqd, h6⟩ := H
  refine ⟨fun v => ⟨(h v).1, (h v).natDegree.trans (h1 v).2.1, ?_⟩, fun v => ?_, ?_, ?_, ?_, ?_⟩
  · rw [coeff_zero_iff (h v).1.ne_zero, (h v).2, Multiset.mem_map]
    rintro ⟨z, hz, h0⟩
    rw [map_eq_zero] at h0
    exact (coeff_zero_iff (h1 v).1.ne_zero).1 (h1 v).2.2 (h0 ▸ hz)
  · rw [squarefree_iff (h v).1.ne_zero, (h v).2]
    exact ((squarefree_iff (h1 v).1.ne_zero).1 (h2 v)).map (β v).injective
  · intro l hl hb v x hx y hy hxy
    rw [(h v).2, Multiset.mem_map] at hx hy
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    rw [primeToPart_map, primeToPart_map] at hxy
    rw [h3 l hl hb v x hx y hy ((β v).injective hxy)]
  · intro l hl hb v j x hx hxy
    rw [(h v).2, Multiset.mem_map] at hx
    obtain ⟨x, hx, rfl⟩ := hx
    rw [hχ, primeToPart_map, primeToPart_map] at hxy
    exact h4 l hl hb v j x hx ((β v).injective hxy)
  · intro a ha hb
    obtain ⟨v, hv⟩ := h5 a ha hb
    refine ⟨v, ?_⟩
    rintro ⟨q, hq, rfl⟩
    have hq0 : q ≠ 0 := ne_zero_of_dvd_ne_zero (h v).1.ne_zero hq
    have hm := monic_normalize hq0
    obtain ⟨q', hq'⟩ := exists_tr (β v).symm _ _ hm rfl
    refine hv ⟨q', Tr.dvd (h v).1 hm ((h v).symm (h1 v).1) hq' (normalize_dvd_iff.2 hq), ?_⟩
    rw [hq'.natDegree]
    exact natDegree_eq_of_degree_eq (degree_normalize)
  · obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero (Fbar g) q (degree_pos_of_irreducible hq).ne'
    have e1 := minpoly.eq_of_irreducible hq hx
    have e2 : (minpoly (ZMod g) (β v x)).natDegree = q.natDegree := by
      rw [(tr_minpoly (β v) x).natDegree, ← e1, natDegree_mul_leadingCoeff_inv _ hq.ne_zero]
    refine ⟨v, minpoly (ZMod g) (β v x), minpoly.irreducible (isInt _),
      Tr.dvd (h1 v).1 (minpoly.monic (isInt x)) (h v) (tr_minpoly _ x) ((minpoly.dvd _ _ hx).trans hqd), ?_⟩
    rw [e2]
    exact h6
end GlobalTheory.GoodCharsCompare
