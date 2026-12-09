-- Prove2me | solution 1 for KedlayaUmans.FrobeniusLift.no_reduction
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-09T15:06:04.794461+00:00
-- url     : https://prove2.me/submissions/66868447-579e-4350-8890-5d16b69ed1f1

import Mathlib
import Definitions.hex_9b.hex_d7.Def_KedlayaUmans_FrobeniusLift_Setup
import Definitions.hex_81.hex_70.Def_KedlayaUmans_FrobeniusLift_LiftProject

open Polynomial

namespace KUSolFC
open KedlayaUmans.FrobeniusLift

lemma eta_pow_h (p : ℕ) [Fact p.Prime] (P : (ZMod p)[X]) [Fact (Irreducible P)]
    (η : K p P) : η ^ (h p P) = η := by
  have hP0 : P ≠ 0 := (Fact.out : Irreducible P).ne_zero
  let pb := AdjoinRoot.powerBasis hP0
  have : Module.Finite (ZMod p) (K p P) := PowerBasis.finite pb
  have : Finite (K p P) := Module.finite_of_finite (ZMod p)
  let _ : Fintype (K p P) := Fintype.ofFinite _
  have hcard : Fintype.card (K p P) = p ^ P.natDegree := by
    rw [Module.card_fintype pb.basis, ZMod.card]
    simp [pb, AdjoinRoot.powerBasis_dim]
  have := FiniteField.pow_card η
  rw [hcard] at this
  exact this

end KUSolFC

open KedlayaUmans.FrobeniusLift in
theorem KUSolFC.fc_sol (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F] [CharP F p]
    (P : (ZMod p)[X]) [Fact (Irreducible P)]
    (η : K p P) (hη : IsPrimitiveRoot η (h p P - 1)) :
    sigma p F P 1 (ι p F P η) = ι p F P η ∧
      ∀ (g : (R p F P)[X]) (i : ℕ),
        AdjoinRoot.mk (E p F P η) (g ^ (h p P ^ i)) =
          AdjoinRoot.mk (E p F P η) ((g.map (sigma p F P i)).comp (C (ι p F P η ^ i) * X)) := by
  have hfix : sigma p F P 1 (ι p F P η) = ι p F P η := by
    unfold sigma
    rw [iterateFrobenius_def, mul_one, ← map_pow]
    congr 1
    exact KUSolFC.eta_pow_h p P η
  refine ⟨hfix, ?_⟩
  have hfix' : (ι p F P η) ^ (h p P) = ι p F P η := by
    rw [← map_pow, KUSolFC.eta_pow_h p P η]
  set mk := AdjoinRoot.mk (E p F P η)
  -- X^h ≡ ι η * X
  have hXh : mk (X ^ h p P) = mk (C (ι p F P η) * X) := by
    have hh1 : 1 ≤ h p P := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have : (X : (R p F P)[X]) ^ h p P = X * X ^ (h p P - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this, map_mul, map_mul]
    have hE : mk (X ^ (h p P - 1)) = mk (C (ι p F P η)) := by
      apply AdjoinRoot.mk_eq_mk.mpr
      unfold E; exact dvd_refl _
    rw [hE, mul_comm]
  have hXi : ∀ i : ℕ, mk (X ^ (h p P ^ i)) = mk (C (ι p F P η ^ i) * X) := by
    intro i
    induction i with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, map_pow, ih, ← map_pow, mul_pow, ← C_pow, ← pow_mul,
        map_mul, hXh, mul_comm k, pow_mul, hfix', ← map_mul, ← mul_assoc, ← C_mul, pow_succ]
  intro g i
  have hexp : g ^ (h p P ^ i) =
      (g.map (sigma p F P i)).comp (X ^ (h p P ^ i)) := by
    have := map_iterateFrobenius_expand p g (P.natDegree * i)
    unfold sigma
    have hhi : h p P ^ i = p ^ (P.natDegree * i) := by unfold h; rw [pow_mul]
    rw [hhi, ← this, expand_eq_comp_X_pow, Polynomial.map_comp]
    simp
  rw [hexp, comp, comp, Polynomial.hom_eval₂, Polynomial.hom_eval₂, hXi]

namespace KUSolE61
open KedlayaUmans.FrobeniusLift

lemma node_injOn (p : ℕ) [Fact p.Prime] (P : (ZMod p)[X]) [Fact (Irreducible P)]
    (m d : ℕ) (hd : 1 ≤ d) (hmd : m ^ 2 * d < h p P)
    (η : K p P) (hη : IsPrimitiveRoot η (h p P - 1)) :
    Set.InjOn (node p P m η) (Finset.univ : Finset (Fin m)) := by
  intro i _ j _ hij
  unfold node at hij
  have hm : m ≤ h p P - 1 := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · omega
    · have : m ≤ m ^ 2 * d := by
        calc m ≤ m ^ 2 := by nlinarith
          _ ≤ m ^ 2 * d := Nat.le_mul_of_pos_right _ (by omega)
      omega
  exact Fin.ext (hη.pow_inj (by omega) (by omega) hij)

end KUSolE61

open KedlayaUmans.FrobeniusLift in
theorem KUSolE61.e61_sol (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F] [CharP F p]
    (P : (ZMod p)[X]) [Fact (Irreducible P)]
    (m d : ℕ) (hd : 1 ≤ d) (hmd : m ^ 2 * d < h p P)
    (η : K p P) (hη : IsPrimitiveRoot η (h p P - 1)) (α : Fin m → F) :
    (∀ (i : ℕ) (a : F),
        sigma p F P i (algebraMap F (R p F P) (sigmaInv p F P i a)) = algebraMap F (R p F P) a) ∧
      (gAlpha p F P η α).natDegree ≤ m - 1 ∧
      ∀ i : Fin m, (gAlpha p F P η α).eval (ι p F P η ^ (i : ℕ)) =
        algebraMap F (R p F P) (sigmaInv p F P i (α i)) := by
  have hinj := KUSolE61.node_injOn p P m d hd hmd η hη
  refine ⟨?_, ?_, ?_⟩
  · intro i a
    unfold sigma sigmaInv
    rw [iterateFrobenius_def, ← map_pow, ← iterateFrobenius_def (R := F),
      ← coe_iterateFrobeniusEquiv, RingEquiv.apply_symm_apply]
  · unfold gAlpha
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    refine le_trans (natDegree_C_mul_le _ _) (le_trans (natDegree_map_le) ?_)
    rw [Lagrange.natDegree_basis hinj (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  · intro i
    unfold gAlpha
    rw [eval_finsetSum, Finset.sum_eq_single i]
    · rw [eval_mul, eval_C, ← map_pow, eval_map, eval₂_at_apply]
      have : η ^ (i : ℕ) = node p P m η i := rfl
      rw [this, Lagrange.eval_basis_self hinj (Finset.mem_univ i), map_one, mul_one]
    · intro j _ hji
      rw [eval_mul, eval_C, ← map_pow, eval_map, eval₂_at_apply]
      have : η ^ (i : ℕ) = node p P m η i := rfl
      rw [this, Lagrange.eval_basis_of_ne hji (Finset.mem_univ i), map_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h

namespace KUSolE62
open KedlayaUmans.FrobeniusLift

instance isReduced_R (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p]
    (P : (ZMod p)[X]) [Fact (Irreducible P)] : IsReduced (R p F P) := by
  constructor
  intro x ⟨k, hk⟩
  obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective x
  have hsep : (P.map (ZMod.castHom (dvd_refl p) F)).Separable :=
    (PerfectField.separable_of_irreducible (Fact.out : Irreducible P)).map
  have hsq := hsep.squarefree
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0
    rw [pow_zero] at hk
    exact absurd hk one_ne_zero
  rw [← map_pow, AdjoinRoot.mk_eq_zero] at hk
  rw [AdjoinRoot.mk_eq_zero]
  exact (hsq.dvd_pow_iff_dvd h0.ne').1 hk

lemma sigma_ne_zero (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p]
    (P : (ZMod p)[X]) [Fact (Irreducible P)] (i : ℕ) {x : R p F P} (hx : x ≠ 0) :
    sigma p F P i x ≠ 0 := by
  unfold sigma
  rw [iterateFrobenius_def]
  intro h0
  exact hx (IsReduced.eq_zero x ⟨_, h0⟩)

lemma sigma_fix (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p]
    (P : (ZMod p)[X]) [Fact (Irreducible P)] (η : K p P) (i : ℕ) :
    sigma p F P i (ι p F P η) = ι p F P η := by
  unfold sigma
  rw [iterateFrobenius_def, ← map_pow]
  congr 1
  induction i with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, pow_mul, ih]
    exact KUSolFC.eta_pow_h p P η

end KUSolE62

open KedlayaUmans.FrobeniusLift in
theorem KUSolE62.e62_sol (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F] [CharP F p]
    (P : (ZMod p)[X]) [Fact (Irreducible P)]
    (m d : ℕ) (hd : 1 ≤ d) (hmd : m ^ 2 * d < h p P)
    (η : K p P) (hη : IsPrimitiveRoot η (h p P - 1)) (α : Fin m → F) (i : Fin m) :
    (gIter p F P η α i).natDegree = (gAlpha p F P η α).natDegree ∧
      (gIter p F P η α i).eval 1 = algebraMap F (R p F P) (α i) := by
  obtain ⟨_, hcong⟩ := KUSolFC.fc_sol p F P η hη
  obtain ⟨h61a, h61b, h61c⟩ := KUSolE61.e61_sol p F P m d hd hmd η hη α
  set g := gAlpha p F P η α with hg
  set c : R p F P := ι p F P η ^ (i : ℕ) with hc
  set G := (g.map (sigma p F P i)).comp (C c * X) with hG
  have hh2 : 2 ≤ h p P := by
    have hc0 : 0 < P.natDegree :=
      natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible (Fact.out : Irreducible P))
    unfold h
    calc 2 ≤ p := (Fact.out : p.Prime).two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ P.natDegree := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hc0
  have hη0 : η ≠ 0 := hη.ne_zero (by omega)
  have hιη : IsUnit (ι p F P η) := (Ne.isUnit hη0).map _
  have hcu : IsUnit c := hιη.pow _
  have hcoeff : ∀ k, G.coeff k = sigma p F P i (g.coeff k) * c ^ k := by
    intro k; rw [hG, comp_C_mul_X_coeff, coeff_map]
  have hzero : ∀ k, G.coeff k = 0 ↔ g.coeff k = 0 := by
    intro k
    rw [hcoeff]
    constructor
    · intro h0
      by_contra hne
      exact KUSolE62.sigma_ne_zero p F P i hne ((hcu.pow k).mul_left_eq_zero.mp h0)
    · intro h0; rw [h0, map_zero, zero_mul]
  have hdeg : G.natDegree = g.natDegree := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hzero]; exact coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hk)
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [← hzero]; exact coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hk)
  have hm : m ≤ h p P - 1 := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · omega
    · have : m ≤ m ^ 2 * d := by
        calc m ≤ m ^ 2 := by nlinarith
          _ ≤ m ^ 2 * d := Nat.le_mul_of_pos_right _ (by omega)
      omega
  have hEdeg : (E p F P η).natDegree = h p P - 1 := by
    unfold E
    rw [natDegree_sub_C, natDegree_X_pow]
  have hGlt : G.degree < (E p F P η).degree := by
    rw [degree_eq_natDegree (E_monic p F P η).ne_zero, hEdeg]
    refine lt_of_le_of_lt (degree_le_natDegree) ?_
    rw [hdeg]
    have : g.natDegree < h p P - 1 := by omega
    exact_mod_cast this
  have hiter : gIter p F P η α i = G := by
    unfold gIter
    rw [← hg]
    rw [modByMonic_eq_of_dvd_sub (E_monic p F P η) (p₂ := G)]
    · exact (modByMonic_eq_self_iff (E_monic p F P η)).2 hGlt
    · exact AdjoinRoot.mk_eq_mk.mp (hcong g i)
  rw [hiter]
  refine ⟨hdeg, ?_⟩
  rw [hG, eval_comp, eval_mul, eval_C, eval_X, mul_one, eval_map]
  have : c = sigma p F P i c := by
    rw [hc, map_pow, KUSolE62.sigma_fix]
  rw [this, eval₂_at_apply, hc, h61c i, h61a]


open KedlayaUmans.FrobeniusLift in
theorem solution (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F] [CharP F p]
    (P : (ZMod p)[X]) [Fact (Irreducible P)]
    (m d : ℕ) (hd : 1 ≤ d) (hmd : m ^ 2 * d < h p P)
    (η : K p P) (hη : IsPrimitiveRoot η (h p P - 1))
    (f : MvPolynomial (Fin m) F) (hf : ∀ i, f.degreeOf i ≤ d - 1) (α : Fin m → F) :
    AdjoinRoot.modByMonicHom (E_monic p F P η) ((fStar p F P η f).eval (phi p F P η α)) =
        MvPolynomial.eval₂ (C.comp (algebraMap F (R p F P))) (fun i : Fin m => gIter p F P η α i) f
          %ₘ E p F P η ∧
      MvPolynomial.eval₂ (C.comp (algebraMap F (R p F P))) (fun i : Fin m => gIter p F P η α i) f
          %ₘ E p F P η =
        MvPolynomial.eval₂ (C.comp (algebraMap F (R p F P))) (fun i : Fin m => gIter p F P η α i) f := by
  set Q := MvPolynomial.eval₂ (C.comp (algebraMap F (R p F P)))
    (fun i : Fin m => gIter p F P η α i) f with hQ
  set mk := AdjoinRoot.mk (E p F P η)
  have hval : (fStar p F P η f).eval (phi p F P η α) = mk Q := by
    unfold fStar
    rw [← Polynomial.coe_evalRingHom, MvPolynomial.eval₂_comp_left, hQ,
      MvPolynomial.eval₂_comp_left]
    congr 1
    · exact RingHom.ext fun a => by
        simp only [RingHom.comp_apply, coe_evalRingHom, eval_C]; rfl
    · funext i
      simp only [Function.comp_apply, coe_evalRingHom, eval_pow, eval_X]
      unfold phi gIter
      rw [← map_pow, ← AdjoinRoot.modByMonicHom_mk (E_monic p F P η)]
      exact (AdjoinRoot.mk_leftInverse (E_monic p F P η) _).symm
  refine ⟨by rw [hval, AdjoinRoot.modByMonicHom_mk], ?_⟩
  -- degree bound
  have hh2 : 2 ≤ h p P := by
    have hc0 : 0 < P.natDegree :=
      natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible (Fact.out : Irreducible P))
    unfold h
    calc 2 ≤ p := (Fact.out : p.Prime).two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ P.natDegree := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hc0
  have hgi : ∀ i : Fin m, (gIter p F P η α i).natDegree ≤ m - 1 := by
    intro i
    rw [(KUSolE62.e62_sol p F P m d hd hmd η hη α i).1]
    exact (KUSolE61.e61_sol p F P m d hd hmd η hη α).2.1
  have hQdeg : Q.natDegree ≤ m * ((d - 1) * (m - 1)) := by
    rw [hQ, MvPolynomial.eval₂_eq']
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro s hs
    refine le_trans (natDegree_C_mul_le _ _) ?_
    refine le_trans (natDegree_prod_le _ _) ?_
    calc ∑ i : Fin m, (gIter p F P η α (i : ℕ) ^ s i).natDegree ≤ ∑ _i : Fin m, (d - 1) * (m - 1) := by
          apply Finset.sum_le_sum
          intro i _
          refine le_trans natDegree_pow_le (Nat.mul_le_mul ?_ (hgi i))
          exact le_trans (MvPolynomial.monomial_le_degreeOf i hs) (hf i)
      _ = m * ((d - 1) * (m - 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hlt : m * ((d - 1) * (m - 1)) < h p P - 1 := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; omega
    · have h1 : m * ((d - 1) * (m - 1)) < m ^ 2 * d := by
        calc m * ((d - 1) * (m - 1)) ≤ m * (d * m - 1) := by
              apply Nat.mul_le_mul_left
              obtain ⟨a, rfl⟩ : ∃ a, d = a + 1 := ⟨d - 1, by omega⟩
              obtain ⟨b, rfl⟩ : ∃ b, m = b + 1 := ⟨m - 1, by omega⟩
              simp only [Nat.add_sub_cancel]
              ring_nf; omega
          _ < m * (d * m) := Nat.mul_lt_mul_of_pos_left (by
                have : 1 ≤ d * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
                omega) h0
          _ = m ^ 2 * d := by ring
      omega
  apply (modByMonic_eq_self_iff (E_monic p F P η)).2
  have hEdeg : (E p F P η).natDegree = h p P - 1 := by
    unfold E
    rw [natDegree_sub_C, natDegree_X_pow]
  rw [degree_eq_natDegree (E_monic p F P η).ne_zero, hEdeg]
  refine lt_of_le_of_lt degree_le_natDegree ?_
  exact_mod_cast lt_of_le_of_lt hQdeg hlt
