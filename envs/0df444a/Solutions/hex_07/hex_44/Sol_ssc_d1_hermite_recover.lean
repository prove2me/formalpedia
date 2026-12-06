-- Prove2me | solution 1 for ssc_d1_hermite_recover
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:28.012514+00:00
-- url     : https://prove2.me/submissions/422f72af-bfe2-47df-96fa-9fc32ea1b639

import Definitions.hex_c4.hex_60.Def_SscHermite
import Theorems.hex_d2.hex_ca.Thm_ssc_d1_hermite_unique
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
private theorem weightAt {R : Type} [CommRing R] [DecidableEq R]
    (nodes : Finset R) (order : R → ℕ) {t : R} (ht : t ∈ nodes)
    (units : ∀ a ∈ nodes, ∀ b ∈ nodes, a ≠ b → IsUnit (a-b)) :
    (Ssc.D1.hermiteWeight nodes order t).eval t = 1 := by
  unfold Ssc.D1.hermiteWeight
  rw [Polynomial.eval_mul, Polynomial.eval_C, Ring.inverse_mul_cancel]
  simp only [Polynomial.eval_prod, Ssc.D1.jetMod, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  apply IsUnit.prod_iff.mpr
  intro b hb
  obtain ⟨hne,hb⟩ := Finset.mem_erase.mp hb
  exact (units t ht b hb hne.symm).pow _

private theorem ownJet {R : Type} [CommRing R] (t : R) (k : ℕ) (E j F : Polynomial R)
    (normalized : E.eval t = 1) (jet : Ssc.D1.jetMod t k ∣ j-F) :
    Ssc.D1.jetMod t k ∣ E * ((j * (Finset.range k).sum (fun i => (1-E)^i)).modByMonic
      (Ssc.D1.jetMod t k)) - F := by
  let geom := (Finset.range k).sum (fun i => (1-E)^i)
  let modulus := Ssc.D1.jetMod t k
  have vanish : (Polynomial.X - Polynomial.C t) ∣ (1-E) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    simp [Polynomial.IsRoot, normalized]
  have power : modulus ∣ (1-E)^k := pow_dvd_pow_of_dvd vanish k
  have inverse : E*geom = 1-(1-E)^k := by
    simpa only [sub_sub_cancel] using (mul_neg_geom_sum (1-E) k)
  have localErr := (Polynomial.dvd_modByMonic_sub (j*geom) modulus).mul_left E
  change modulus ∣ E * ((j*geom).modByMonic modulus) - F
  convert dvd_add (dvd_sub localErr (power.mul_left j)) jet using 1
  linear_combination (norm := ring) j * inverse

private theorem weightDegree {R : Type} [CommRing R] [Nontrivial R] [DecidableEq R]
    (nodes : Finset R) (order : R → ℕ) (t : R) :
    (Ssc.D1.hermiteWeight nodes order t).natDegree ≤ (nodes.erase t).sum order := by
  let factor := fun q : R => Ssc.D1.jetMod q (order q)
  have mono (q : R) : (factor q).Monic := (Polynomial.monic_X_sub_C q).pow _
  have deg (q : R) : (factor q).natDegree = order q := by
    simp [factor, Ssc.D1.jetMod, (Polynomial.monic_X_sub_C q).natDegree_pow]
  unfold Ssc.D1.hermiteWeight
  refine (Polynomial.natDegree_mul_le ..).trans ?_
  change (Polynomial.C _).natDegree + ((nodes.erase t).prod factor).natDegree ≤ _
  rw [Polynomial.natDegree_C, zero_add,
    Polynomial.natDegree_prod_of_monic _ _ (fun q _ => mono q)]
  simp only [deg, le_refl]

theorem solution {R : Type} [CommRing R] [Nontrivial R] [DecidableEq R]
    (nodes : Finset R) (order : R → ℕ) (F : Polynomial R) (jets : R → Polynomial R)
    (units : ∀ a ∈ nodes, ∀ b ∈ nodes, a ≠ b → IsUnit (a-b))
    (degree : F.natDegree < nodes.sum order)
    (data : ∀ t ∈ nodes, Ssc.D1.jetMod t (order t) ∣ jets t - F) :
    Ssc.D1.fromJets nodes order jets = F := by
  classical
  let E := Ssc.D1.hermiteWeight nodes order
  let term := fun t => E t * ((jets t * (Finset.range (order t)).sum (fun j => (1-E t)^j)).modByMonic
    (Ssc.D1.jetMod t (order t)))
  change nodes.sum term = F
  have positive : 0 < nodes.sum order := Nat.zero_lt_of_lt degree
  have degreeTerm (t : R) (ht : t ∈ nodes) : (term t).natDegree < nodes.sum order := by
    by_cases zero : order t = 0
    · simpa [term, Ssc.D1.jetMod, zero] using positive
    have mon : (Ssc.D1.jetMod t (order t)).Monic := (Polynomial.monic_X_sub_C t).pow _
    have deg : (Ssc.D1.jetMod t (order t)).natDegree = order t := by
      simp [Ssc.D1.jetMod, (Polynomial.monic_X_sub_C t).natDegree_pow]
    have neOne : Ssc.D1.jetMod t (order t) ≠ 1 := by
      intro eq
      simp [eq] at deg
      omega
    have rem := Polynomial.natDegree_modByMonic_lt (jets t *
      (Finset.range (order t)).sum (fun j => (1-E t)^j)) mon neOne
    rw [deg] at rem
    refine (Polynomial.natDegree_mul_le ..).trans_lt ?_
    calc
      _ < (nodes.erase t).sum order + order t :=
        add_lt_add_of_le_of_lt (weightDegree nodes order t) rem
      _ = nodes.sum order := Finset.sum_erase_add nodes order ht
  have degSum := Polynomial.natDegree_sum_le_of_forall_le nodes term (n := nodes.sum order - 1)
    (fun t ht => by have bound := degreeTerm t ht; omega)
  apply ssc_d1_hermite_unique nodes order _ F units (degSum.trans_lt (by omega)) degree
  intro t ht
  rw [← Finset.sum_erase_add nodes term ht, add_sub_assoc]
  apply dvd_add
  · apply Finset.dvd_sum
    intro u hu
    have picked : t ∈ nodes.erase u := Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hu).symm,ht⟩
    have factor := Finset.dvd_prod_of_mem (fun q => Ssc.D1.jetMod q (order q)) picked
    exact (factor.mul_left _).trans (dvd_mul_right (E u) _)
  · exact ownJet t (order t) (E t) (jets t) F (weightAt nodes order ht units) (data t ht)
