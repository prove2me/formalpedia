-- Prove2me | Definitions.hex_8d.hex_e2.Def_RLT136_LibD
-- name    : RLT136_LibD
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T06:10:27.634369+00:00
-- url     : https://prove2.me/theorems/8de28f67-cecd-5086-a4c6-e7f36ff4bd42
-- title:
--   Local-to-global lattice library (RLT136 part D)
-- statement:
--   Supporting library for the local-to-global correspondence of $\mathcal O_F$-lattices in $D=\left(\frac{-1,-3}{F}\right)$ over $F=\mathbb Q(\sqrt{17})$.
--
--   It contains the following results:
--
--   1. Density of $\mathcal O_F$ in $\mathcal O_{F,R}$, together with Chinese-remainder approximations.
--   2. Global and local coordinates with respect to the basis of the maximal order $\mathcal O$, and the identity $\widehat{\mathcal O}_R=\{q:\ v_R(\ell_j(q))\le 1\ \forall j\}$.
--   3. Two-sided bounds for full local lattices; in particular such lattices are closed.
--   4. The lattice $\Lambda=\{x: x\in\Lambda_R\ \forall R\}$ attached to a family of local lattices: it is a full lattice, its completions are exactly the $\Lambda_R$, and it is unique with this property.
--
--   **Formalization Note** This is a sorry-free bundle of lemmas used as an import by later proofs of the mission. It builds on the library `RLT136_LibC`.
-- source:
--   Ramanujan 2-lift towers via Hilbert modular forms (mission paper 136), Sections 3-4; supporting library for the formalization

import Definitions.hex_16.hex_83.Def_RLT136_LibC

namespace RamanujanLiftTower136.Tower
open Classical IsDedekindDomain Topology WithZero
open scoped Quaternion

lemma exists_small (R : Place) (M : ℕ) : ∃ c : OF, c ≠ 0 ∧ R.intValuation c ≤ exp (-(M:ℤ)) := by
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot R.ne_bot
  refine ⟨r ^ M, pow_ne_zero _ hr0, ?_⟩
  rw [HeightOneSpectrum.intValuation_le_pow_iff_mem]
  exact Ideal.pow_mem_pow hr M

lemma finite_bad (a : OF) (ha : a ≠ 0) : {R : Place | R.intValuation a < 1}.Finite := by
  simp_rw [HeightOneSpectrum.intValuation_lt_one_iff_dvd]
  apply Ideal.finite_factors
  simpa only [Submodule.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot] using ha

lemma crt_places (T : Finset Place) (R : Place) (M : ℕ) :
    ∃ e : OF, R.intValuation (1 - e) ≤ exp (-(M:ℤ)) ∧ ∀ R' ∈ T, R' ≠ R → R'.intValuation e ≤ exp (-(M:ℤ)) := by
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := insert R T)
    (fun i : Place => i.asIdeal) (fun _ => M) (fun i _ => i.prime)
    (fun i _ j _ hij h => hij (HeightOneSpectrum.ext h))
    (fun i => if i.val = R then 1 else 0)
  refine ⟨y, ?_, fun R' hR' hne => ?_⟩
  · have h := hy R (Finset.mem_insert_self R T)
    simp only [if_true] at h
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem, show 1 - y = -(y - 1) by ring]
    exact (Ideal.neg_mem_iff _).2 h
  · have h := hy R' (Finset.mem_insert_of_mem hR')
    simp only [hne, if_false, sub_zero] at h
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem]; exact h

lemma vF_alg (R : Place) (x : F) : Valued.v (algebraMap F (LocalField R) x) = R.valuation F x := by
  rw [HeightOneSpectrum.algebraMap_adicCompletion]
  exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' R _

lemma dense_OF (R : Place) (t : LocalField R) (ht : Valued.v t ≤ 1) (N : ℕ) :
    ∃ z : OF, Valued.v (t - algebraMap F (LocalField R) (z : F)) ≤ exp (-(N:ℤ)) := by

  obtain ⟨c, hc0, hc⟩ := exists_small R N
  set w := algebraMap F (LocalField R) (c : F) with hwdef
  have hw : Valued.v w ≠ 0 := by rw [hwdef, v_alg_OF]; exact R.intValuation_ne_zero _ hc0
  have hwN : Valued.v w ≤ exp (-(N:ℤ)) := by rw [hwdef, v_alg_OF]; exact hc
  have hS : {y : LocalField R | Valued.v (y - t) < Valued.v w} ∈ 𝓝 t := by
    rw [Valued.mem_nhds]
    refine ⟨Units.mk0 ((Valued.v : Valuation (LocalField R) ℤᵐ⁰).restrict w)
      (by rw [Ne, Valuation.restrict_eq_zero_iff]; exact hw), fun y hy => ?_⟩
    simpa using hy
  obtain ⟨f, hf⟩ := (HeightOneSpectrum.denseRange_algebraMap (K := F) (v := R)).mem_nhds hS
  have hf' : Valued.v (algebraMap F (LocalField R) f - t) ≤ exp (-(N:ℤ)) := (le_of_lt hf).trans hwN

  have hf1 : R.valuation F f ≤ 1 := by
    rw [← vF_alg]
    have := Valuation.map_add (Valued.v : Valuation (LocalField R) ℤᵐ⁰)
      (algebraMap F (LocalField R) f - t) t
    rw [sub_add_cancel] at this
    refine this.trans (max_le (hf'.trans ?_) ht)
    rw [← exp_zero, exp_le_exp]; omega

  obtain ⟨⟨n, d⟩, hnd⟩ := IsLocalization.surj (nonZeroDivisors OF) f
  simp only at hnd
  have hd0 : (d : OF) ≠ 0 := nonZeroDivisors.ne_zero d.2
  set k := multiplicity R.asIdeal (Ideal.span {(d : OF)}) with hk
  have hvd : R.intValuation (d : OF) = exp (-(k:ℤ)) := R.intValuation_eq_exp_neg_multiplicity hd0
  have hvn : R.intValuation n ≤ exp (-(k:ℤ)) := by
    have h := congrArg (R.valuation F) hnd
    rw [Valuation.map_mul, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.valuation_of_algebraMap, hvd] at h
    rw [← h]
    calc R.valuation F f * exp (-(k:ℤ)) ≤ 1 * exp (-(k:ℤ)) := mul_le_mul_left hf1 _
      _ = _ := one_mul _
  have hnmem : n ∈ R.asIdeal ^ k := (R.intValuation_le_pow_iff_mem n k).1 hvn
  have hsup : R.asIdeal ^ (N + k) ⊔ Ideal.span {(d : OF)} = R.asIdeal ^ k := by
    have hsd : Ideal.span {(d : OF)} ≠ ⊥ := by
      simpa only [ne_eq, Ideal.span_singleton_eq_bot] using hd0
    rw [hk]
    apply Ideal.irreducible_pow_sup_of_ge hsd (HeightOneSpectrum.irreducible R)
    have hfin : FiniteMultiplicity R.asIdeal (Ideal.span {(d : OF)}) :=
      FiniteMultiplicity.of_prime_left R.prime hsd
    rw [hfin.emultiplicity_eq_multiplicity]
    exact_mod_cast Nat.le_add_left _ _
  rw [← hsup, Submodule.mem_sup] at hnmem
  obtain ⟨r, hr, s, hs, hrs⟩ := hnmem
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 hs
  refine ⟨z, ?_⟩

  have hvr : R.intValuation r ≤ exp (-((N + k : ℕ) : ℤ)) := (R.intValuation_le_pow_iff_mem r _).2 hr
  have hfz : R.valuation F (f - (z : F)) ≤ exp (-(N:ℤ)) := by
    have heq : (f - (z : F)) * algebraMap OF F d = algebraMap OF F r := by
      rw [sub_mul, hnd, ← hrs, map_add, map_mul]
      show _ - algebraMap OF F z * _ = _; ring
    have h := congrArg (R.valuation F) heq
    rw [Valuation.map_mul, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.valuation_of_algebraMap, hvd] at h
    have h2 : R.valuation F (f - (z : F)) * exp (-(k:ℤ)) ≤ exp (-(N:ℤ)) * exp (-(k:ℤ)) := by
      rw [h, ← exp_add]; convert hvr using 2; push_cast; ring
    exact le_of_mul_le_mul_right h2 (by simp)
  have hsplit : t - algebraMap F (LocalField R) (z : F) =
      -(algebraMap F (LocalField R) f - t) + algebraMap F (LocalField R) (f - (z : F)) := by
    rw [map_sub]; ring
  rw [hsplit]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_neg]; exact hf'
  · rw [vF_alg]; exact hfz

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical IsDedekindDomain Topology WithZero
open scoped Quaternion

noncomputable def gc (x : D) (j : Fin 4) : F := ∑ k, giF j k * trd (orderBasis k * x)

lemma gc_decompose (x : D) : x = ∑ j, gc x j • orderBasis j := decompose x

lemma gc_add (x y : D) (j : Fin 4) : gc (x + y) j = gc x j + gc y j := by
  simp only [gc, mul_add, trd, QuaternionAlgebra.re_add, ← Finset.sum_add_distrib]

lemma gc_smul (c : F) (x : D) (j : Fin 4) : gc (c • x) j = c * gc x j := by
  simp only [gc, mul_smul_comm, trd_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma gc_int {x : D} (hx : x ∈ orderLattice) (j : Fin 4) : ∃ w : OF, (w : F) = gc x j := by
  choose w hw using fun k => (O_trd_nrd _ (O_mul_mem _ _ (basis_mem k) hx)).1
  refine ⟨∑ k, giO j k * w k, ?_⟩
  simp only [gc, ← hw, ← coe_giO]; push_cast; rfl

lemma mem_O_iff_gc (x : D) : x ∈ orderLattice ↔ ∀ j, ∃ w : OF, (w : F) = gc x j := by
  refine ⟨fun hx j => gc_int hx j, fun h => ?_⟩
  choose w hw using h
  exact mem_O_of_coords x w (by rw [gc_decompose x]; simp only [hw])

def comp4 {K : Type*} [CommRing K] (q : ℍ[K, -1, -3]) : Fin 4 → K := ![q.re, q.imI, q.imJ, q.imK]

def stdBasis : Fin 4 → D := ![1, qi, qj, qk]

lemma std_decompose (x : D) : x = ∑ c, comp4 x c • stdBasis c := by
  simp only [Fin.sum_univ_four, comp4, stdBasis, qi, qj, qk]
  ext <;> simp

variable (R : Place)

lemma localize_mul (x y : D) : localize R (x * y) = localize R x * localize R y := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp [localize, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, map_ofNat]

lemma localize_one : localize R 1 = 1 := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [localize]

lemma localize_zero : localize R 0 = 0 := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [localize]

lemma comp4_localize (x : D) (c : Fin 4) : comp4 (localize R x) c = algebraMap F (LocalField R) (comp4 x c) := by
  fin_cases c <;> rfl

noncomputable def lc (q : LocalD R) (j : Fin 4) : LocalField R :=
  ∑ c, algebraMap F (LocalField R) (gc (stdBasis c) j) * comp4 q c

lemma gc_eq_std (x : D) (j : Fin 4) : gc x j = ∑ c, comp4 x c * gc (stdBasis c) j := by
  conv_lhs => rw [std_decompose x]
  simp only [Fin.sum_univ_four, gc_add, gc_smul]

lemma lc_localize (x : D) (j : Fin 4) : lc R (localize R x) j = algebraMap F (LocalField R) (gc x j) := by
  rw [gc_eq_std, map_sum]
  simp only [lc, comp4_localize, map_mul]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

lemma local_decompose (q : LocalD R) : q = ∑ j, lc R q j • localize R (orderBasis j) := by
  have key : ∀ c d : Fin 4, ∑ j, gc (stdBasis c) j * comp4 (orderBasis j) d = comp4 (stdBasis c) d := by
    intro c d
    conv_rhs => rw [gc_decompose (stdBasis c)]
    simp only [Fin.sum_univ_four, comp4]
    fin_cases d <;> simp
  have key' : ∀ d : Fin 4, comp4 q d = ∑ j, lc R q j * comp4 (localize R (orderBasis j)) d := by
    intro d
    rw [show ∑ j, lc R q j * comp4 (localize R (orderBasis j)) d = ∑ c, comp4 q c *
        algebraMap F (LocalField R) (∑ j, gc (stdBasis c) j * comp4 (orderBasis j) d) from by
      simp only [lc, comp4_localize, Finset.sum_mul, map_sum, map_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by ring]
    simp only [key]
    fin_cases d <;> simp [Fin.sum_univ_four, comp4, stdBasis, qi, qj, qk]
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp only [Fin.sum_univ_four, QuaternionAlgebra.re_add, QuaternionAlgebra.re_smul,
      QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_add,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_smul, smul_eq_mul]
  · simpa [comp4, Fin.sum_univ_four] using key' 0
  · simpa [comp4, Fin.sum_univ_four] using key' 1
  · simpa [comp4, Fin.sum_univ_four] using key' 2
  · simpa [comp4, Fin.sum_univ_four] using key' 3

lemma lc_add (q q' : LocalD R) (j : Fin 4) : lc R (q + q') j = lc R q j + lc R q' j := by
  simp only [lc, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1; fin_cases c <;> simp [comp4]

lemma lc_smul (t : LocalField R) (q : LocalD R) (j : Fin 4) : lc R (t • q) j = t * lc R q j := by
  simp only [lc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  fin_cases c <;> simp [comp4] <;> ring

lemma continuous_lc (j : Fin 4) : Continuous (fun q : LocalD R => lc R q j) := by
  unfold lc
  refine continuous_finsetSum _ fun c _ => continuous_const.mul ?_
  fin_cases c
  · exact continuous_re_local
  · exact continuous_imI_local
  · exact continuous_imJ_local
  · exact continuous_imK_local

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical IsDedekindDomain Topology WithZero
open scoped Quaternion

variable (R : Place)

lemma lc_neg (q : LocalD R) (j : Fin 4) : lc R (-q) j = -lc R q j := by
  have := lc_smul R (-1) q j; simpa using this

lemma lc_sub (q q' : LocalD R) (j : Fin 4) : lc R (q - q') j = lc R q j - lc R q' j := by
  rw [sub_eq_add_neg, lc_add, lc_neg, ← sub_eq_add_neg]

lemma lc_zero (j : Fin 4) : lc R 0 j = 0 := by
  have := lc_smul R 0 0 j; simpa using this

lemma isOpen_le (a : LocalField R) (ha : a ≠ 0) (c : LocalField R) :
    IsOpen {t : LocalField R | Valued.v (t - c) ≤ Valued.v a} := by
  have hva : Valued.v a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have : {t : LocalField R | Valued.v (t - c) ≤ Valued.v a} =
      (fun t => (t - c) * a⁻¹) ⁻¹' {s : LocalField R | Valued.v s ≤ 1} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, map_mul, map_inv₀]
    rw [mul_inv_le_iff₀ (zero_lt_iff.2 hva), one_mul]
  rw [this]
  have hO : IsOpen {s : LocalField R | Valued.v s ≤ 1} := Valued.isOpen_integer (R := LocalField R)
  exact hO.preimage ((continuous_id.sub continuous_const).mul continuous_const)

lemma isClosed_le_one : IsClosed {t : LocalField R | Valued.v t ≤ 1} := by
  have := Valued.isClosed_integer (R := LocalField R); exact this

def Olat : Set (LocalD R) := {q | ∀ j, Valued.v (lc R q j) ≤ 1}

lemma isClosed_Olat : IsClosed (Olat R) := by
  have : Olat R = ⋂ j, (fun q => lc R q j) ⁻¹' {t : LocalField R | Valued.v t ≤ 1} := by
    ext q; simp [Olat]
  rw [this]
  exact isClosed_iInter fun j => (isClosed_le_one R).preimage (continuous_lc R j)

lemma v_gc_le {x : D} (hx : x ∈ orderLattice) (j : Fin 4) :
    Valued.v (algebraMap F (LocalField R) (gc x j)) ≤ 1 := by
  obtain ⟨w, hw⟩ := gc_int hx j
  rw [← hw, v_alg_OF]; exact HeightOneSpectrum.intValuation_le_one R w

lemma localize_mem_Olat {x : D} (hx : x ∈ orderLattice) : localize R x ∈ Olat R := by
  intro j; rw [lc_localize]; exact v_gc_le R hx j

lemma completed_O_sub : completed (orderLattice : Set D) R ⊆ Olat R :=
  closure_minimal (by rintro _ ⟨x, hx, rfl⟩; exact localize_mem_Olat R hx) (isClosed_Olat R)

lemma v_alg_eq (f : F) : Valued.v (algebraMap F (LocalField R) f) = R.valuation F f := by
  rw [HeightOneSpectrum.algebraMap_adicCompletion]
  exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' R _

lemma mem_O_of_local (x : D) (h : ∀ R : Place, localize R x ∈ Olat R) : x ∈ orderLattice := by
  rw [mem_O_iff_gc]
  intro j
  obtain ⟨w, hw⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := OF) F (gc x j)
    (fun R => by have := h R j; rwa [lc_localize, v_alg_eq] at this)
  exact ⟨w, hw⟩

def cball (r : ℤᵐ⁰) (q0 : LocalD R) : Set (LocalD R) := {q | ∀ j, Valued.v (lc R q j - lc R q0 j) ≤ r}

lemma isOpen_cball (a : LocalField R) (ha : a ≠ 0) (q0 : LocalD R) : IsOpen (cball R (Valued.v a) q0) := by
  have : cball R (Valued.v a) q0 = ⋂ j, (fun q => lc R q j) ⁻¹' {t : LocalField R | Valued.v (t - lc R q0 j) ≤ Valued.v a} := by
    ext q; simp [cball]
  rw [this]
  exact isOpen_iInter_of_finite fun j => (isOpen_le R a ha _).preimage (continuous_lc R j)

lemma mem_cball_self (r : ℤᵐ⁰) (q0 : LocalD R) : q0 ∈ cball R r q0 := by
  intro j; simp

lemma smul_LI (c : LocalIntegers R) (q : LocalD R) : c • q = (c : LocalField R) • q := by
  rfl

lemma zm_le_exp (γ : ℤᵐ⁰) : ∃ N : ℕ, γ ≤ exp (N : ℤ) := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact ⟨0, zero_le⟩
  · refine ⟨(log γ).toNat, ?_⟩
    conv_lhs => rw [← exp_log hγ]
    exact exp_le_exp.2 (Int.self_le_toNat _)

lemma lattice_upper (L : Set (LocalD R)) (hL : localFullLattice R L) :
    ∃ N : ℕ, ∀ q ∈ L, ∀ j, Valued.v (lc R q j) ≤ exp (N : ℤ) := by
  obtain ⟨Λ, rfl, ⟨S, hS⟩, -⟩ := hL
  let γ : ℤᵐ⁰ := S.sup (fun g => Finset.univ.sup (fun j => Valued.v (lc R g j)))
  obtain ⟨N, hN⟩ := zm_le_exp γ
  refine ⟨N, fun q hq => ?_⟩
  rw [SetLike.mem_coe, ← hS] at hq
  suffices ∀ j, Valued.v (lc R q j) ≤ γ from fun j => (this j).trans hN
  induction hq using Submodule.span_induction with
  | mem g hg =>
    intro j
    exact (Finset.le_sup (f := fun j => Valued.v (lc R g j)) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun g => Finset.univ.sup (fun j => Valued.v (lc R g j))) hg)
  | zero => intro j; rw [lc_zero, map_zero]; exact zero_le
  | add x y _ _ hx hy =>
    intro j; rw [lc_add]; exact (Valued.v.map_add _ _).trans (max_le (hx j) (hy j))
  | smul c x _ hx =>
    intro j
    rw [smul_LI, lc_smul, map_mul]
    calc Valued.v (c : LocalField R) * Valued.v (lc R x j) ≤ 1 * Valued.v (lc R x j) :=
          mul_le_mul' ((HeightOneSpectrum.mem_adicCompletionIntegers (R := OF) (K := F) R).1 c.2) le_rfl
      _ ≤ γ := by rw [one_mul]; exact hx j

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical IsDedekindDomain Topology WithZero Filter
open scoped Quaternion

variable (R : Place)

lemma mem_nhds_LF {x : LocalField R} {U : Set (LocalField R)} (hU : U ∈ 𝓝 x) :
    ∃ N : ℕ, ∀ y, Valued.v (y - x) ≤ exp (-(N:ℤ)) → y ∈ U := by
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.1 hU
  obtain ⟨N, hN⟩ := zm_eventually_lt 1 _ (emb_unit_ne_zero_H γ)
  refine ⟨N, fun y hy => hγ ?_⟩
  simp only [Set.mem_ofPred_eq]
  rw [Valuation.restrict_lt_iff_lt_embedding]
  exact lt_of_le_of_lt hy (by simpa using hN N le_rfl)

lemma tendsto_of_v_le (f : ℕ → LocalField R) (x : LocalField R)
    (h : ∀ n, Valued.v (f n - x) ≤ exp (-(n:ℤ))) : Tendsto f atTop (𝓝 x) := by
  intro U hU
  obtain ⟨N, hN⟩ := mem_nhds_LF R hU
  simp only [mem_map, mem_atTop_sets, Set.mem_preimage]
  exact ⟨N, fun n hn => hN _ ((h n).trans (exp_le_exp.2 (by omega)))⟩

lemma continuous_add_local : Continuous (fun p : LocalD R × LocalD R => p.1 + p.2) := by
  apply continuous_induced_rng.2
  have : (fun p : LocalD R × LocalD R => (QuaternionAlgebra.equivTuple (-1 : LocalField R) 0 (-3)).toFun (p.1 + p.2)) =
      fun p => QuaternionAlgebra.equivTuple (-1 : LocalField R) 0 (-3) p.1 +
        QuaternionAlgebra.equivTuple (-1 : LocalField R) 0 (-3) p.2 := by
    funext p
    show QuaternionAlgebra.linearEquivTuple (-1 : LocalField R) 0 (-3) (p.1 + p.2) = _
    rw [map_add]; rfl
  rw [Function.comp_def, this]
  exact ((continuous_tuple_local (R := R)).comp continuous_fst).add ((continuous_tuple_local (R := R)).comp continuous_snd)

instance localContinuousAdd : ContinuousAdd (LocalD R) := ⟨continuous_add_local R⟩

noncomputable def Phi (t : Fin 4 → LocalField R) : LocalD R := ∑ j, t j • localize R (orderBasis j)

lemma continuous_Phi : Continuous (Phi R) := by
  unfold Phi
  refine continuous_finsetSum _ fun j _ => ?_
  exact (continuous_smul_local R _).comp (continuous_apply j)

lemma Phi_lc (q : LocalD R) : Phi R (fun j => lc R q j) = q := (local_decompose R q).symm

lemma Olat_sub_completed : Olat R ⊆ completed (orderLattice : Set D) R := by
  intro q hq
  choose z hz using fun (n : ℕ) (j : Fin 4) => dense_OF R (lc R q j) (hq j) n
  let x : ℕ → D := fun n => ∑ j, ((z n j : OF) : F) • orderBasis j
  have hx : ∀ n, x n ∈ orderLattice := fun n => mem_O_of_coords _ (z n) rfl
  have hloc : ∀ n, localize R (x n) = Phi R (fun j => algebraMap F (LocalField R) (z n j : F)) := by
    intro n
    simp only [x, Phi, Fin.sum_univ_four, localize_add_H, localize_smul_H]
  have ht : Tendsto (fun n => fun j => algebraMap F (LocalField R) (z n j : F)) atTop (𝓝 (fun j => lc R q j)) := by
    rw [tendsto_pi_nhds]
    intro j
    apply tendsto_of_v_le
    intro n
    rw [← Valuation.map_neg, neg_sub]; exact hz n j
  have h2 := ((continuous_Phi R).tendsto _).comp ht
  rw [Phi_lc] at h2
  refine mem_closure_of_tendsto h2 (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, ← hloc]
  exact ⟨x n, hx n, rfl⟩

theorem completed_O_eq : completed (orderLattice : Set D) R = Olat R :=
  Set.Subset.antisymm (completed_O_sub R) (Olat_sub_completed R)

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical IsDedekindDomain Topology WithZero Filter
open scoped Quaternion

variable (R : Place)

lemma LI_smul_mem (Λ : Submodule (LocalIntegers R) (LocalD R)) {t : LocalField R} (ht : Valued.v t ≤ 1)
    {w : LocalD R} (hw : w ∈ Λ) : t • w ∈ Λ := by
  have := Λ.smul_mem (⟨t, (HeightOneSpectrum.mem_adicCompletionIntegers (R := OF) (K := F) R).2 ht⟩ :
    LocalIntegers R) hw
  rwa [smul_LI] at this

lemma exists_OF_le (γ : LocalField R) (hγ : γ ≠ 0) :
    ∃ c : OF, c ≠ 0 ∧ R.intValuation c ≤ Valued.v γ := by
  have hv : Valued.v γ ≠ 0 := (Valuation.ne_zero_iff _).2 hγ
  obtain ⟨c, hc0, hc⟩ := exists_small R (-(log (Valued.v γ))).toNat
  refine ⟨c, hc0, hc.trans ?_⟩
  conv_rhs => rw [← exp_log hv]
  exact exp_le_exp.2 (by have := Int.self_le_toNat (-(log (Valued.v γ))); omega)

lemma lattice_lower (L : Set (LocalD R)) (hL : localFullLattice R L) :
    ∃ c : OF, c ≠ 0 ∧ ∀ q, (∀ j, Valued.v (lc R q j) ≤ R.intValuation c) → q ∈ L := by
  obtain ⟨Λ, rfl, -, hspan⟩ := hL
  have claim : ∀ v ∈ Submodule.span (LocalField R) (Λ : Set (LocalD R)),
      ∃ γ : LocalField R, γ ≠ 0 ∧ Valued.v γ ≤ 1 ∧ γ • v ∈ Λ := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx => exact ⟨1, one_ne_zero, by simp, by simpa using hx⟩
    | zero => exact ⟨1, one_ne_zero, by simp, by simpa using Λ.zero_mem⟩
    | add x y _ _ hx hy =>
      obtain ⟨γ1, h1, h1', h1''⟩ := hx
      obtain ⟨γ2, h2, h2', h2''⟩ := hy
      refine ⟨γ1 * γ2, mul_ne_zero h1 h2, by rw [map_mul]; exact mul_le_one' h1' h2', ?_⟩
      rw [smul_add]
      refine Λ.add_mem ?_ ?_
      · rw [mul_comm, mul_smul]; exact LI_smul_mem R Λ h2' h1''
      · rw [mul_smul]; exact LI_smul_mem R Λ h1' h2''
    | smul t x _ hx =>
      obtain ⟨γ, hγ, hγ1, hγx⟩ := hx
      by_cases ht : Valued.v t ≤ 1
      · refine ⟨γ, hγ, hγ1, ?_⟩
        rw [smul_comm]; exact LI_smul_mem R Λ ht hγx
      · have ht0 : t ≠ 0 := by rintro rfl; simp at ht
        push Not at ht
        refine ⟨γ / t, div_ne_zero hγ ht0, ?_, ?_⟩
        · rw [map_div₀]
          exact (div_le_one₀ (zero_lt_one.trans ht)).2 (hγ1.trans ht.le)
        · rw [smul_smul, div_mul_cancel₀ γ ht0]; exact hγx
  have hb : ∀ k, ∃ γ : LocalField R, γ ≠ 0 ∧ Valued.v γ ≤ 1 ∧ γ • localize R (orderBasis k) ∈ Λ :=
    fun k => claim _ (by rw [hspan]; trivial)
  choose γ hγ0 hγ1 hγm using hb
  set g := γ 0 * γ 1 * γ 2 * γ 3
  have hg0 : g ≠ 0 := by simp only [g]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hγ0 0) (hγ0 1)) (hγ0 2)) (hγ0 3)
  have hgm : ∀ k, g • localize R (orderBasis k) ∈ Λ := by
    intro k
    fin_cases k
    · rw [show g = (γ 1 * γ 2 * γ 3) * γ 0 by simp only [g]; ring, mul_smul]
      exact LI_smul_mem R Λ (by simp only [map_mul]; exact mul_le_one' (mul_le_one' (hγ1 1) (hγ1 2)) (hγ1 3)) (hγm 0)
    · rw [show g = (γ 0 * γ 2 * γ 3) * γ 1 by simp only [g]; ring, mul_smul]
      exact LI_smul_mem R Λ (by simp only [map_mul]; exact mul_le_one' (mul_le_one' (hγ1 0) (hγ1 2)) (hγ1 3)) (hγm 1)
    · rw [show g = (γ 0 * γ 1 * γ 3) * γ 2 by simp only [g]; ring, mul_smul]
      exact LI_smul_mem R Λ (by simp only [map_mul]; exact mul_le_one' (mul_le_one' (hγ1 0) (hγ1 1)) (hγ1 3)) (hγm 2)
    · rw [show g = (γ 0 * γ 1 * γ 2) * γ 3 by simp only [g], mul_smul]
      exact LI_smul_mem R Λ (by simp only [map_mul]; exact mul_le_one' (mul_le_one' (hγ1 0) (hγ1 1)) (hγ1 2)) (hγm 3)
  obtain ⟨c, hc0, hc⟩ := exists_OF_le R g hg0
  refine ⟨c, hc0, fun q hq => ?_⟩
  have hvg : Valued.v g ≠ 0 := (Valuation.ne_zero_iff _).2 hg0
  rw [SetLike.mem_coe, local_decompose R q]
  refine Λ.sum_mem fun j _ => ?_
  have : lc R q j • localize R (orderBasis j) = (lc R q j / g) • (g • localize R (orderBasis j)) := by
    rw [smul_smul, div_mul_cancel₀ _ hg0]
  rw [this]
  refine LI_smul_mem R Λ ?_ (hgm j)
  rw [map_div₀]
  exact (div_le_one₀ (zero_lt_iff.2 hvg)).2 ((hq j).trans hc)

lemma lattice_upper' (L : Set (LocalD R)) (hL : localFullLattice R L) :
    ∃ c : OF, c ≠ 0 ∧ ∀ q ∈ L, ∀ j, R.intValuation c * Valued.v (lc R q j) ≤ 1 := by
  obtain ⟨N, hN⟩ := lattice_upper R L hL
  obtain ⟨c, hc0, hc⟩ := exists_small R N
  refine ⟨c, hc0, fun q hq j => ?_⟩
  calc R.intValuation c * Valued.v (lc R q j) ≤ exp (-(N:ℤ)) * exp (N:ℤ) := mul_le_mul' hc (hN q hq j)
    _ = 1 := by rw [← exp_add]; simp

lemma isClosed_lattice (L : Set (LocalD R)) (hL : localFullLattice R L) : IsClosed L := by
  obtain ⟨c, hc0, hc⟩ := lattice_lower R L hL
  obtain ⟨Λ, hΛ, -, -⟩ := hL
  have hc' : algebraMap F (LocalField R) (c : F) ≠ 0 := by
    intro h; rw [← (Valuation.zero_iff Valued.v), v_alg_OF] at h
    exact R.intValuation_ne_zero _ hc0 h
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro q hq
  refine Filter.mem_of_superset ((isOpen_cball R _ hc' q).mem_nhds (mem_cball_self R _ q)) ?_
  intro q' hq' hq'L
  apply hq
  have hd : q - q' ∈ L := hc _ (fun j => by
    rw [lc_sub, ← Valuation.map_neg, neg_sub, ← v_alg_OF]; exact hq' j)
  rw [← hΛ] at hd hq'L ⊢
  have := Λ.add_mem hd hq'L
  rwa [sub_add_cancel] at this

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical IsDedekindDomain Topology WithZero Filter
open scoped Quaternion

lemma span_basis_top : Submodule.span F (Set.range orderBasis) = ⊤ := by
  rw [eq_top_iff]; intro x _
  rw [gc_decompose x]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

lemma basis_li : LinearIndependent F orderBasis :=
  linearIndependent_of_top_le_span_of_card_eq_finrank span_basis_top.ge
    (by rw [QuaternionAlgebra.finrank_eq_four]; simp)

lemma gc_basis (i j : Fin 4) : gc (orderBasis i) j = if i = j then 1 else 0 := by
  have h := gc_decompose (orderBasis i)
  have h0 : ∑ k, (gc (orderBasis i) k - if i = k then 1 else 0) • orderBasis k = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← h, sub_self]
  have := Fintype.linearIndependent_iff.1 basis_li _ h0 j
  exact sub_eq_zero.1 this

lemma gc_lin (z : Fin 4 → F) (j : Fin 4) : gc (∑ k, z k • orderBasis k) j = z j := by
  simp only [Fin.sum_univ_four, gc_add, gc_smul, gc_basis]
  fin_cases j <;> simp

variable (R : Place)

lemma lc_Phi (t : Fin 4 → LocalField R) (j : Fin 4) : lc R (Phi R t) j = t j := by
  simp only [Phi, Fin.sum_univ_four, lc_add, lc_smul, lc_localize, gc_basis]
  fin_cases j <;> simp

lemma lc_alg_smul (c : F) (x : D) (j : Fin 4) :
    lc R (localize R (c • x)) j = algebraMap F (LocalField R) c * lc R (localize R x) j := by
  rw [localize_smul_H, lc_smul]

lemma iv_prod_le (S : Finset Place) (f : Place → OF) (R : Place) (hR : R ∈ S) :
    R.intValuation (∏ R' ∈ S, f R') ≤ R.intValuation (f R) := by
  rw [map_prod, ← Finset.mul_prod_erase S _ hR]
  calc R.intValuation (f R) * ∏ x ∈ S.erase R, R.intValuation (f x) ≤ R.intValuation (f R) * 1 :=
        mul_le_mul' le_rfl (Finset.prod_le_one' fun i _ => R.intValuation_le_one _)
    _ = _ := mul_one _

section global
variable (L : (R : Place) → Set (LocalD R)) (hfull : ∀ R, localFullLattice R (L R))
include hfull

lemma global_bound (hfin : {R | L R ≠ completed (orderLattice : Set D) R}.Finite) : ∃ a : OF, a ≠ 0 ∧ ∀ R : Place,
    (∀ q, (∀ j, Valued.v (lc R q j) ≤ R.intValuation a) → q ∈ L R) ∧
    (∀ q ∈ L R, ∀ j, R.intValuation a * Valued.v (lc R q j) ≤ 1) := by
  choose c hc0 hc using fun R => lattice_lower R (L R) (hfull R)
  choose c' hc0' hc' using fun R => lattice_upper' R (L R) (hfull R)
  set S := hfin.toFinset
  refine ⟨∏ R ∈ S, (c R * c' R), Finset.prod_ne_zero_iff.2 fun R _ => mul_ne_zero (hc0 R) (hc0' R),
    fun R => ?_⟩
  by_cases hR : R ∈ S
  · have h1 := iv_prod_le S (fun R => c R * c' R) R hR
    rw [map_mul] at h1
    have hle1 : R.intValuation (∏ R ∈ S, (c R * c' R)) ≤ R.intValuation (c R) :=
      h1.trans (by
        calc R.intValuation (c R) * R.intValuation (c' R) ≤ R.intValuation (c R) * 1 :=
              mul_le_mul' le_rfl (R.intValuation_le_one _)
          _ = _ := mul_one _)
    have hle2 : R.intValuation (∏ R ∈ S, (c R * c' R)) ≤ R.intValuation (c' R) :=
      h1.trans (by
        calc R.intValuation (c R) * R.intValuation (c' R) ≤ 1 * R.intValuation (c' R) :=
              mul_le_mul' (R.intValuation_le_one _) le_rfl
          _ = _ := one_mul _)
    refine ⟨fun q hq => hc R q fun j => (hq j).trans hle1, fun q hq j => ?_⟩
    exact (mul_le_mul' hle2 le_rfl).trans (hc' R q hq j)
  · have hL : L R = Olat R := by
      have : ¬ (L R ≠ completed (orderLattice : Set D) R) := fun h => hR (hfin.mem_toFinset.2 h)
      push Not at this; rw [this, completed_O_eq]
    rw [hL]
    refine ⟨fun q hq j => (hq j).trans (R.intValuation_le_one _), fun q hq j => ?_⟩
    calc _ ≤ 1 * 1 := mul_le_mul' (R.intValuation_le_one _) (hq j)
      _ = 1 := one_mul _

noncomputable def Asub : Submodule OF D where
  carrier := {x | ∀ R, localize R x ∈ L R}
  add_mem' := by
    intro x y hx hy R
    obtain ⟨Λ, hΛ, -, -⟩ := hfull R
    rw [localize_add_H, ← hΛ]
    exact Λ.add_mem (by rw [← SetLike.mem_coe, hΛ]; exact hx R) (by rw [← SetLike.mem_coe, hΛ]; exact hy R)
  zero_mem' := by
    intro R
    obtain ⟨Λ, hΛ, -, -⟩ := hfull R
    rw [localize_zero, ← hΛ]; exact Λ.zero_mem
  smul_mem' := by
    intro c x hx R
    obtain ⟨Λ, hΛ, -, -⟩ := hfull R
    show localize R (c • x) ∈ L R
    rw [smul_OF_D'', localize_smul_H, ← hΛ]
    refine LI_smul_mem R Λ ?_ (by rw [← SetLike.mem_coe, hΛ]; exact hx R)
    rw [v_alg_OF]; exact R.intValuation_le_one _

end global

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical IsDedekindDomain Topology WithZero Filter
open scoped Quaternion

lemma val_coe_OF (R : Place) (z : OF) : R.valuation F (z : F) = R.intValuation z := by
  rw [show ((z : F)) = algebraMap OF F z from rfl, HeightOneSpectrum.valuation_of_algebraMap]

lemma gc_zero (j : Fin 4) : gc 0 j = 0 := by
  have := gc_smul 0 0 j; simpa using this

lemma gc_sub (x y : D) (j : Fin 4) : gc (x - y) j = gc x j - gc y j := by
  have h := gc_add (x - y) y j
  rw [sub_add_cancel] at h; rw [h]; ring

lemma gc_sum {ι : Type*} (s : Finset ι) (f : ι → D) (j : Fin 4) :
    gc (∑ i ∈ s, f i) j = ∑ i ∈ s, gc (f i) j := by
  refine Finset.induction_on s (by simpa using gc_zero j) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, gc_add, ih]

lemma B_sandwich (L' : Submodule OF D) (hfg : L'.FG) (hspan : Submodule.span F (L' : Set D) = ⊤) :
    ∃ b : OF, b ≠ 0 ∧ (∀ y ∈ orderLattice, (b:F) • y ∈ L') ∧ (∀ x ∈ L', (b:F) • x ∈ orderLattice) := by
  obtain ⟨S, hS⟩ := hfg
  choose nd hnd using fun (g : D) (j : Fin 4) => IsLocalization.surj (nonZeroDivisors OF) (gc g j)
  obtain ⟨bu, hbu⟩ : ∃ bu : OF, bu = ∏ g ∈ S, ∏ j, ((nd g j).2 : OF) := ⟨_, rfl⟩
  have hbu0 : bu ≠ 0 := by
    rw [hbu]
    exact Finset.prod_ne_zero_iff.2 fun g _ => Finset.prod_ne_zero_iff.2 fun j _ =>
      nonZeroDivisors.ne_zero (nd g j).2.2
  have hgen : ∀ g ∈ S, ∀ j, ∃ w : OF, (w : F) = (bu : F) * gc g j := by
    intro g hg j
    have hdvd : ((nd g j).2 : OF) ∣ bu := by
      rw [hbu]
      exact (Finset.dvd_prod_of_mem (fun j => ((nd g j).2 : OF)) (Finset.mem_univ j)).trans
        (Finset.dvd_prod_of_mem (fun g => ∏ j, ((nd g j).2 : OF)) hg)
    obtain ⟨k, hk⟩ := hdvd
    have h1 : gc g j * (((nd g j).2 : OF) : F) = (((nd g j).1 : OF) : F) := hnd g j
    refine ⟨k * (nd g j).1, ?_⟩
    rw [hk]; push_cast
    linear_combination (-((k : OF) : F)) * h1
  have hup : ∀ x ∈ L', ∀ j, ∃ w : OF, (w : F) = (bu : F) * gc x j := by
    intro x hx
    rw [← hS] at hx
    induction hx using Submodule.span_induction with
    | mem g hg => exact hgen g hg
    | zero => intro j; exact ⟨0, by simp [gc_zero]⟩
    | add x y _ _ hx hy =>
      intro j; obtain ⟨w1, h1⟩ := hx j; obtain ⟨w2, h2⟩ := hy j
      exact ⟨w1 + w2, by rw [gc_add]; push_cast; linear_combination h1 + h2⟩
    | smul c x _ hx =>
      intro j; obtain ⟨w, hw⟩ := hx j
      exact ⟨c * w, by rw [smul_OF_D'', gc_smul]; push_cast; linear_combination ((c : OF) : F) * hw⟩
  have claim : ∀ v ∈ Submodule.span F (L' : Set D), ∃ d : OF, d ≠ 0 ∧ (d : F) • v ∈ L' := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx => exact ⟨1, one_ne_zero, by simpa using hx⟩
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨d1, h1, h1'⟩ := hx; obtain ⟨d2, h2, h2'⟩ := hy
      refine ⟨d1 * d2, mul_ne_zero h1 h2, ?_⟩
      have e1 := L'.smul_mem d2 h1'; have e2 := L'.smul_mem d1 h2'
      rw [smul_OF_D'', smul_smul] at e1 e2
      rw [show ((d1 * d2 : OF) : F) • (x + y) = ((d2 : F) * (d1 : F)) • x + ((d1 : F) * (d2 : F)) • y by
        push_cast; rw [smul_add, mul_comm (d2 : F)]]
      exact L'.add_mem e1 e2
    | smul t x _ hx =>
      obtain ⟨d, hd, hd'⟩ := hx
      obtain ⟨⟨n, m⟩, hnm⟩ := IsLocalization.surj (nonZeroDivisors OF) t
      have hnm' : t * ((m : OF) : F) = ((n : OF) : F) := hnm
      refine ⟨d * m, mul_ne_zero hd (nonZeroDivisors.ne_zero m.2), ?_⟩
      have e := L'.smul_mem n hd'
      rw [smul_OF_D'', smul_smul] at e
      convert e using 1
      rw [smul_smul]; congr 1; push_cast
      linear_combination ((d : OF) : F) * hnm'
  choose dk hdk0 hdk using fun k => claim (orderBasis k) (by rw [hspan]; trivial)
  obtain ⟨bl, hbl⟩ : ∃ bl : OF, bl = ∏ k, dk k := ⟨_, rfl⟩
  have hbl0 : bl ≠ 0 := by rw [hbl]; exact Finset.prod_ne_zero_iff.2 fun k _ => hdk0 k
  have hlow : ∀ y ∈ orderLattice, (bl : F) • y ∈ L' := by
    intro y hy
    rw [gc_decompose y, Finset.smul_sum]
    refine L'.sum_mem fun j _ => ?_
    obtain ⟨w, hw⟩ := gc_int hy j
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem dk (Finset.mem_univ j)
    have e := L'.smul_mem (w * k) (hdk j)
    rw [smul_OF_D'', smul_smul] at e
    convert e using 1
    rw [smul_smul, ← hw, hbl, hk]; push_cast; congr 1; ring
  refine ⟨bu * bl, mul_ne_zero hbu0 hbl0, fun y hy => ?_, fun x hx => ?_⟩
  · have := L'.smul_mem bu (hlow y hy)
    rw [smul_OF_D'', smul_smul] at this; push_cast; exact this
  · rw [mem_O_iff_gc]; intro j
    obtain ⟨w, hw⟩ := hup x hx j
    exact ⟨bl * w, by rw [gc_smul]; push_cast; linear_combination ((bl : OF) : F) * hw⟩

theorem lattice_unique (L : (R : Place) → Set (LocalD R)) (hfull : ∀ R, localFullLattice R (L R))
    (B : Set D) (hB : fullLattice B) (hBL : ∀ R, completed B R = L R) :
    B = {x | ∀ R, localize R x ∈ L R} := by
  obtain ⟨L', rfl, hfg, hspan⟩ := hB
  apply Set.Subset.antisymm
  · intro x hx R
    rw [← hBL R]; exact subset_closure ⟨x, hx, rfl⟩
  intro x hx
  have hxc : ∀ R, localize R x ∈ completed (L' : Set D) R := fun R => by rw [hBL R]; exact hx R
  obtain ⟨b, hb0, hlow, hup⟩ := B_sandwich L' hfg hspan
  have hivb : ∀ R : Place, R.intValuation b ≠ 0 := fun R => R.intValuation_ne_zero _ hb0
  obtain ⟨R0, -⟩ := exists_placeQ
  have hbF : (b : F) ≠ 0 := fun h => hivb R0 (by rw [← val_coe_OF, h, map_zero])
  have hBv : ∀ w ∈ L', ∀ (R : Place) j, R.valuation F (b : F) * R.valuation F (gc w j) ≤ 1 := by
    intro w hw R j
    obtain ⟨z, hz⟩ := gc_int (hup w hw) j
    rw [← Valuation.map_mul, ← gc_smul, ← hz, val_coe_OF]; exact R.intValuation_le_one z
  obtain ⟨T, hmemT⟩ : ∃ T : Finset Place, ∀ R, R ∈ T ↔ R.intValuation b < 1 :=
    ⟨(finite_bad b hb0).toFinset, fun R => by rw [Set.Finite.mem_toFinset]; exact Iff.rfl⟩
  have hchoose : ∀ R : Place, ∃ yR ∈ L', ∀ j,
      R.valuation F (gc x j - gc yR j) ≤ R.valuation F (b : F) := by
    intro R
    have ha : algebraMap F (LocalField R) (b : F) ≠ 0 := by
      intro h; apply hivb R
      rw [← v_alg_OF, h, map_zero]
    obtain ⟨_, hq, ⟨yR, hyR, rfl⟩⟩ := mem_closure_iff.1 (hxc R) _ (isOpen_cball R _ ha (localize R x))
      (mem_cball_self R _ _)
    refine ⟨yR, hyR, fun j => ?_⟩
    have := hq j
    rw [lc_localize, lc_localize, ← map_sub, v_alg_eq, v_alg_eq, Valuation.map_sub_swap] at this
    exact this
  choose yR hyR hyRx using hchoose
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ R ∈ T, exp (-(M:ℤ)) ≤ R.intValuation b * R.intValuation b := by
    refine ⟨∑ R ∈ T, (-(2 * log (R.intValuation b))).toNat, fun R hR => ?_⟩
    have h1 : (-(2 * log (R.intValuation b))).toNat ≤ ∑ R ∈ T, (-(2 * log (R.intValuation b))).toNat :=
      Finset.single_le_sum (f := fun R : Place => (-(2 * log (R.intValuation b))).toNat)
        (fun _ _ => Nat.zero_le _) hR
    have h2 := Int.self_le_toNat (-(2 * log (R.intValuation b)))
    rw [← exp_log (hivb R), ← exp_add, exp_le_exp]
    omega
  choose e he1 he2 using fun R => crt_places T R M
  obtain ⟨y, hy⟩ : ∃ y : D, y = ∑ R ∈ T, ((e R : OF) : F) • yR R := ⟨_, rfl⟩
  have hyL : y ∈ L' := by
    rw [hy]; exact L'.sum_mem fun R _ => by rw [← smul_OF_D'']; exact L'.smul_mem _ (hyR R)
  have hz : (b : F)⁻¹ • (x - y) ∈ orderLattice := by
    rw [mem_O_iff_gc]
    intro j
    have hval : ∀ R : Place, R.valuation F (gc ((b : F)⁻¹ • (x - y)) j) ≤ 1 := by
      intro R
      rw [gc_smul, Valuation.map_mul, map_inv₀, val_coe_OF]
      suffices hs : R.valuation F (gc (x - y) j) ≤ R.intValuation b by
        calc (R.intValuation b)⁻¹ * R.valuation F (gc (x - y) j)
            ≤ (R.intValuation b)⁻¹ * R.intValuation b := mul_le_mul' le_rfl hs
          _ = 1 := inv_mul_cancel₀ (hivb R)
      by_cases hRT : R ∈ T
      · have hbv : R.valuation F (b : F) = R.intValuation b := val_coe_OF R b
        have hyRb : ∀ R', R.intValuation b * R.valuation F (gc (yR R') j) ≤ 1 := fun R' => by
          rw [← hbv]; exact hBv _ (hyR R') R j
        have small : ∀ c : OF, R.intValuation c ≤ exp (-(M:ℤ)) → ∀ R',
            R.valuation F ((c : F) * gc (yR R') j) ≤ R.intValuation b := by
          intro c hc R'
          rw [Valuation.map_mul, val_coe_OF]
          calc R.intValuation c * R.valuation F (gc (yR R') j)
              ≤ (R.intValuation b * R.intValuation b) * R.valuation F (gc (yR R') j) :=
                mul_le_mul' (hc.trans (hM R hRT)) le_rfl
            _ = R.intValuation b * (R.intValuation b * R.valuation F (gc (yR R') j)) := mul_assoc _ _ _
            _ ≤ R.intValuation b * 1 := mul_le_mul' le_rfl (hyRb R')
            _ = _ := mul_one _
        have hdec : gc (x - y) j = (gc x j - gc (yR R) j) + (((1 - e R : OF) : F) * gc (yR R) j)
            - ∑ R' ∈ T.erase R, ((e R' : OF) : F) * gc (yR R') j := by
          rw [gc_sub, hy, gc_sum]
          simp only [gc_smul]
          rw [← Finset.add_sum_erase T _ hRT]
          push_cast; ring
        rw [hdec]
        refine Valuation.map_sub_le _ (Valuation.map_add_le _ ?_ ?_) (Valuation.map_sum_le _ fun R' hR' => ?_)
        · rw [← hbv]; exact hyRx R j
        · exact small _ (he1 R) R
        · exact small _ (he2 R' R hRT (Finset.ne_of_mem_erase hR').symm) R'
      · have hb1 : R.intValuation b = 1 := le_antisymm (R.intValuation_le_one b)
          (not_lt.1 fun h => hRT ((hmemT R).2 h))
        have hBint : ∀ w ∈ L', R.valuation F (gc w j) ≤ 1 := fun w hw => by
          have := hBv w hw R j; rwa [val_coe_OF, hb1, one_mul] at this
        have hsub : completed (L' : Set D) R ⊆ Olat R := closure_minimal (by
          rintro _ ⟨w, hw, rfl⟩ j'
          rw [lc_localize, v_alg_eq]
          have := hBv w hw R j'; rwa [val_coe_OF, hb1, one_mul] at this) (isClosed_Olat R)
        have hxint : R.valuation F (gc x j) ≤ 1 := by
          have := hsub (hxc R) j
          rwa [lc_localize, v_alg_eq] at this
        rw [hb1, gc_sub]
        exact Valuation.map_sub_le _ hxint (hBint y hyL)
    obtain ⟨w, hw⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := OF) F
      (gc ((b : F)⁻¹ • (x - y)) j) hval
    exact ⟨w, hw⟩
  have hxy : x - y ∈ L' := by
    have := hlow _ hz
    rwa [smul_smul, mul_inv_cancel₀ hbF, one_smul] at this
  have := L'.add_mem hxy hyL
  rwa [sub_add_cancel] at this

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical IsDedekindDomain Topology WithZero Filter
open scoped Quaternion

lemma fullLattice_of_sandwich (Lsub : Submodule OF D) (a : OF) (ha : a ≠ 0)
    (h1 : ∀ y ∈ orderLattice, (a : F) • y ∈ Lsub) (h2 : ∀ x ∈ Lsub, (a : F) • x ∈ orderLattice) :
    fullLattice (Lsub : Set D) := by
  have haF : (a : F) ≠ 0 := by
    intro h; apply ha; exact (FaithfulSMul.algebraMap_injective OF F) (by rw [map_zero]; exact h)
  refine ⟨Lsub, rfl, ?_, ?_⟩
  · let f : D →ₗ[OF] D := (LinearMap.lsmul F D (a : F)⁻¹).restrictScalars OF
    have hfg : (orderLattice.map f).FG := (Submodule.fg_span (Set.finite_range _)).map f
    refine hfg.of_le ?_
    intro x hx
    refine ⟨(a : F) • x, h2 x hx, ?_⟩
    show (LinearMap.lsmul F D (a : F)⁻¹) ((a : F) • x) = x
    simp only [LinearMap.lsmul_apply, smul_smul, inv_mul_cancel₀ haF, one_smul]
  · rw [eq_top_iff, ← O_span_top]
    apply Submodule.span_le.2
    intro y hy
    have : y = (a : F)⁻¹ • ((a : F) • y) := by rw [smul_smul, inv_mul_cancel₀ haF, one_smul]
    rw [SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (h1 y hy))

lemma exists_exp_le (S : Finset Place) (g : Place → ℤᵐ⁰) (hg : ∀ R ∈ S, g R ≠ 0) (K : ℕ) :
    ∃ M : ℕ, K ≤ M ∧ ∀ R ∈ S, exp (-(M:ℤ)) ≤ g R := by
  refine ⟨K + ∑ R ∈ S, (-(log (g R))).toNat, Nat.le_add_right _ _, fun R hR => ?_⟩
  conv_rhs => rw [← exp_log (hg R hR)]
  apply exp_le_exp.2
  have h1 : (-(log (g R))).toNat ≤ ∑ R ∈ S, (-(log (g R))).toNat :=
    Finset.single_le_sum (f := fun R => (-(log (g R))).toNat) (fun _ _ => Nat.zero_le _) hR
  have h2 := Int.self_le_toNat (-(log (g R)))
  have h3 : (((-(log (g R))).toNat : ℕ) : ℤ) ≤ ((K + ∑ R ∈ S, (-(log (g R))).toNat : ℕ) : ℤ) := by
    exact_mod_cast le_trans h1 (Nat.le_add_left _ _)
  omega

variable (R : Place)

lemma continuous_const_smul_local (c : LocalField R) : Continuous (fun w : LocalD R => c • w) := by
  apply continuous_induced_rng.2
  have : (fun w : LocalD R => (QuaternionAlgebra.equivTuple (-1 : LocalField R) 0 (-3)).toFun (c • w)) =
      fun w => c • QuaternionAlgebra.equivTuple (-1 : LocalField R) 0 (-3) w := by
    funext w
    show QuaternionAlgebra.linearEquivTuple (-1 : LocalField R) 0 (-3) (c • w) = _
    rw [map_smul]; rfl
  rw [Function.comp_def, this]
  exact (continuous_tuple_local (R := R)).const_smul c

lemma v_alg_le_one (z : OF) : Valued.v (algebraMap F (LocalField R) (z : F)) ≤ 1 := by
  rw [v_alg_OF]; exact R.intValuation_le_one z

section global
variable (L : (R : Place) → Set (LocalD R)) (hfull : ∀ R, localFullLattice R (L R))

theorem A_fullLattice (hfin : {R | L R ≠ completed (orderLattice : Set D) R}.Finite) : fullLattice (Asub L hfull : Set D) := by
  obtain ⟨a, ha, hb⟩ := global_bound L hfull hfin
  refine fullLattice_of_sandwich _ a ha (fun y hy R => ?_) (fun x hx => ?_)
  · refine (hb R).1 _ fun j => ?_
    rw [lc_alg_smul, map_mul, v_alg_OF]
    calc R.intValuation a * Valued.v (lc R (localize R y) j) ≤ R.intValuation a * 1 :=
          mul_le_mul' le_rfl (localize_mem_Olat R hy j)
      _ = _ := mul_one _
  · apply mem_O_of_local
    intro R j
    rw [lc_alg_smul, map_mul, v_alg_OF]
    exact (hb R).2 _ (hx R) j

lemma A_lower (hfin : {R | L R ≠ completed (orderLattice : Set D) R}.Finite) (a : OF)
    (hb : ∀ R : Place, (∀ q, (∀ j, Valued.v (lc R q j) ≤ R.intValuation a) → q ∈ L R) ∧
      (∀ q ∈ L R, ∀ j, R.intValuation a * Valued.v (lc R q j) ≤ 1))
    (y : D) (hy : y ∈ orderLattice) : (a : F) • y ∈ Asub L hfull := by
  intro R
  refine (hb R).1 _ fun j => ?_
  rw [lc_alg_smul, map_mul, v_alg_OF]
  calc R.intValuation a * Valued.v (lc R (localize R y) j) ≤ R.intValuation a * 1 :=
        mul_le_mul' le_rfl (localize_mem_Olat R hy j)
    _ = _ := mul_one _

theorem completed_A_eq (hfin : {R | L R ≠ completed (orderLattice : Set D) R}.Finite) (R : Place) :
    completed (Asub L hfull : Set D) R = L R := by
  obtain ⟨a, ha, hb⟩ := global_bound L hfull hfin
  obtain ⟨Λ, hΛ, -, -⟩ := hfull R
  apply Set.Subset.antisymm
  · exact closure_minimal (by rintro _ ⟨x, hx, rfl⟩; exact hx R) (isClosed_lattice R (L R) (hfull R))
  intro q hq
  have hiv : R.intValuation a ≠ 0 := R.intValuation_ne_zero _ ha
  obtain ⟨K, hK⟩ : ∃ K : ℕ, exp (-(K:ℤ)) ≤ R.intValuation a := by
    refine ⟨(-(log (R.intValuation a))).toNat, ?_⟩
    conv_rhs => rw [← exp_log hiv]
    exact exp_le_exp.2 (by have := Int.self_le_toNat (-(log (R.intValuation a))); omega)
  have h2K : exp (-((2*K : ℕ) : ℤ)) ≤ R.intValuation a ^ 2 := by
    rw [show (-((2*K : ℕ) : ℤ)) = -(K:ℤ) + -(K:ℤ) by push_cast; ring, exp_add, pow_two]
    exact mul_le_mul' hK hK
  set T := (finite_bad a ha).toFinset
  obtain ⟨M, hKM, hM⟩ := exists_exp_le T (fun R' => R'.intValuation a ^ 2)
    (fun R' _ => pow_ne_zero _ (R'.intValuation_ne_zero _ ha)) (2*K)
  have hMK : exp (-(M:ℤ)) ≤ exp (-((2*K : ℕ) : ℤ)) := exp_le_exp.2 (by omega)
  set q' := algebraMap F (LocalField R) (a:F) • q
  have hq'j : ∀ j, lc R q' j = algebraMap F (LocalField R) (a:F) * lc R q j := fun j => lc_smul R _ _ j
  have hq' : ∀ j, Valued.v (lc R q' j) ≤ 1 := fun j => by
    rw [hq'j, map_mul, v_alg_OF]; exact (hb R).2 q hq j
  choose z hz using fun j => dense_OF R (lc R q' j) (hq' j) (2*K)
  obtain ⟨e, he1, he2⟩ := crt_places T R M
  set y : D := ∑ k, ((z k : OF) : F) • orderBasis k
  have hy : y ∈ orderLattice := mem_O_of_coords _ z rfl
  set x : D := ((e:F) * (a:F)⁻¹) • y
  have hlcx : ∀ (R' : Place) (j : Fin 4), lc R' (localize R' x) j = algebraMap F (LocalField R') (e:F) *
      (algebraMap F (LocalField R') (a:F))⁻¹ * algebraMap F (LocalField R') (z j : F) := by
    intro R' j
    rw [lc_alg_smul, lc_localize, gc_lin, map_mul, map_inv₀]
  have haR : algebraMap F (LocalField R) (a:F) ≠ 0 := by
    intro h; rw [← Valuation.zero_iff Valued.v, v_alg_OF] at h; exact hiv h
  have hdiff : ∀ j, Valued.v (lc R (localize R x - q) j) ≤ R.intValuation a := by
    intro j
    rw [lc_sub, hlcx]
    have hid : algebraMap F (LocalField R) (e:F) * (algebraMap F (LocalField R) (a:F))⁻¹ *
        algebraMap F (LocalField R) (z j : F) - lc R q j =
        (algebraMap F (LocalField R) (a:F))⁻¹ * ((algebraMap F (LocalField R) (e:F) - 1) *
          algebraMap F (LocalField R) (z j : F) + (algebraMap F (LocalField R) (z j : F) - lc R q' j)) := by
      rw [hq'j]; field_simp; ring
    rw [hid, map_mul, map_inv₀, v_alg_OF]
    have hW : Valued.v ((algebraMap F (LocalField R) (e:F) - 1) * algebraMap F (LocalField R) (z j : F) +
        (algebraMap F (LocalField R) (z j : F) - lc R q' j)) ≤ R.intValuation a ^ 2 := by
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul]
        have h1 : Valued.v (algebraMap F (LocalField R) (e:F) - 1) ≤ exp (-(M:ℤ)) := by
          have hce : ((1 - e : OF) : F) = 1 - (e : F) := by push_cast; ring
          rw [show algebraMap F (LocalField R) (e:F) - 1 = -algebraMap F (LocalField R) ((1 - e : OF) : F) by
            rw [hce, map_sub, map_one]; ring, Valuation.map_neg, v_alg_OF]
          exact he1
        calc _ ≤ exp (-(M:ℤ)) * 1 := mul_le_mul' h1 (v_alg_le_one R _)
          _ ≤ _ := by rw [mul_one]; exact hMK.trans h2K
      · rw [← Valuation.map_neg, neg_sub]; exact (hz j).trans h2K
    calc (R.intValuation a)⁻¹ * _ ≤ (R.intValuation a)⁻¹ * R.intValuation a ^ 2 := mul_le_mul' le_rfl hW
      _ = R.intValuation a := by rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hiv, one_mul]
  have hxA : x ∈ Asub L hfull := by
    intro R'
    rcases eq_or_ne R' R with rfl | hR'
    · have h1 := (hb R').1 _ hdiff
      rw [← hΛ] at hq h1 ⊢
      have := Λ.add_mem h1 hq
      rwa [sub_add_cancel] at this
    · apply (hb R').1
      intro j
      rw [hlcx, map_mul, map_mul, map_inv₀, v_alg_OF, v_alg_OF, v_alg_OF]
      have hiv' : R'.intValuation a ≠ 0 := R'.intValuation_ne_zero _ ha
      by_cases hT : R' ∈ T
      · calc R'.intValuation e * (R'.intValuation a)⁻¹ * R'.intValuation (z j)
            ≤ R'.intValuation a ^ 2 * (R'.intValuation a)⁻¹ * 1 :=
              mul_le_mul' (mul_le_mul' ((he2 R' hT hR').trans (hM R' hT)) le_rfl) (R'.intValuation_le_one _)
          _ = R'.intValuation a := by rw [mul_one, pow_two, mul_assoc, mul_inv_cancel₀ hiv', mul_one]
      · have h1 : R'.intValuation a = 1 := by
          refine le_antisymm (R'.intValuation_le_one _) (not_lt.1 fun h => hT ?_)
          exact (finite_bad a ha).mem_toFinset.2 h
        rw [h1, inv_one, mul_one]
        calc R'.intValuation e * R'.intValuation (z j) ≤ 1 * 1 :=
              mul_le_mul' (R'.intValuation_le_one _) (R'.intValuation_le_one _)
          _ = 1 := one_mul _
  set u' := (algebraMap F (LocalField R) (a:F))⁻¹ • (q - localize R x)
  have hu' : u' ∈ Olat R := fun j => by
    rw [lc_smul, map_mul, map_inv₀, v_alg_OF]
    have hneg : Valued.v (lc R (q - localize R x) j) = Valued.v (lc R (localize R x - q) j) := by
      rw [← neg_sub, lc_neg, Valuation.map_neg]
    rw [hneg]
    calc (R.intValuation a)⁻¹ * _ ≤ (R.intValuation a)⁻¹ * R.intValuation a := mul_le_mul' le_rfl (hdiff j)
      _ = 1 := inv_mul_cancel₀ hiv
  have hu'c := Olat_sub_completed R hu'
  let φ := fun w : LocalD R => localize R x + algebraMap F (LocalField R) (a:F) • w
  have hφ : Continuous φ := continuous_const.add (continuous_const_smul_local R _)
  have hq_eq : φ u' = q := by
    simp only [φ, u', smul_smul, mul_inv_cancel₀ haR, one_smul, add_sub_cancel]
  rw [← hq_eq]
  refine closure_mono ?_ (image_closure_subset_closure_image hφ ⟨u', hu'c, rfl⟩)
  rintro _ ⟨_, ⟨y0, hy0, rfl⟩, rfl⟩
  refine ⟨x + (a:F) • y0, (Asub L hfull).add_mem hxA (A_lower L hfull hfin a hb y0 hy0), ?_⟩
  simp only [φ, localize_add_H, localize_smul_H]

end global

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical IsDedekindDomain Topology WithZero Filter
open scoped Quaternion

theorem local_to_global_lattices_P
    (L : (R : Place) → Set (LocalD R))
    (hfull : ∀ R, localFullLattice R (L R))
    (hfinite : {R | L R ≠ completed (orderLattice : Set D) R}.Finite) :
    let A : Set D := {x | ∀ R, localize R x ∈ L R}
    fullLattice A ∧ (∀ R, completed A R = L R) ∧
    (∀ B : Set D, fullLattice B → (∀ R, completed B R = L R) → B = A) ∧
    ∀ B : Set D, isOrder B →
      (∀ R, localRightIdeal R (completed B R) (L R)) → rightIdeal B A := by
  intro A
  refine ⟨A_fullLattice L hfull hfinite, fun R => completed_A_eq L hfull hfinite R,
    fun B hB hBL => lattice_unique L hfull B hB hBL, fun B _ hBR => ⟨A_fullLattice L hfull hfinite, ?_⟩⟩
  intro x hx b hb R
  show localize R (x * b) ∈ L R
  rw [localize_mul]
  exact (hBR R).2 _ (hx R) _ (subset_closure ⟨b, hb, rfl⟩)

end RamanujanLiftTower136.Tower


