-- Prove2me | Definitions.hex_84.hex_46.Def_RPLib_FX_SpFA_001
-- name    : RPLib_FX_SpFA_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T18:09:55.665262+00:00
-- url     : https://prove2.me/theorems/84461c4a-dbcb-596c-bfc8-1c266c538992
-- title:
--   Space-filling curves over finite fields, library file 001
-- statement:
--   File 001 of the library for space-filling curves over finite fields: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.SB_GalA`: S3-ZetaSB, E2b: the Galois action on `Rfin` and the twisted point bound
--   * `S3.SB_GalB`: S3-ZetaSB, E2b part B (generic half): Frobenius degree, lifting points, counting on `Fq[X]`
--   * `S3.SB_GalC`: S3-ZetaSB, E2b part C: the Galois-twist lower bound for a Galois function field
--   * `S3.SB_ClosA`: S3-ZetaSB, E1 part A: a Galois closure of `F / K` with an arbitrary constant extension
--   * `S3.SB_ClosB`: S3-ZetaSB, E1 part B: a place of `GalE Fq F n` of degree `ℓ(0)`
--   * `S4.Def_RP_FibBound_B_Arith`: S4-FibBound-B (route L): **one good line over a finite field**
--   * `S4.Def_RP_SpaceFill_A_Cnt`: S4-SpaceFill-A, file Cnt: every geometric class is a Frobenius class (counting core)
--   * `S4.Def_RP_SpaceFill_A_Ext`: S4-SpaceFill-A, file Ext: geometric elements of `π₁(A¹)` extend to finite Galois levels
--   * `S4.Def_RP_SpaceFill_A_ChebL`: S4-SpaceFill-A, file ChebL: Chebotarev on `A¹` at one finite level, with values in a finite field
--   * `S4.Def_RP_SpaceFill_A_ChebP`: S4-SpaceFill-A, file ChebP: from finite-field points to Frobenius elements of `π₁(A¹)`
--   * `S4.Def_RP_SpaceFill_A_Jordan`: S4-SpaceFill-A, file Jordan: a group is not a union of conjugates of a proper subgroup
--   * `S4.Def_RP_SpaceFill_A_Norm`: S4-SpaceFill-A, file Norm: `H ≤ T`, and `H_f` normalises `H` and `T`
--
--   **Formalization note.** One file of a library formalizing a theorem of Katz on space-filling curves over a finite field $\mathbb F_q$: for a homomorphism $\rho$ with open kernel from $\pi_1(\mathbb A^2)$ to a finite group, and for all large and sufficiently divisible $r$, the curve $C_r : y^{q^r} - y = x (x^{q^r} - x)$ in the affine plane has the same geometric monodromy group as the plane (`spaceFill_geo_eq`), together with Chebotarev's density theorem for $\mathbb A^2$ (`chebA2`) on which it rests. `Pi1 A K = maxUnram A K ≃ₐ[K] maxUnram A K` is the Galois group of the maximal subextension of an algebraic closure of `K` that is unramified over `A`, and `pi1geo A K p` is its subgroup fixing the elements algebraic over the prime field. The coordinate ring of $C_r$ is `BCn Fq r` with fraction field `LCn Fq r`; it is proved to be an integrally closed domain. Chebotarev's theorem on the affine line is proved from the Stepanov-Bombieri point counts for twisted Frobenius maps on curves, and carried to the plane along a line with the same geometric monodromy. It builds on the fundamental group libraries `RPLib_FX_EtArithB1_*`, `RPLib_FX_EtArithB3_*`, `RPLib_FX_FibB_*` and on the function field libraries `RPLib_S3_Places*`, `RPLib_S3_RR*`, `RPLib_S3_SB*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, Space filling curves over finite fields, Math. Res. Lett. 6 (1999), 613-624, and Corrections, Math. Res. Lett. 8 (2001), 689-691; E. Bombieri, Counting points on curves over finite fields (d'après S. A. Stepanov), Séminaire Bourbaki 430 (1973); A. Grothendieck, Revêtements étales et groupe fondamental, SGA 1

import Mathlib
import Definitions.hex_e4.hex_60.Def_RPLib_FX_FibB_005
import Definitions.hex_7c.hex_1c.Def_RPLib_S3_SBCount
import Definitions.hex_45.hex_36.Def_RPLib_S3_SBTransport

/-!
# Space-filling curves over finite fields, library file 001

Declarations of the formalization of Katz's theorem on space-filling curves over a finite field Fq: for a
homomorphism from pi_1(A^2) with open kernel to a finite group and for r large and divisible, the curve
C_r : y^(q^r) - y = x (x^(q^r) - x) has the same geometric monodromy group as the plane (spaceFill_geo_eq), and
Chebotarev's density theorem for A^2 (chebA2): point counts for twisted Frobenius maps on curves
(Stepanov-Bombieri), Chebotarev on the affine line, the irreducibility and normality of C_r and its
fundamental group, re-hosted declaration by declaration from the library modules below, on top of the
libraries RPLib_FX_FibB_*, RPLib_FX_EtArithB1_*, RPLib_FX_EtArithB3_* and RPLib_S3_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.SB_GalA`: S3-ZetaSB, E2b: the Galois action on `Rfin` and the twisted point bound
* `S3.SB_GalB`: S3-ZetaSB, E2b part B (generic half): Frobenius degree, lifting points, counting on `Fq[X]`
* `S3.SB_GalC`: S3-ZetaSB, E2b part C: the Galois-twist lower bound for a Galois function field
* `S3.SB_ClosA`: S3-ZetaSB, E1 part A: a Galois closure of `F / K` with an arbitrary constant extension
* `S3.SB_ClosB`: S3-ZetaSB, E1 part B: a place of `GalE Fq F n` of degree `ℓ(0)`
* `S4.Def_RP_FibBound_B_Arith`: S4-FibBound-B (route L): **one good line over a finite field**
* `S4.Def_RP_SpaceFill_A_Cnt`: S4-SpaceFill-A, file Cnt: every geometric class is a Frobenius class (counting core)
* `S4.Def_RP_SpaceFill_A_Ext`: S4-SpaceFill-A, file Ext: geometric elements of `π₁(A¹)` extend to finite Galois levels
* `S4.Def_RP_SpaceFill_A_ChebL`: S4-SpaceFill-A, file ChebL: Chebotarev on `A¹` at one finite level, with values in a finite field
* `S4.Def_RP_SpaceFill_A_ChebP`: S4-SpaceFill-A, file ChebP: from finite-field points to Frobenius elements of `π₁(A¹)`
* `S4.Def_RP_SpaceFill_A_Jordan`: S4-SpaceFill-A, file Jordan: a group is not a union of conjugates of a proper subgroup
* `S4.Def_RP_SpaceFill_A_Norm`: S4-SpaceFill-A, file Norm: `H ≤ T`, and `H_f` normalises `H` and `T`
-/

set_option autoImplicit false

-- ===== S3.SB_GalA =====
section

/-!
# S3-ZetaSB, E2b: the Galois action on `Rfin` and the twisted point bound

For a function field `E` over `Fq` that is Galois over `K = RatFunc Fq` with group `G`:
* `G` acts on `Rfin Fq E` (`galActRfin`), invariantly over `Fq[X]` (`isInvariant_poly`);
* an `L`-valued point `y` with `y ∘ g = Frob^m ∘ y` has a kernel `P` on which `g f ≡ f ^ (q ^ m)`
  (`valuation_twist_lt`), so twisted Stepanov bounds the number of such points
  (`card_twisted_le`): `N(g) ≤ ℓ0 (q ^ m + (2 g_E + 1) q ^ (m/2))`;
* if `ℓ0 ∣ m`, `N(g) = 0` unless `g` fixes the constant field (`fix_const_of_twist`).
-/

set_option autoImplicit false

open WithZero IsDedekindDomain Polynomial

namespace RamanujanPetersson.ZetaSB

open RR

section FF

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {E : Type*} [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]

noncomputable instance galActRfin : MulSemiringAction (E ≃ₐ[RatFunc Fq] E) (Places.Rfin Fq E) :=
  inferInstanceAs (MulSemiringAction (E ≃ₐ[RatFunc Fq] E) (integralClosure Fq[X] E))

instance smulCommClass_gal_poly_Rfin : SMulCommClass (E ≃ₐ[RatFunc Fq] E) Fq[X] (Places.Rfin Fq E) :=
  inferInstanceAs (SMulCommClass (E ≃ₐ[RatFunc Fq] E) Fq[X] (integralClosure Fq[X] E))

theorem coe_gal_smul (g : E ≃ₐ[RatFunc Fq] E) (b : Places.Rfin Fq E) :
    ((g • b : Places.Rfin Fq E) : E) = g (b : E) := rfl

theorem gal_algebraMap_Fq (g : E ≃ₐ[RatFunc Fq] E) (c : Fq) : g (algebraMap Fq E c) = algebraMap Fq E c := by
  rw [IsScalarTower.algebraMap_apply Fq (RatFunc Fq) E, AlgEquiv.commutes]

instance smulCommClass_gal_Fq_Rfin : SMulCommClass (E ≃ₐ[RatFunc Fq] E) Fq (Places.Rfin Fq E) where
  smul_comm g c b := by
    apply Subtype.ext
    change g ((c • b : Places.Rfin Fq E) : E) = ((c • (g • b) : Places.Rfin Fq E) : E)
    rw [Subalgebra.coe_smul, Subalgebra.coe_smul, coe_gal_smul, Algebra.smul_def, Algebra.smul_def, map_mul,
      gal_algebraMap_Fq]

/-- Fixed points of the full Galois group in `Rfin` are polynomials. -/
theorem isInvariant_poly [IsGalois (RatFunc Fq) E] :
    Algebra.IsInvariant Fq[X] (Places.Rfin Fq E) (E ≃ₐ[RatFunc Fq] E) := by
  refine ⟨fun b hb => ?_⟩
  have hfix : ∀ g : E ≃ₐ[RatFunc Fq] E, g (b : E) = b := fun g => congrArg Subtype.val (hb g)
  have hmem : (b : E) ∈ (⊥ : IntermediateField (RatFunc Fq) E) := by
    rw [← IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField (RatFunc Fq) E)]
    exact fun g => hfix g
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
  have hint : IsIntegral Fq[X] c := by
    have h2 : IsIntegral Fq[X] (b : E) := b.2
    rw [← hc] at h2
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom Fq[X] (RatFunc Fq) E)
      (algebraMap (RatFunc Fq) E).injective).mp h2
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨a, Subtype.ext ?_⟩
  rw [← hc, ← ha, ← IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) E]
  rfl

/-- If `g • b ≡ b ^ Q` modulo `P` for every integral `b` (with `Q` a power of the characteristic),
then `g f ≡ f ^ Q` at `P` for every `P`-integral `f`. -/
theorem valuation_twist_lt (g : E ≃ₐ[RatFunc Fq] E) (P : HeightOneSpectrum (Places.Rfin Fq E))
    (p k : ℕ) [hp : Fact p.Prime] [CharP E p]
    (h : ∀ b : Places.Rfin Fq E, g • b - b ^ (p ^ k) ∈ P.asIdeal) (f : E) (hf : P.valuation E f ≤ 1) :
    P.valuation E (g f - f ^ (p ^ k)) < 1 := by
  have hpk : 0 < p ^ k := pow_pos hp.out.pos k
  have hfixP : HeightOneSpectrum.equivOfRingEquiv (finEquiv g) P = P := by
    have := P.isMaximal
    apply HeightOneSpectrum.ext
    rw [equiv_asIdeal]
    have hle : P.asIdeal.map (finEquiv g) ≤ P.asIdeal := by
      rw [Ideal.map_le_iff_le_comap]
      intro b hb
      rw [Ideal.mem_comap]
      have h1 := h b
      have h2 : b ^ (p ^ k) ∈ P.asIdeal := Ideal.pow_mem_of_mem _ hb _ hpk
      have h3 : finEquiv g b = (g • b - b ^ (p ^ k)) + b ^ (p ^ k) := by
        rw [sub_add_cancel]; rfl
      rw [h3]; exact Ideal.add_mem _ h1 h2
    exact (Ideal.map_isMaximal_of_equiv (finEquiv g) (p := P.asIdeal)).eq_of_le P.isMaximal.ne_top hle
  have hv : ∀ x : E, P.valuation E (g x) = P.valuation E x := by
    intro x
    have := valuation_equiv (finEquiv g) (g : E →+* E) (fun r => rfl) P x
    rwa [hfixP] at this
  obtain ⟨a, ha⟩ := P.exists_valuation_sub_lt_of_integer hf (1 : (ℤᵐ⁰)ˣ)
  obtain ⟨e, he, hfe⟩ : ∃ e : E, P.valuation E e < 1 ∧ f = algebraMap (Places.Rfin Fq E) E a + e :=
    ⟨f - algebraMap (Places.Rfin Fq E) E a, by rw [Valuation.map_sub_swap]; simpa using ha, by ring⟩
  subst hfe
  have hfrob : ∀ x y : E, (x + y) ^ (p ^ k) = x ^ (p ^ k) + y ^ (p ^ k) := fun x y => add_pow_char_pow x y p k
  have h1 : P.valuation E (algebraMap (Places.Rfin Fq E) E (g • a - a ^ (p ^ k))) < 1 := by
    rw [HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact h a
  have h2 : P.valuation E (g e - e ^ (p ^ k)) < 1 := by
    refine Valuation.map_sub_lt _ (by rw [hv]; exact he) ?_
    rw [map_pow]; exact pow_lt_one₀ zero_le he hpk.ne'
  have hsplit : g (algebraMap (Places.Rfin Fq E) E a + e) - (algebraMap (Places.Rfin Fq E) E a + e) ^ (p ^ k) =
      algebraMap (Places.Rfin Fq E) E (g • a - a ^ (p ^ k)) + (g e - e ^ (p ^ k)) := by
    rw [hfrob, map_add, map_sub, map_pow]
    change g (a : E) + g e - ((a : E) ^ (p ^ k) + e ^ (p ^ k)) =
      ((g • a : Places.Rfin Fq E) : E) - (a : E) ^ (p ^ k) + (g e - e ^ (p ^ k))
    rw [coe_gal_smul]; ring
  rw [hsplit]; exact Valuation.map_add_lt _ h1 h2

variable (L : Type*) [Field L] [Algebra Fq L] [Finite L]

/-- The kernel of a twisted Frobenius point satisfies the congruence of `valuation_twist_lt`. -/
theorem sub_mem_kerPlace (g : E ≃ₐ[RatFunc Fq] E) (Q : ℕ) (φ : L →ₐ[Fq] L) (hφ : ∀ x, φ x = x ^ Q)
    (y : Places.Rfin Fq E →ₐ[Fq] L) (hy : twist y g = φ.comp y) (b : Places.Rfin Fq E) :
    g • b - b ^ Q ∈ (Places.kerPlace Fq L y).asIdeal := by
  change g • b - b ^ Q ∈ RingHom.ker y
  rw [RingHom.mem_ker, map_sub, map_pow]
  have := congrArg (fun z : Places.Rfin Fq E →ₐ[Fq] L => z b) hy
  simp only [twist_apply, AlgHom.comp_apply, hφ] at this
  rw [this, sub_self]

/-- Twisted points are at most the total degree of their kernels. -/
theorem card_twisted_le_sum [Fintype (Places.Rfin Fq E →ₐ[Fq] L)] [DecidableEq (Places.Rfin Fq E →ₐ[Fq] L)]
    [DecidableEq (HeightOneSpectrum (Places.Rfin Fq E))] (g : E ≃ₐ[RatFunc Fq] E) (φ : L →ₐ[Fq] L) :
    (Finset.univ.filter fun y : Places.Rfin Fq E →ₐ[Fq] L => twist y g = φ.comp y).card ≤
      ∑ P ∈ (Finset.univ.filter fun y : Places.Rfin Fq E →ₐ[Fq] L => twist y g = φ.comp y).image
        (Places.kerPlace Fq L), Places.deg Fq P := by
  classical
  rw [Finset.card_eq_sum_card_image (Places.kerPlace Fq L)]
  refine Finset.sum_le_sum fun P _ => ?_
  calc _ ≤ (Finset.univ.filter fun y : Places.Rfin Fq E →ₐ[Fq] L => Places.kerPlace Fq L y = P).card :=
        Finset.card_le_card fun y hy => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy.2
    _ = Nat.card {y : Places.Rfin Fq E →ₐ[Fq] L // Places.kerPlace Fq L y = P} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ ≤ Places.deg Fq P := by
        rw [Places.card_fiber]; split_ifs <;> simp

/-- **Twisted point bound.** `N(g) ≤ ℓ0 (Q0 ^ 2 + (2 g + 1) Q0)` when `φ = Frob_{Q0 ^ 2}`, `Q0 = p ^ k`,
`E` has a place `P0` of degree `ℓ0 = ℓ(0)` and `(g + ℓ0) ^ 2 < ℓ0 ^ 2 Q0`. -/
theorem card_twisted_le [Fintype (Places.Rfin Fq E →ₐ[Fq] L)] [DecidableEq (Places.Rfin Fq E →ₐ[Fq] L)]
    (g : E ≃ₐ[RatFunc Fq] E) (p : ℕ) [hp : Fact p.Prime] [CharP E p] (k Q0 : ℕ) (hQ0def : Q0 = p ^ k)
    (φ : L →ₐ[Fq] L) (hφ : ∀ x, φ x = x ^ (Q0 ^ 2))
    (P0 : Places.Place Fq E) (hP0 : P0.deg = ellF Fq E 0)
    (hQ0 : (genusF Fq E + ellF Fq E 0) ^ 2 < ellF Fq E 0 ^ 2 * Q0) :
    (Finset.univ.filter fun y : Places.Rfin Fq E →ₐ[Fq] L => twist y g = φ.comp y).card ≤
      ellF Fq E 0 * (Q0 ^ 2 + (2 * genusF Fq E + 1) * Q0) := by
  classical
  set s := Finset.univ.filter fun y : Places.Rfin Fq E →ₐ[Fq] L => twist y g = φ.comp y with hs
  set T := s.image (Places.kerPlace Fq L) with hT
  set T' : Finset (Places.Place Fq E) := T.map Function.Embedding.inl with hT'
  set ℓ0 := ellF Fq E 0 with hℓ0
  set gE := genusF Fq E with hgE
  have hQ2 : Q0 ^ 2 = p ^ (k * 2) := by rw [hQ0def, ← pow_mul]
  have hℓpos : 1 ≤ ℓ0 := by
    rcases Nat.eq_zero_or_pos ℓ0 with h0 | h0
    · rw [h0] at hQ0; simp at hQ0
    · exact h0
  have hB : ℓ0 * Q0 + 2 * gE ≤ ℓ0 * (Q0 + 2 * gE) := by rw [mul_add]; nlinarith
  have hmain := twisted_stepanovF g p k Q0 hQ0def P0 hP0 (Q0 + 2 * gE) hB hQ0 T' (by
      intro P hP _ f hf
      rw [hT', Finset.mem_map] at hP
      obtain ⟨P', hP', rfl⟩ := hP
      rw [hT, Finset.mem_image] at hP'
      obtain ⟨y, hy, rfl⟩ := hP'
      rw [hs, Finset.mem_filter] at hy
      change (Places.kerPlace Fq L y).valuation E (g f - f ^ (Q0 ^ 2)) < 1
      rw [hQ2]
      refine valuation_twist_lt g _ p (k * 2) (fun b => ?_) f hf
      rw [← hQ2]
      exact sub_mem_kerPlace L g (Q0 ^ 2) φ hφ y hy.2 b)
  have hle := card_twisted_le_sum L g φ
  rw [← hs, ← hT] at hle
  have hsumT : ∑ P ∈ T, Places.deg Fq P = ∑ P ∈ T', P.deg := by
    rw [hT', Finset.sum_map]; rfl
  have hsplit : ∑ P ∈ T', P.deg ≤ ∑ P ∈ T'.erase P0, P.deg + ℓ0 := by
    by_cases hP0T : P0 ∈ T'
    · rw [← Finset.add_sum_erase _ _ hP0T, hP0, add_comm]
    · rw [Finset.erase_eq_of_notMem hP0T]; exact Nat.le_add_right _ _
  have hQ0pos : 0 < Q0 := hQ0def ▸ pow_pos hp.out.pos k
  have hS : ∑ P ∈ T'.erase P0, P.deg ≤ ℓ0 * ((Q0 - 1) + Q0 * (Q0 + 2 * gE)) := by
    refine Nat.le_of_mul_le_mul_left ?_ hQ0pos
    calc Q0 * ∑ P ∈ T'.erase P0, P.deg ≤ ℓ0 * (Q0 * (Q0 - 1) + Q0 ^ 2 * (Q0 + 2 * gE)) := hmain
      _ = Q0 * (ℓ0 * ((Q0 - 1) + Q0 * (Q0 + 2 * gE))) := by ring
  have hX : ℓ0 * (Q0 ^ 2 + (2 * gE + 1) * Q0) = ℓ0 * ((Q0 - 1) + Q0 * (Q0 + 2 * gE)) + ℓ0 := by
    obtain ⟨Q1, rfl⟩ : ∃ Q1, Q0 = Q1 + 1 := ⟨Q0 - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  rw [hX]
  calc s.card ≤ ∑ P ∈ T, Places.deg Fq P := hle
    _ ≤ _ := by rw [hsumT]; exact hsplit.trans (Nat.add_le_add_right hS _)

/-- If `ℓ0 ∣ m`, a twisted Frobenius point forces `g` to fix the constant field. -/
theorem fix_const_of_twist {m : ℕ} (hm : Module.finrank Fq (Places.constField Fq E) ∣ m)
    (g : E ≃ₐ[RatFunc Fq] E) (φ : L →ₐ[Fq] L) (hφ : ∀ x, φ x = x ^ (Fintype.card Fq ^ m))
    (y : Places.Rfin Fq E →ₐ[Fq] L) (hy : twist y g = φ.comp y) (c : Places.constField Fq E) :
    g (c : E) = c := by
  classical
  have hgc : IsIntegral Fq (g (c : E)) := by
    have hc := Places.isIntegral_of_mem_constField Fq E c
    exact hc.map ((g : E →ₐ[RatFunc Fq] E).restrictScalars Fq)
  let gc : Places.constField Fq E := ⟨g c, mem_algebraicClosure_iff.mpr hgc.isAlgebraic⟩
  let ψ : Places.constField Fq E →ₐ[Fq] L := y.comp (Places.constToRfin Fq E)
  have hconst : ∀ x : Places.constField Fq E, x ^ (Fintype.card Fq ^ m) = x := by
    intro x
    have : Finite (Places.constField Fq E) := Module.finite_of_finite Fq
    let _ : Fintype (Places.constField Fq E) := Fintype.ofFinite _
    obtain ⟨j, hj⟩ := hm
    have hcard : Fintype.card (Places.constField Fq E) =
        Fintype.card Fq ^ Module.finrank Fq (Places.constField Fq E) := Module.card_eq_pow_finrank
    rw [hj, pow_mul, ← hcard]
    exact Places.pow_card_pow_eq x j
  have hψ : ψ gc = ψ c := by
    have h1 : Places.constToRfin Fq E gc = g • Places.constToRfin Fq E c := Subtype.ext rfl
    change y (Places.constToRfin Fq E gc) = y (Places.constToRfin Fq E c)
    rw [h1, ← twist_apply, hy, AlgHom.comp_apply, hφ, ← map_pow, ← map_pow, hconst]
  have := ψ.toRingHom.injective hψ
  exact congrArg Subtype.val this

end FF

end RamanujanPetersson.ZetaSB


end

-- ===== S3.SB_GalB =====
section

/-!
# S3-ZetaSB, E2b part B (generic half): Frobenius degree, lifting points, counting on `Fq[X]`

* `finrank_dvd_of_fixed` (B0): a finite field embedded in `L` with image fixed by `x ↦ x ^ (q ^ m)` has
  degree dividing `m`;
* `exists_algHom_comp_eq`, `exists_lift` (B2): `Fq`-points of `R` lift to `S` (integral, free of finite rank)
  when `m * (rank)! ∣ [L : Fq]`;
* `card_fixed_poly_ge` (B1): at least `q ^ m` points `Fq[X] → L` are fixed by `Frob^m`;
* group and constant-field facts used in the assembly.
-/

set_option autoImplicit false

open Polynomial Module

namespace RamanujanPetersson.ZetaSB

section Generic

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- (B0) A finite field embedded in `L` with image fixed by `x ↦ x ^ (q ^ m)` has degree dividing `m`. -/
theorem finrank_dvd_of_fixed {κ L : Type*} [Field κ] [Algebra Fq κ] [Finite κ] [Field L] [Algebra Fq L]
    (χ : κ →ₐ[Fq] L) (m : ℕ) (hχ : ∀ x, χ x ^ (Fintype.card Fq ^ m) = χ x) :
    finrank Fq κ ∣ m := by
  have h : ∀ x : κ, x ^ (Fintype.card Fq ^ m) = x := fun x => by
    have := hχ x
    rw [← map_pow] at this
    exact (χ : κ →+* L).injective this
  have h1 : FiniteField.frobeniusAlgHom Fq κ ^ m = 1 := by
    refine AlgHom.ext fun x => ?_
    rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, AlgHom.one_apply]
    exact h x
  rw [← FiniteField.orderOf_frobeniusAlgHom Fq κ]
  exact orderOf_dvd_of_pow_eq_one h1

/-- Abstract lifting: an embedding `κ → L` extends along `κ → κ'` when `[κ' : Fq] ∣ [L : Fq]`. -/
theorem exists_algHom_comp_eq {κ κ' L : Type*} [Field κ] [Field κ'] [Field L] [Algebra Fq κ] [Algebra Fq κ']
    [Algebra Fq L] [Finite L] [Module.Finite Fq κ'] (ι : κ →ₐ[Fq] κ') (z : κ →ₐ[Fq] L)
    (h : finrank Fq κ' ∣ finrank Fq L) : ∃ ψ : κ' →ₐ[Fq] L, ψ.comp ι = z := by
  letI : Algebra κ κ' := ι.toRingHom.toAlgebra
  letI : Algebra κ L := z.toRingHom.toAlgebra
  haveI : IsScalarTower Fq κ κ' := IsScalarTower.of_algebraMap_eq fun c => (ι.commutes c).symm
  haveI : IsScalarTower Fq κ L := IsScalarTower.of_algebraMap_eq fun c => (z.commutes c).symm
  haveI : Module.Finite Fq L := Module.Finite.of_finite
  haveI : Module.Finite Fq κ := Module.Finite.of_injective (ι.toLinearMap) (ι : κ →+* κ').injective
  have h1 := Module.finrank_mul_finrank Fq κ κ'
  have h2 := Module.finrank_mul_finrank Fq κ L
  have hpos : 0 < finrank Fq κ := Module.finrank_pos
  have hd : finrank κ κ' ∣ finrank κ L := by
    rw [← h1, ← h2] at h
    exact (Nat.mul_dvd_mul_iff_left hpos).mp h
  obtain ⟨ψ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hd
  exact ⟨ψ.restrictScalars Fq, AlgHom.ext fun x => ψ.commutes x⟩

/-- The images of an `R`-basis of `S` span a residue field of `S` over a residue field of `R`. -/
theorem span_basis_quot_eq_top {R S k k' : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Free R S]
    [Module.Finite R S] [Field k] [CommRing k'] (π : R →+* k) (π' : S →+* k') (hπ' : Function.Surjective π')
    (ι : k →+* k') (hcomm : ∀ r, ι (π r) = π' (algebraMap R S r)) :
    letI := ι.toAlgebra
    Submodule.span k (Set.range fun i => π' (Module.Free.chooseBasis R S i)) = ⊤ := by
  letI := ι.toAlgebra
  classical
  set b := Module.Free.chooseBasis R S
  rw [eq_top_iff]
  rintro x -
  obtain ⟨s, rfl⟩ := hπ' x
  rw [← b.sum_repr s, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, ← hcomm]
  have := Submodule.smul_mem (Submodule.span k (Set.range fun i => π' (b i))) (π (b.repr s i))
    (Submodule.subset_span ⟨i, rfl⟩)
  rw [Algebra.smul_def] at this
  exact this

/-- (B2) Points of `R` fixed by `Frob^m` lift to `S` when `m * (rank_R S)! ∣ [L : Fq]`. -/
theorem exists_lift {R S L : Type*} [CommRing R] [Nontrivial R] [CommRing S] [Algebra R S] [Algebra Fq R] [Algebra Fq S]
    [IsScalarTower Fq R S] [Algebra.IsIntegral R S] [Module.Free R S] [Module.Finite R S]
    (hinj : Function.Injective (algebraMap R S)) [Field L] [Algebra Fq L] [Finite L] (m : ℕ)
    (z : R →ₐ[Fq] L) (hz : ∀ r, z r ^ (Fintype.card Fq ^ m) = z r)
    (hL : m * (finrank R S).factorial ∣ finrank Fq L) :
    ∃ y : S →ₐ[Fq] L, y.comp (IsScalarTower.toAlgHom Fq R S) = z := by
  classical
  set p := RingHom.ker z with hp
  haveI : p.IsPrime := RingHom.ker_isPrime z
  let zb : R ⧸ p →ₐ[Fq] L := Ideal.kerLiftAlg z
  have zb_inj : Function.Injective zb := Ideal.kerLiftAlg_injective z
  haveI : Finite (R ⧸ p) := Finite.of_injective zb zb_inj
  haveI hpmax : p.IsMaximal := Ideal.Quotient.maximal_of_isField p (Finite.isField_of_domain _)
  have hle : RingHom.ker (algebraMap R S) ≤ p := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le
  obtain ⟨P, hPmax, hPp⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral p hle
  letI : Field (R ⧸ p) := Ideal.Quotient.field p
  letI : Field (S ⧸ P) := Ideal.Quotient.field P
  have hle' : p ≤ P.comap (IsScalarTower.toAlgHom Fq R S) := hPp.ge
  let ι : R ⧸ p →ₐ[Fq] S ⧸ P := Ideal.quotientMapₐ P (IsScalarTower.toAlgHom Fq R S) hle'
  have hdeg1 : finrank Fq (R ⧸ p) ∣ m := by
    refine finrank_dvd_of_fixed zb m fun x => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hz a
  letI : Algebra (R ⧸ p) (S ⧸ P) := ι.toRingHom.toAlgebra
  haveI : IsScalarTower Fq (R ⧸ p) (S ⧸ P) := IsScalarTower.of_algebraMap_eq fun c => (ι.commutes c).symm
  have hspan := span_basis_quot_eq_top (Ideal.Quotient.mk p) (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
    ι.toRingHom (fun r => rfl)
  haveI : Module.Finite (R ⧸ p) (S ⧸ P) := by
    refine ⟨⟨Finset.univ.image fun i => Ideal.Quotient.mk P (Module.Free.chooseBasis R S i), ?_⟩⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact hspan
  haveI : Module.Finite Fq (R ⧸ p) := Module.Finite.of_finite
  haveI : Module.Finite Fq (S ⧸ P) := Module.Finite.trans (R ⧸ p) (S ⧸ P)
  have hrel : finrank (R ⧸ p) (S ⧸ P) ≤ finrank R S := by
    rw [Module.finrank_eq_card_chooseBasisIndex R S]
    exact finrank_le_of_span_eq_top hspan
  have hdvd2 : finrank (R ⧸ p) (S ⧸ P) ∣ (finrank R S).factorial :=
    Nat.dvd_factorial Module.finrank_pos hrel
  have htow : finrank Fq (S ⧸ P) = finrank Fq (R ⧸ p) * finrank (R ⧸ p) (S ⧸ P) :=
    (Module.finrank_mul_finrank Fq (R ⧸ p) (S ⧸ P)).symm
  have hdvd : finrank Fq (S ⧸ P) ∣ finrank Fq L := by
    rw [htow]; exact (Nat.mul_dvd_mul hdeg1 hdvd2).trans hL
  obtain ⟨ψ, hψ⟩ := exists_algHom_comp_eq ι zb hdvd
  refine ⟨ψ.comp (Ideal.Quotient.mkₐ Fq P), AlgHom.ext fun r => ?_⟩
  have := congrArg (fun f : R ⧸ p →ₐ[Fq] L => f (Ideal.Quotient.mk p r)) hψ
  exact this

/-- (B1) At least `q ^ m` points `Fq[X] → L` are fixed by `φ = Frob^m` when `m ∣ [L : Fq]`. -/
theorem card_fixed_poly_ge (p : ℕ) [Fact p.Prime] [CharP Fq p] {L : Type*} [Field L] [Algebra Fq L] [Finite L]
    [Fintype (Fq[X] →ₐ[Fq] L)] [DecidableEq (Fq[X] →ₐ[Fq] L)] (m : ℕ) (hm : m ≠ 0)
    (hL : m ∣ finrank Fq L) (φ : L →ₐ[Fq] L) (hφ : ∀ x, φ x = x ^ (Fintype.card Fq ^ m)) :
    Fintype.card Fq ^ m ≤ (Finset.univ.filter fun z : Fq[X] →ₐ[Fq] L => φ.comp z = z).card := by
  classical
  haveI : NeZero m := ⟨hm⟩
  let Lm := FiniteField.Extension Fq p m
  letI : Fintype Lm := Fintype.ofFinite Lm
  obtain ⟨χ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := Fq) (K := Lm) (L := L)
    (by rw [FiniteField.finrank_extension]; exact hL)
  have hcard : Fintype.card Lm = Fintype.card Fq ^ m := by
    rw [← Nat.card_eq_fintype_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card]
  let f : Lm → (Fq[X] →ₐ[Fq] L) := fun c => Polynomial.aeval (χ c)
  calc Fintype.card Fq ^ m = (Finset.univ : Finset Lm).card := by rw [Finset.card_univ, hcard]
    _ ≤ _ := by
      refine Finset.card_le_card_of_injOn f (fun c _ => ?_) (fun c _ c' _ h => ?_)
      · rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Polynomial.algHom_ext ?_⟩
        rw [AlgHom.comp_apply, Polynomial.aeval_X, hφ, ← map_pow, ← hcard, FiniteField.pow_card]
      · have := congrArg (fun z : Fq[X] →ₐ[Fq] L => z X) h
        simp only [f, Polynomial.aeval_X] at this
        exact (χ : Lm →+* L).injective this

/-- Polynomials integral over the constants are constant. -/
theorem eq_C_of_isIntegral {p : Fq[X]} (h : IsIntegral Fq p) : p = C (p.coeff 0) := by
  obtain ⟨f, hf, hfp⟩ := h
  have hcomp : f.comp p = 0 := by rw [Polynomial.comp, ← Polynomial.algebraMap_eq]; exact hfp
  have hdeg : f.natDegree * p.natDegree = 0 := by rw [← Polynomial.natDegree_comp, hcomp, natDegree_zero]
  have hf0 : f.natDegree ≠ 0 := by
    intro h0
    have h1 : f = 1 := (Polynomial.Monic.natDegree_eq_zero hf).mp h0
    rw [h1, Polynomial.one_comp] at hcomp
    exact one_ne_zero hcomp
  have h2 : p.natDegree = 0 := by
    rcases Nat.mul_eq_zero.mp hdeg with h | h
    · exact absurd h hf0
    · exact h
  exact Polynomial.eq_C_of_natDegree_eq_zero h2

/-- Rational functions integral over the constants are constants. -/
theorem ratFunc_eq_of_isIntegral {r : RatFunc Fq} (h : IsIntegral Fq r) :
    ∃ a : Fq, algebraMap Fq (RatFunc Fq) a = r := by
  have h2 : IsIntegral Fq[X] r := h.tower_top
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2
  have h3 : IsIntegral Fq p := by
    rw [← hp] at h
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom Fq Fq[X] (RatFunc Fq))
      (IsFractionRing.injective Fq[X] (RatFunc Fq))).mp h
  refine ⟨p.coeff 0, ?_⟩
  rw [← hp, IsScalarTower.algebraMap_apply Fq Fq[X] (RatFunc Fq), Polynomial.algebraMap_eq,
    ← eq_C_of_isIntegral h3]

/-- `Hom_Fq(S, L)` is finite for a Dedekind `S` with finite residue fields and an element of infinite order. -/
theorem finite_algHom_of_pow {S : Type*} [CommRing S] [IsDedekindDomain S] [Algebra Fq S]
    [Places.FiniteQuot S] [Infinite S] {t : S} (ht : ∀ N : ℕ, 2 ≤ N → t ^ N ≠ t)
    (L : Type*) [Field L] [Algebra Fq L] [Finite L] : Finite (S →ₐ[Fq] L) := by
  classical
  have : Module.Finite Fq L := Module.Finite.of_finite
  set T := (Places.finite_deg_dvd_of Fq ht (Module.finrank_pos (R := Fq) (M := L)).ne').toFinset
  have hmem : ∀ φ : S →ₐ[Fq] L, Places.kerPlace Fq L φ ∈ T := fun φ => by
    rw [Set.Finite.mem_toFinset]
    have := (Places.kerPlace Fq L φ).isMaximal
    letI : Field (S ⧸ (Places.kerPlace Fq L φ).asIdeal) := Ideal.Quotient.field _
    exact Places.finrank_dvd_of_algHom_field Fq (Places.fiberEquiv Fq L _ ⟨φ, rfl⟩)
  have hfib : ∀ P, {φ : S →ₐ[Fq] L | Places.kerPlace Fq L φ = P}.Finite := fun P => by
    have : Finite (S ⧸ P.asIdeal →ₐ[Fq] L) := Places.finite_algHom Fq
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ (Places.fiberEquiv Fq L P).symm)
  exact Set.finite_univ_iff.mp ((T.finite_toSet.biUnion fun P _ => hfib P).subset fun φ _ =>
    Set.mem_biUnion (hmem φ) rfl)

end Generic

end RamanujanPetersson.ZetaSB


end

-- ===== S3.SB_GalC =====
section

/-!
# S3-ZetaSB, E2b part C: the Galois-twist lower bound for a Galois function field

For `F ⊆ E` with `E / K` Galois (`K = RatFunc Fq`, group `G`, `Hs = Gal(E/F)` as the fixing subgroup of `ι F`):
* `constRes : G →* Aut(k'/Fq)` (restriction to the constant field `k'` of `E`) has range of size `ℓ0 = [k' : Fq]`
  (`card_gal_eq : |G| = ℓ0 |ker|`), and `|Hs| ≤ ℓ0 |Hs ⊓ ker|`;
* the `F`-side count `Σ_{h ∈ Hs} N(h) ≤ |Hs| · N_m(F)` and the `K`-side count `|G| q ^ m ≤ Σ_{g ∈ G} N(g)`;
* `lower_bound_core`: `q ^ m ≤ N_m(F) + |G| (2 g_E + 1) q ^ (m/2)` when `q ^ m = Q0 ^ 2` is large and `E` has a
  place of degree `ℓ0`.
-/

set_option autoImplicit false

open Polynomial Module IsDedekindDomain

namespace RamanujanPetersson.ZetaSB

open RR

section FF

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {E : Type*} [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]

instance finite_constField : Finite (Places.constField Fq E) := Module.finite_of_finite Fq

variable (Fq E) in
/-- Restriction of `Gal(E/K)` to the constant field `k'` of `E`. -/
noncomputable def constRes :
    (E ≃ₐ[RatFunc Fq] E) →* (Places.constField Fq E ≃ₐ[Fq] Places.constField Fq E) :=
  (AlgEquiv.restrictNormalHom (Places.constField Fq E)).comp (AlgEquiv.restrictScalarsHom Fq)

theorem constRes_apply (g : E ≃ₐ[RatFunc Fq] E) (c : Places.constField Fq E) :
    ((constRes Fq E g c : Places.constField Fq E) : E) = g c := by
  change ((AlgEquiv.restrictNormalHom (Places.constField Fq E) (AlgEquiv.restrictScalarsHom Fq g) c :
    Places.constField Fq E) : E) = g c
  rw [AlgEquiv.restrictNormalHom_apply]
  rfl

theorem mem_ker_constRes (g : E ≃ₐ[RatFunc Fq] E) :
    g ∈ (constRes Fq E).ker ↔ ∀ c : Places.constField Fq E, g (c : E) = c := by
  rw [MonoidHom.mem_ker, AlgEquiv.ext_iff]
  refine forall_congr' fun c => ?_
  rw [AlgEquiv.one_apply, ← constRes_apply, Subtype.ext_iff]

theorem fixedField_range_constRes [IsGalois (RatFunc Fq) E] :
    IntermediateField.fixedField (constRes Fq E).range = ⊥ := by
  rw [eq_bot_iff]
  intro c hc
  rw [IntermediateField.mem_fixedField_iff] at hc
  have hfix : ∀ g : E ≃ₐ[RatFunc Fq] E, g (c : E) = c := fun g => by
    have := hc (constRes Fq E g) ⟨g, rfl⟩
    rw [← constRes_apply, this]
  have hmem : (c : E) ∈ (⊥ : IntermediateField (RatFunc Fq) E) := by
    rw [← IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField (RatFunc Fq) E)]
    exact fun g => hfix g
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hmem
  have hint : IsIntegral Fq r := by
    have h2 : IsIntegral Fq (c : E) := Places.isIntegral_of_mem_constField Fq E c
    rw [← hr] at h2
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom Fq (RatFunc Fq) E)
      (algebraMap (RatFunc Fq) E).injective).mp h2
  obtain ⟨a, ha⟩ := ratFunc_eq_of_isIntegral hint
  rw [IntermediateField.mem_bot]
  refine ⟨a, Subtype.ext ?_⟩
  rw [← hr, ← ha, ← IsScalarTower.algebraMap_apply Fq (RatFunc Fq) E]
  rfl

theorem card_range_constRes [IsGalois (RatFunc Fq) E] :
    Nat.card (constRes Fq E).range = finrank Fq (Places.constField Fq E) := by
  have h1 : finrank Fq (IntermediateField.fixedField (constRes Fq E).range) = 1 :=
    IntermediateField.finrank_eq_one_iff.mpr fixedField_range_constRes
  rw [← IntermediateField.finrank_fixedField_eq_card, ← Module.finrank_mul_finrank Fq
    (IntermediateField.fixedField (constRes Fq E).range) (Places.constField Fq E), h1, one_mul]

/-- `|G| = ℓ0 · |ker constRes|`. -/
theorem card_gal_eq [IsGalois (RatFunc Fq) E] :
    Nat.card (E ≃ₐ[RatFunc Fq] E) = finrank Fq (Places.constField Fq E) * Nat.card (constRes Fq E).ker := by
  rw [← Subgroup.card_mul_index (constRes Fq E).ker, Subgroup.index_ker, card_range_constRes, mul_comm]

variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable (Fq) in
/-- `ι : F → E` on the rings of finite integers. -/
noncomputable def finMap (ι : F →ₐ[RatFunc Fq] E) : Places.Rfin Fq F →ₐ[Fq[X]] Places.Rfin Fq E :=
  (ι.restrictScalars Fq[X]).mapIntegralClosure

variable (L : Type*) [Field L] [Algebra Fq L] [Finite L]

theorem frob_pow_apply (m : ℕ) (x : L) :
    (FiniteField.frobeniusAlgHom Fq L ^ m) x = x ^ (Fintype.card Fq ^ m) := by
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

/-- `K`-side count: every Frobenius-fixed point of `Fq[X]` lifts to `Rfin E`, so `|G| q ^ m ≤ Σ_g N(g)`. -/
theorem card_gal_mul_le_sum [IsGalois (RatFunc Fq) E]
    [Fintype (Places.Rfin Fq E →ₐ[Fq] L)] [DecidableEq (Places.Rfin Fq E →ₐ[Fq] L)]
    [Fintype (E ≃ₐ[RatFunc Fq] E)] (p : ℕ) [Fact p.Prime] [CharP Fq p] (m : ℕ) (hm : m ≠ 0)
    (hL : m * (finrank Fq[X] (Places.Rfin Fq E)).factorial ∣ finrank Fq L)
    (φ : L →ₐ[Fq] L) (hφ : ∀ x, φ x = x ^ (Fintype.card Fq ^ m)) :
    Fintype.card (E ≃ₐ[RatFunc Fq] E) * Fintype.card Fq ^ m ≤
      ∑ g : E ≃ₐ[RatFunc Fq] E,
        (Finset.univ.filter fun y : Places.Rfin Fq E →ₐ[Fq] L => twist y g = φ.comp y).card := by
  classical
  haveI := isInvariant_poly (Fq := Fq) (E := E)
  haveI : Finite (Fq[X] →ₐ[Fq] L) :=
    Finite.of_injective (fun z : Fq[X] →ₐ[Fq] L => z X) fun z z' h => Polynomial.algHom_ext h
  letI : Fintype (Fq[X] →ₐ[Fq] L) := Fintype.ofFinite _
  rw [sum_card_twisted_eq (A := Fq[X]) φ]
  have hdvd : m ∣ finrank Fq L := (Dvd.intro _ rfl).trans hL
  calc Fintype.card (E ≃ₐ[RatFunc Fq] E) * Fintype.card Fq ^ m
      ≤ Fintype.card (E ≃ₐ[RatFunc Fq] E) * (Finset.univ.filter fun z : Fq[X] →ₐ[Fq] L => φ.comp z = z).card :=
        Nat.mul_le_mul_left _ (card_fixed_poly_ge p m hm hdvd φ hφ)
    _ = ∑ z ∈ Finset.univ.filter (fun z : Fq[X] →ₐ[Fq] L => φ.comp z = z), Fintype.card (E ≃ₐ[RatFunc Fq] E) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = _ := Finset.sum_congr rfl fun z hz => by
        rw [if_pos]
        rw [Finset.mem_filter] at hz
        have hz' : ∀ r, z r ^ (Fintype.card Fq ^ m) = z r := fun r => by
          rw [← hφ]
          exact congrArg (fun u : Fq[X] →ₐ[Fq] L => u r) hz.2
        obtain ⟨y, hy⟩ := exists_lift (R := Fq[X]) (S := Places.Rfin Fq E)
          (FunctionField.ringOfIntegers.algebraMap_injective Fq E) m z hz' hL
        exact ⟨y, hy⟩

end FF

end RamanujanPetersson.ZetaSB


end

-- ===== S3.SB_ClosA =====
section

/-!
# S3-ZetaSB, E1 part A: a Galois closure of `F / K` with an arbitrary constant extension

`K = RatFunc Fq`. `GalE0 Fq F` is the splitting field of the minimal polynomial of a primitive element of `F / K`;
`GalE Fq F n` is the splitting field over `GalE0` of `X ^ (q ^ (n+1)) - X`. Both carry the function-field instance
list; `GalE Fq F n` is Galois over `K` and `closureEmb Fq F n : F →ₐ[K] GalE Fq F n`.
-/

set_option autoImplicit false

open Polynomial Module IsDedekindDomain

namespace RamanujanPetersson.ZetaSB

/-- Towers compose: `A → B → C` and `A, B → C → D` give `A → B → D`. -/
theorem isScalarTower_of_towers (A B C D : Type*) [CommSemiring A] [CommSemiring B] [CommSemiring C]
    [Semiring D] [Algebra A B] [Algebra A C] [Algebra B C] [Algebra A D] [Algebra B D] [Algebra C D]
    [IsScalarTower A C D] [IsScalarTower B C D] [IsScalarTower A B C] : IsScalarTower A B D :=
  IsScalarTower.of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq A C D, IsScalarTower.algebraMap_eq B C D,
      IsScalarTower.algebraMap_eq A B C, RingHom.comp_assoc])

section Closure

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- A primitive-element power basis of `F / K`. -/
noncomputable abbrev primPB : PowerBasis (RatFunc Fq) F :=
  Field.powerBasisOfFiniteOfSeparable (RatFunc Fq) F

/-- The Galois closure `E0` of `F / K` (splitting field of the minimal polynomial of a primitive element). -/
abbrev GalE0 : Type _ := SplittingField (minpoly (RatFunc Fq) (primPB Fq F).gen)

instance : IsScalarTower Fq Fq[X] (GalE0 Fq F) :=
  isScalarTower_of_towers Fq Fq[X] (RatFunc Fq) (GalE0 Fq F)

instance : IsGalois (RatFunc Fq) (GalE0 Fq F) :=
  IsGalois.of_separable_splitting_field (Algebra.IsSeparable.isSeparable (RatFunc Fq) (primPB Fq F).gen)

instance : FunctionField Fq (GalE0 Fq F) := inferInstanceAs (FiniteDimensional (RatFunc Fq) (GalE0 Fq F))

/-- `X ^ (q ^ (n+1)) - X` over `K`. -/
noncomputable abbrev frobPoly (n : ℕ) : (RatFunc Fq)[X] := X ^ (Fintype.card Fq ^ (n + 1)) - X

/-- The Galois closure with constants `F_{q^(n+1)}` adjoined. -/
abbrev GalE (n : ℕ) : Type _ :=
  SplittingField ((frobPoly Fq n).map (algebraMap (RatFunc Fq) (GalE0 Fq F)))

variable (n : ℕ)

instance : IsScalarTower Fq[X] (RatFunc Fq) (GalE Fq F n) :=
  isScalarTower_of_towers Fq[X] (RatFunc Fq) (GalE0 Fq F) (GalE Fq F n)

instance : IsScalarTower Fq Fq[X] (GalE Fq F n) :=
  isScalarTower_of_towers Fq Fq[X] (GalE0 Fq F) (GalE Fq F n)

instance : IsScalarTower (RatFunc Fq) (GalE0 Fq F) (GalE Fq F n) := inferInstance

instance : FunctionField Fq (GalE Fq F n) :=
  Module.Finite.trans (GalE0 Fq F) (GalE Fq F n)

theorem charP_ringChar (R : Type*) [Field R] [Algebra Fq R] : CharP R (ringChar Fq) :=
  charP_of_injective_algebraMap (algebraMap Fq R).injective (ringChar Fq)

theorem ringChar_dvd_card_pow : ringChar Fq ∣ Fintype.card Fq ^ (n + 1) :=
  Dvd.dvd.mul_left ((CharP.cast_eq_zero_iff Fq (ringChar Fq) _).mp (FiniteField.cast_card_eq_zero Fq)) _

theorem one_lt_card_pow : 1 < Fintype.card Fq ^ (n + 1) :=
  Nat.one_lt_pow (Nat.succ_ne_zero n) Fintype.one_lt_card

theorem frobPoly_separable (R : Type*) [Field R] [Algebra Fq R] [Algebra (RatFunc Fq) R] :
    ((frobPoly Fq n).map (algebraMap (RatFunc Fq) R)).Separable := by
  haveI := charP_ringChar Fq R
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X]
  exact galois_poly_separable (ringChar Fq) _ (ringChar_dvd_card_pow Fq n)

instance : IsGalois (GalE0 Fq F) (GalE Fq F n) :=
  IsGalois.of_separable_splitting_field (frobPoly_separable Fq n (GalE0 Fq F))

instance : Algebra.IsSeparable (RatFunc Fq) (GalE Fq F n) :=
  Algebra.IsSeparable.trans (RatFunc Fq) (GalE0 Fq F) (GalE Fq F n)

instance : IsGalois (RatFunc Fq) (GalE Fq F n) := by
  refine isGalois_iff.mpr ⟨inferInstance, ?_⟩
  have h1 : minpoly (RatFunc Fq) (primPB Fq F).gen ≠ 0 :=
    minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)
  have h2 : frobPoly Fq n ≠ 0 := by
    have := frobPoly_separable Fq n (RatFunc Fq)
    rw [Algebra.algebraMap_self, Polynomial.map_id] at this
    exact this.ne_zero
  have := Polynomial.IsSplittingField.mul (K := GalE0 Fq F) (L := GalE Fq F n) _ _ h1 h2
  exact Normal.of_isSplittingField (minpoly (RatFunc Fq) (primPB Fq F).gen * frobPoly Fq n)

/-- A root of the minimal polynomial of the primitive element in `E0`. -/
noncomputable def rootE0 : GalE0 Fq F :=
  rootOfSplits (SplittingField.splits (minpoly (RatFunc Fq) (primPB Fq F).gen))
    (by
      rw [degree_map]
      exact (minpoly.degree_pos (Algebra.IsIntegral.isIntegral (primPB Fq F).gen)).ne')

theorem aeval_rootE0 : aeval (rootE0 Fq F) (minpoly (RatFunc Fq) (primPB Fq F).gen) = 0 := by
  rw [aeval_def, eval₂_eq_eval_map]
  exact eval_rootOfSplits _ _

/-- `F ↪ E0` over `K`. -/
noncomputable def embE0 : F →ₐ[RatFunc Fq] GalE0 Fq F :=
  (primPB Fq F).lift (rootE0 Fq F) (aeval_rootE0 Fq F)

/-- `F ↪ GalE n` over `K`. -/
noncomputable def closureEmb : F →ₐ[RatFunc Fq] GalE Fq F n :=
  (IsScalarTower.toAlgHom (RatFunc Fq) (GalE0 Fq F) (GalE Fq F n)).comp (embE0 Fq F)

end Closure

end RamanujanPetersson.ZetaSB


end

-- ===== S3.SB_ClosB =====
section

/-!
# S3-ZetaSB, E1 part B: a place of `GalE Fq F n` of degree `ℓ(0)`

Pick a finite place `P` of `E0 = GalE0 Fq F`, of degree `n + 1`, and a place `Q` of `E = GalE Fq F n` over it. A
Frobenius element `σ ∈ Gal(E/E0)` at `Q` (Mathlib `IsArithFrobAt.exists_of_isInvariant`) fixes the roots of
`X ^ (q ^ (n+1)) - X` (two roots differ by a constant, a unit), hence all of `E`, so `x ^ (q ^ (n+1)) = x` on the residue
field: `deg Q ∣ n + 1`. The `q ^ (n+1)` roots are constants, so `n + 1 ≤ ℓ0`, and `ℓ0 ∣ deg Q`: `deg Q = ℓ0 = ℓ(0)`.
-/

set_option autoImplicit false

open Polynomial Module IsDedekindDomain

namespace RamanujanPetersson.ZetaSB

open RR

section ClosB

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]

/-- Every function field has a finite place. -/
theorem exists_finPlace (E : Type*) [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
    [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
    [Algebra.IsSeparable (RatFunc Fq) E] :
    Nonempty (HeightOneSpectrum (Places.Rfin Fq E)) := by
  classical
  have hX : (Ideal.span {(X : Fq[X])}).IsPrime := (Ideal.span_singleton_prime X_ne_zero).mpr prime_X
  have hinj := FunctionField.ringOfIntegers.algebraMap_injective Fq E
  obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := Places.Rfin Fq E)
    (Ideal.span {(X : Fq[X])}) ⊥ (by rw [Ideal.comap_bot_of_injective _ hinj]; exact bot_le)
  refine ⟨⟨Q, hQ, fun h => ?_⟩⟩
  rw [h, Ideal.comap_bot_of_injective _ hinj] at hQc
  exact X_ne_zero (Ideal.span_singleton_eq_bot.mp hQc.symm)

variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- **E1**: some `GalE Fq F n` has a place of degree `ℓ(0)`. -/
theorem exists_galE_place : ∃ n : ℕ, ∃ P0 : Places.Place Fq (GalE Fq F n),
    P0.deg = ellF Fq (GalE Fq F n) 0 := by
  classical
  obtain ⟨P⟩ := exists_finPlace Fq (GalE0 Fq F)
  obtain ⟨n, hn⟩ : ∃ n, Places.deg Fq P = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Places.deg_pos Fq P).ne'
  refine ⟨n, ?_⟩
  set N := Fintype.card Fq ^ (n + 1) with hN
  set ι0 := IsScalarTower.toAlgHom (RatFunc Fq) (GalE0 Fq F) (GalE Fq F n) with hι0
  letI : Algebra (Places.Rfin Fq (GalE0 Fq F)) (Places.Rfin Fq (GalE Fq F n)) :=
    (finMap Fq ι0).toRingHom.toAlgebra
  haveI : IsScalarTower Fq[X] (Places.Rfin Fq (GalE0 Fq F)) (Places.Rfin Fq (GalE Fq F n)) :=
    IsScalarTower.of_algebraMap_eq fun a => Subtype.ext (by
      change algebraMap Fq[X] (GalE Fq F n) a = ι0 (algebraMap Fq[X] (GalE0 Fq F) a)
      exact ((ι0.restrictScalars Fq[X]).commutes a).symm)
  haveI : Algebra.IsIntegral (Places.Rfin Fq (GalE0 Fq F)) (Places.Rfin Fq (GalE Fq F n)) :=
    ⟨fun b => (Algebra.IsIntegral.isIntegral (R := Fq[X]) b).tower_top⟩
  have hinj : Function.Injective
      (algebraMap (Places.Rfin Fq (GalE0 Fq F)) (Places.Rfin Fq (GalE Fq F n))) :=
    fun a b h => Subtype.ext (ι0.injective (congrArg Subtype.val h))
  haveI := P.isPrime
  obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (S := Places.Rfin Fq (GalE Fq F n)) P.asIdeal ⊥
    (by rw [Ideal.comap_bot_of_injective _ hinj]; exact bot_le)
  have hQne : Q ≠ ⊥ := fun h => P.ne_bot (by rw [← hQc, h, Ideal.comap_bot_of_injective _ hinj])
  set Qh : HeightOneSpectrum (Places.Rfin Fq (GalE Fq F n)) := ⟨Q, hQ, hQne⟩ with hQh
  -- the decomposition setting: `G = Gal(E/E0)` inside `Gal(E/K)`
  haveI : SMulCommClass ι0.fieldRange.fixingSubgroup (Places.Rfin Fq (GalE0 Fq F))
      (Places.Rfin Fq (GalE Fq F n)) := ⟨fun h a b => Subtype.ext (by
    change (h : GalE Fq F n ≃ₐ[RatFunc Fq] GalE Fq F n) (ι0 a * b) =
      ι0 a * (h : GalE Fq F n ≃ₐ[RatFunc Fq] GalE Fq F n) b
    rw [map_mul, (IntermediateField.mem_fixingSubgroup_iff _ _).mp h.2 _ (ι0.mem_fieldRange.mpr ⟨a, rfl⟩)])⟩
  haveI : Algebra.IsInvariant (Places.Rfin Fq (GalE0 Fq F)) (Places.Rfin Fq (GalE Fq F n))
      ι0.fieldRange.fixingSubgroup := ⟨fun b hb => by
    have hfix : ∀ h ∈ ι0.fieldRange.fixingSubgroup, h (b : GalE Fq F n) = b :=
      fun h hh => congrArg Subtype.val (hb ⟨h, hh⟩)
    have hmem : (b : GalE Fq F n) ∈ ι0.fieldRange := by
      rw [← IsGalois.fixedField_fixingSubgroup ι0.fieldRange]
      exact (IntermediateField.mem_fixedField_iff _ _).mpr hfix
    obtain ⟨a, ha⟩ := ι0.mem_fieldRange.mp hmem
    have hint : IsIntegral Fq[X] a := by
      have hb2 : IsIntegral Fq[X] (b : GalE Fq F n) := b.2
      rw [← ha] at hb2
      exact (isIntegral_algHom_iff (ι0.restrictScalars Fq[X])
        (RingHom.injective (ι0.restrictScalars Fq[X]).toRingHom)).mp hb2
    exact ⟨⟨a, hint⟩, Subtype.ext ha⟩⟩
  haveI := Qh.isPrime
  haveI : Finite (Places.Rfin Fq (GalE Fq F n) ⧸ Qh.asIdeal) := Places.finite_residue Qh
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (Places.Rfin Fq (GalE0 Fq F))
    ι0.fieldRange.fixingSubgroup Qh.asIdeal
  have hcardP : Nat.card (Places.Rfin Fq (GalE0 Fq F) ⧸ Qh.asIdeal.under (Places.Rfin Fq (GalE0 Fq F))) = N := by
    rw [show Qh.asIdeal.under (Places.Rfin Fq (GalE0 Fq F)) = P.asIdeal from hQc, Places.card_residue_eq Fq P, hn]
  have hfr : ∀ b : Places.Rfin Fq (GalE Fq F n), σ • b - b ^ N ∈ Q := fun b => by
    have := hσ b
    rw [hcardP] at this
    exact this
  -- constants: roots of `X ^ N - X` are integral over `Fq`
  have hint : ∀ r : GalE Fq F n, r ^ N = r → IsIntegral Fq r := fun r hr =>
    ⟨X ^ N - X, monic_X_pow_sub (by rw [degree_X]; exact_mod_cast one_lt_card_pow Fq n), by
      simp [eval₂_sub, eval₂_X_pow, eval₂_X, hr]⟩
  have hfixr : ∀ r : GalE Fq F n, r ^ N = r →
      (σ : GalE Fq F n ≃ₐ[RatFunc Fq] GalE Fq F n) r = r := by
    intro r hr
    set s := (σ : GalE Fq F n ≃ₐ[RatFunc Fq] GalE Fq F n) r with hs
    have hsN : s ^ N = s := by rw [hs, ← map_pow, hr]
    by_contra hne
    have hc0 : s - r ≠ 0 := sub_ne_zero.mpr hne
    have hcm : s - r ∈ Places.constField Fq (GalE Fq F n) :=
      sub_mem ((mem_algebraicClosure_iff' (F := Fq)).mpr (hint s hsN))
        ((mem_algebraicClosure_iff' (F := Fq)).mpr (hint r hr))
    have hci : IsIntegral Fq (s - r)⁻¹ := (mem_algebraicClosure_iff' (F := Fq)).mp (inv_mem hcm)
    set rb : Places.Rfin Fq (GalE Fq F n) := ⟨r, (hint r hr).tower_top⟩ with hrb
    set ci : Places.Rfin Fq (GalE Fq F n) := ⟨(s - r)⁻¹, hci.tower_top⟩ with hci'
    have h1 := Q.mul_mem_left ci (hfr rb)
    have h2 : ci * (σ • rb - rb ^ N) = 1 := Subtype.ext (by
      change (s - r)⁻¹ * (s - r ^ N) = 1
      rw [hr, inv_mul_cancel₀ hc0])
    rw [h2] at h1
    exact hQ.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have hfixE0 : ∀ a : GalE0 Fq F, (σ : GalE Fq F n ≃ₐ[RatFunc Fq] GalE Fq F n)
      (algebraMap (GalE0 Fq F) (GalE Fq F n) a) = algebraMap (GalE0 Fq F) (GalE Fq F n) a :=
    fun a => (IntermediateField.mem_fixingSubgroup_iff _ _).mp σ.2 _ (ι0.mem_fieldRange.mpr ⟨a, rfl⟩)
  set σ' : GalE Fq F n →ₐ[GalE0 Fq F] GalE Fq F n :=
    { (σ : GalE Fq F n ≃ₐ[RatFunc Fq] GalE Fq F n).toAlgHom.toRingHom with commutes' := hfixE0 } with hσ'
  have hσid : σ' = AlgHom.id (GalE0 Fq F) (GalE Fq F n) := by
    refine AlgHom.ext_of_adjoin_eq_top (SplittingField.adjoin_rootSet _) fun r hr => ?_
    rw [mem_rootSet'] at hr
    have h2 := hr.2
    rw [aeval_map_algebraMap] at h2
    simp only [frobPoly, map_sub, map_pow, aeval_X] at h2
    exact hfixr r (sub_eq_zero.mp h2)
  have hall : ∀ x, (σ : GalE Fq F n ≃ₐ[RatFunc Fq] GalE Fq F n) x = x := fun x =>
    congrArg (fun φ : GalE Fq F n →ₐ[GalE0 Fq F] GalE Fq F n => φ x) hσid
  -- residue field of `Q` is fixed by `x ↦ x ^ N`
  have hdeg : Places.deg Fq Qh ∣ n + 1 := by
    haveI := Qh.isMaximal
    letI : Field (Places.Rfin Fq (GalE Fq F n) ⧸ Qh.asIdeal) := Ideal.Quotient.field _
    refine finrank_dvd_of_fixed (AlgHom.id Fq _) (n + 1) fun x => ?_
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 := hfr b
    have h2 : σ • b = b := Subtype.ext (hall b)
    rw [h2] at h1
    rw [AlgHom.id_apply, ← hN, ← map_pow, Ideal.Quotient.eq, ← neg_sub]
    exact Q.neg_mem h1
  -- the `N` roots are constants
  have hNle : N ≤ Fintype.card Fq ^ ellF Fq (GalE Fq F n) 0 := by
    rw [ellF_zero, ← Nat.card_eq_fintype_card (α := Fq), ← Module.natCard_eq_pow_finrank]
    have hc := card_rootSet_eq_natDegree (K := GalE Fq F n) (frobPoly_separable Fq n (GalE0 Fq F))
      (SplittingField.splits _)
    rw [natDegree_map, FiniteField.X_pow_card_sub_X_natDegree_eq (K' := RatFunc Fq) (one_lt_card_pow Fq n)]
      at hc
    rw [hN, ← hc, ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective (fun r => ⟨(r : GalE Fq F n), ?_⟩) fun a b h => ?_
    · have h2 := ((mem_rootSet'.mp r.2).2)
      rw [aeval_map_algebraMap] at h2
      simp only [frobPoly, map_sub, map_pow, aeval_X] at h2
      exact (mem_algebraicClosure_iff' (F := Fq)).mpr (hint _ (sub_eq_zero.mp h2))
    · have h' := congrArg Subtype.val h
      exact Subtype.ext h'
  have hle : n + 1 ≤ ellF Fq (GalE Fq F n) 0 := by
    by_contra h
    rw [not_le] at h
    exact absurd hNle (not_le.mpr (Nat.pow_lt_pow_right Fintype.one_lt_card h))
  refine ⟨Sum.inl Qh, ?_⟩
  have hdvd := Places.finrank_constField_dvd Fq (GalE Fq F n) (Sum.inl Qh)
  rw [Places.Place.deg_inl] at hdvd ⊢
  rw [← ellF_zero] at hdvd
  have h1 := Nat.le_of_dvd (Places.deg_pos Fq Qh) hdvd
  have h2 := Nat.le_of_dvd (Nat.succ_pos n) hdeg
  omega

end ClosB

end RamanujanPetersson.ZetaSB


end

-- ===== S4.Def_RP_FibBound_B_Arith =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B (route L): **one good line over a finite field**

`𝔽_q` finite of characteristic `p`, `ρ : π₁(𝔸²_{𝔽_q}) → G` with open kernel (`𝔸² = Spec 𝔽_q[X][X]`, `F2 = Frac`).
* `GoodLineData p Fq ρ`: a finite field `k' ⊇ 𝔽_q`, `s ∈ k'`, the line `lineAr Fq k' s : 𝔽_q[X][X] → k'[t]` (inner variable
  to `s·t`, outer variable to `t`), a pull point `w` of it, and
  `ρ(i_* π₁^geo(𝔸¹_{k'})) = ρ(π₁^geo(𝔸²_{𝔽_q}))` (`image_eq`);
* **`exists_goodLineData`**: such a line exists for every `ρ` with open kernel;
* `GoodLineData.image_eq_pow` (the same with `π₁^geo` written for any powers of `p`), `GoodLineData.isFrobPt`
  (Frobenius elements at points of the line are Frobenius elements at points of `𝔸²`).

Proof: `goodLine_range` (Range) for `ρ ∘ geoC` over `K = 𝔽̄_q` gives a constant slope `s0`; `k' = 𝔽_q(s0)`; the pull point
over `K` is moved to `k'` by `wLine` (LineA), and `iStar_wLine` compares the images.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson GalCover CurveCoh Lefschetz EtArithB1 EtArithB3 EtPi1Geo

section Data

variable {p : ℕ} {Fq : Type} [Field Fq] {Gf : Type} [Group Gf] {ρ : Pi1 Fq[X][X] (F2 Fq) →* Gf}

theorem GoodLineData.image_eq_pow (D : GoodLineData p Fq ρ) {e e' : ℕ} (he : 0 < e) (he' : 0 < e') :
    (pi1geo D.k'[X] (RatFunc D.k') (p ^ e)).map (ρ.comp (iStar D.w D.hw)) =
      (pi1geo Fq[X][X] (F2 Fq) (p ^ e')).map ρ := by
  rw [pi1geo_pow D.k'[X] (RatFunc D.k') p he, pi1geo_pow Fq[X][X] (F2 Fq) p he', D.image_eq]

/-- Frobenius elements transport along the good line. -/
theorem GoodLineData.isFrobPt (D : GoodLineData p Fq ρ) {Ω : Type} [Field Ω] (Fr : Ω →+* Ω) (u : D.k'[X] →+* Ω)
    {F : Pi1 D.k'[X] (RatFunc D.k')} (hF : IsFrobPt D.k'[X] (RatFunc D.k') Fr u F) :
    IsFrobPt Fq[X][X] (F2 Fq) Fr (u.comp (lineAr Fq D.k' D.s)) (iStar D.w D.hw F) := by
  rw [← D.alg_eq]
  exact isFrobPt_iStar D.w D.hw Fr u hF

end Data

section Image

end Image

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_SpaceFill_A_Cnt =====
section

/-!
# S4-SpaceFill-A, file Cnt: every geometric class is a Frobenius class (counting core)

For a function field `E / Fq`, Galois over `K = RatFunc Fq` with group `G`, and `g ∈ G` put
`N(g) = #{y : Rfin E → L | y ∘ g = Frob^m ∘ y}`. S3-ZetaSB gives `|G| q^m ≤ Σ_g N(g)` (`card_gal_mul_le_sum`),
`N(g) = 0` when `g` moves the constants (`fix_const_of_twist`), and the twisted Stepanov bound
`N(g) ≤ ℓ₀ (q^m + (2 g_E + 1) q^(m/2))` (`card_twisted_le`); also `|G| = ℓ₀ · |ker constRes|`.
Hence `N(g₀) > 0` for **every** `g₀` trivial on the constants, once `q^(m/2) > |G| (2 g_E + 1)`.
This is the Chebotarev theorem for `E / K` in the form needed by S4-SpaceFill-A.
* `count_pos`: the bookkeeping; `exists_twisted_pt`: the statement at one level.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial Module IsDedekindDomain

namespace RamanujanPetersson.SpaceFillA

open ZetaSB RR

/-- Bookkeeping: if every `N g ≤ ℓ₀ (Q₀² + c Q₀)`, `N` vanishes off `p0`, and the total is at least `|G| Q₀²` with
`|G| = ℓ₀ #p0`, then no `N g₀` with `p0 g₀` vanishes once `Q₀ > |G| c`. -/
theorem count_pos {G : Type*} [Fintype G] (N : G → ℕ) (p0 : G → Prop) [DecidablePred p0] (ℓ0 Q0 c : ℕ)
    (hU : ∀ g, N g ≤ ℓ0 * (Q0 ^ 2 + c * Q0)) (h0 : ∀ g, ¬ p0 g → N g = 0)
    (hG : Fintype.card G * Q0 ^ 2 ≤ ∑ g, N g)
    (hG0 : Fintype.card G = ℓ0 * (Finset.univ.filter p0).card) (hbig : Fintype.card G * c < Q0) (g0 : G)
    (hg0 : p0 g0) : 0 < N g0 := by
  classical
  rcases Nat.eq_zero_or_pos (N g0) with hz | hz
  swap
  · exact hz
  exfalso
  have hcG : 0 < Fintype.card G := Fintype.card_pos_iff.2 ⟨g0⟩
  have hℓ : 0 < ℓ0 := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hG0; omega
  have hmem : g0 ∈ Finset.univ.filter p0 := Finset.mem_filter.2 ⟨Finset.mem_univ _, hg0⟩
  have h1 : ∑ g, N g = ∑ g ∈ (Finset.univ.filter p0).erase g0, N g := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun g _ hg => ?_).symm
    by_cases hgg : g = g0
    · rw [hgg, hz]
    · exact h0 g fun hp => hg (Finset.mem_erase.2 ⟨hgg, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩⟩)
  have h2 : ∑ g ∈ (Finset.univ.filter p0).erase g0, N g ≤
      ((Finset.univ.filter p0).erase g0).card * (ℓ0 * (Q0 ^ 2 + c * Q0)) := by
    rw [← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun g _ => hU g
  rw [Finset.card_erase_of_mem hmem] at h2
  obtain ⟨a, ha⟩ : ∃ a, (Finset.univ.filter p0).card = a + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.2 ⟨g0, hmem⟩).ne'
  rw [ha] at h2 hG0
  rw [Nat.add_sub_cancel] at h2
  rw [hG0] at hG hbig
  rw [← h1] at h2
  have h3 : ℓ0 * ((a + 1) * Q0 ^ 2) ≤ ℓ0 * (a * (Q0 ^ 2 + c * Q0)) := by
    calc ℓ0 * ((a + 1) * Q0 ^ 2) = ℓ0 * (a + 1) * Q0 ^ 2 := by ring
      _ ≤ ∑ g, N g := hG
      _ ≤ a * (ℓ0 * (Q0 ^ 2 + c * Q0)) := h2
      _ = _ := by ring
  have h4 : (a + 1) * Q0 ^ 2 ≤ a * (Q0 ^ 2 + c * Q0) := Nat.le_of_mul_le_mul_left h3 hℓ
  have hQ0 : 0 < Q0 := by omega
  have h5 : Q0 * Q0 ≤ (a * c) * Q0 := by nlinarith
  have h6 : Q0 ≤ a * c := Nat.le_of_mul_le_mul_right h5 hQ0
  have h7 : a * c ≤ ℓ0 * (a + 1) * c := Nat.mul_le_mul_right c (by nlinarith)
  omega

section FF

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {E : Type*} [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]
variable (L : Type*) [Field L] [Algebra Fq L] [Finite L]

/-- **Chebotarev, counting core**: every `g₀ ∈ Gal(E/K)` trivial on the constants is a degree-`m` Frobenius. -/
theorem exists_twisted_pt [IsGalois (RatFunc Fq) E]
    (p : ℕ) [Fact p.Prime] [CharP E p] (k Q0 m : ℕ) (hm : m ≠ 0) (hQ0def : Q0 = p ^ k)
    (hq : Fintype.card Fq ^ m = Q0 ^ 2) (hℓ : finrank Fq (Places.constField Fq E) ∣ m)
    (hL : m * (finrank Fq[X] (Places.Rfin Fq E)).factorial ∣ finrank Fq L)
    (P0 : Places.Place Fq E) (hP0 : P0.deg = ellF Fq E 0)
    (hQ0 : (genusF Fq E + ellF Fq E 0) ^ 2 < ellF Fq E 0 ^ 2 * Q0)
    (hbig : Nat.card (E ≃ₐ[RatFunc Fq] E) * (2 * genusF Fq E + 1) < Q0)
    (g0 : E ≃ₐ[RatFunc Fq] E) (hg0 : g0 ∈ (constRes Fq E).ker) :
    ∃ y : Places.Rfin Fq E →ₐ[Fq] L, ∀ b, y (g0 • b) = y b ^ Fintype.card Fq ^ m := by
  classical
  haveI : CharP Fq p := (Algebra.charP_iff Fq E p).mpr inferInstance
  letI : Fintype (E ≃ₐ[RatFunc Fq] E) := Fintype.ofFinite _
  haveI : Finite (Places.Rfin Fq E →ₐ[Fq] L) :=
    finite_algHom_of_pow (fun N hN => Places.X_pow_ne_self Fq E hN) L
  letI : Fintype (Places.Rfin Fq E →ₐ[Fq] L) := Fintype.ofFinite _
  set φ : L →ₐ[Fq] L := FiniteField.frobeniusAlgHom Fq L ^ m with hφdef
  have hφ : ∀ x, φ x = x ^ (Fintype.card Fq ^ m) := frob_pow_apply L m
  have hφ' : ∀ x, φ x = x ^ (Q0 ^ 2) := fun x => by rw [hφ, hq]
  set N : (E ≃ₐ[RatFunc Fq] E) → ℕ := fun g =>
    (Finset.univ.filter fun y : Places.Rfin Fq E →ₐ[Fq] L => twist y g = φ.comp y).card with hN
  have hU : ∀ g, N g ≤ ellF Fq E 0 * (Q0 ^ 2 + (2 * genusF Fq E + 1) * Q0) := fun g =>
    card_twisted_le L g p k Q0 hQ0def φ hφ' P0 hP0 hQ0
  have h0 : ∀ g, ¬ (g ∈ (constRes Fq E).ker) → N g = 0 := by
    intro g hg
    by_contra hne
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    rw [Finset.mem_filter] at hy
    exact hg ((mem_ker_constRes g).mpr fun c => fix_const_of_twist L hℓ g φ hφ y hy.2 c)
  have hG : Fintype.card (E ≃ₐ[RatFunc Fq] E) * Q0 ^ 2 ≤ ∑ g, N g := by
    rw [← hq]; exact card_gal_mul_le_sum L p m hm hL φ hφ
  have hG0 : Fintype.card (E ≃ₐ[RatFunc Fq] E) =
      ellF Fq E 0 * (Finset.univ.filter (· ∈ (constRes Fq E).ker)).card := by
    rw [← Nat.card_eq_fintype_card, card_gal_eq, RR.ellF_zero, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Nat.card_eq_fintype_card] at hbig
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (count_pos N (· ∈ (constRes Fq E).ker) (ellF Fq E 0) Q0
    (2 * genusF Fq E + 1) hU h0 hG hG0 hbig g0 hg0)
  rw [Finset.mem_filter] at hy
  refine ⟨y, fun b => ?_⟩
  rw [← hφ]
  exact congrArg (fun u : Places.Rfin Fq E →ₐ[Fq] L => u b) hy.2

end FF

end RamanujanPetersson.SpaceFillA


end

-- ===== S4.Def_RP_SpaceFill_A_Ext =====
section

/-!
# S4-SpaceFill-A, file Ext: geometric elements of `π₁(A¹)` extend to finite Galois levels

Let `L ≤ K_U` be a finite Galois level over `K = RatFunc k'` and `ι : L → E` a `K`-embedding into a finite Galois
extension `E/K` (possibly ramified, with larger constants). Every `γ ∈ π₁^geo` gives `g ∈ Gal(E/K)` that is trivial
on the constants of `E` and restricts to `γ|_L` (`exists_ext_geo`). The constants of `E` embed in `K_U`
(`mem_maxUnram_of_isConst`), and `γ` fixes them.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.SpaceFillA

noncomputable section

open GalCover CurveCoh Lefschetz ZetaSB

variable (k' : Type) [Field k'] [Fintype k'] [DecidableEq (RatFunc k')]
variable {E : Type} [Field E] [Algebra k' E] [Algebra k'[X] E] [Algebra (RatFunc k') E]
  [IsScalarTower k'[X] (RatFunc k') E] [IsScalarTower k' k'[X] E] [FunctionField k' E]
  [Algebra.IsSeparable (RatFunc k') E]

/-- An element of a finite extension of `k'` is a constant for every `q = p ^ e`. -/
theorem isConst_of_finite {κ : Type} [Field κ] [Finite κ] {p : ℕ} [Fact p.Prime] [CharP κ p] (e : ℕ)
    (c : κ) : IsConst (p ^ e) c := by
  letI : Fintype κ := Fintype.ofFinite κ
  obtain ⟨n, -, hn⟩ := FiniteField.card κ p
  refine ⟨(n : ℕ), n.pos, ?_⟩
  have h1 : (p ^ e) ^ (n : ℕ) = Fintype.card κ ^ e := by rw [hn, ← pow_mul, ← pow_mul, mul_comm]
  rw [h1]
  exact FiniteField.pow_card_pow e c

/-- **Extension of geometric elements** to a finite Galois level `E`, trivially on the constants of `E`. -/
theorem exists_ext_geo [IsGalois (RatFunc k') E] {p : ℕ} [hp : Fact p.Prime] [CharP k' p] {e : ℕ} (he : 0 < e)
    {L : IntermediateField (RatFunc k') (AlgebraicClosure (RatFunc k'))} [FiniteDimensional (RatFunc k') L]
    [Normal (RatFunc k') L] (hLU : L ≤ maxUnram k'[X] (RatFunc k')) (ι : L →ₐ[RatFunc k'] E)
    {γ : Pi1 k'[X] (RatFunc k')} (hγ : γ ∈ pi1geo k'[X] (RatFunc k') (p ^ e)) :
    ∃ g ∈ (constRes k' E).ker, ∀ x : L, g (ι x) = ι (resPt k'[X] (RatFunc k') hLU γ x) := by
  haveI : CharP (RatFunc k') p := charP_of_injective_algebraMap (algebraMap k' (RatFunc k')).injective p
  haveI : CharP E p := charP_of_injective_algebraMap (algebraMap k' E).injective p
  -- an embedding `j : E → K̄` with `j ∘ ι` the inclusion of `L`
  obtain ⟨j, hj⟩ : ∃ j : E →ₐ[RatFunc k'] AlgebraicClosure (RatFunc k'), ∀ x : L, j (ι x) = x := by
    letI : Algebra L E := ι.toRingHom.toAlgebra
    haveI : IsScalarTower (RatFunc k') L E := IsScalarTower.of_algHom ι
    haveI : Algebra.IsAlgebraic L E := Algebra.IsAlgebraic.tower_top (K := RatFunc k') L
    let j0 : E →ₐ[L] AlgebraicClosure (RatFunc k') := IsAlgClosed.lift
    exact ⟨j0.restrictScalars (RatFunc k'), fun x => j0.commutes x⟩
  letI : Algebra E (AlgebraicClosure (RatFunc k')) := j.toRingHom.toAlgebra
  haveI : IsScalarTower (RatFunc k') E (AlgebraicClosure (RatFunc k')) := IsScalarTower.of_algHom j
  let γ' : AlgebraicClosure (RatFunc k') ≃ₐ[RatFunc k'] AlgebraicClosure (RatFunc k') :=
    AlgEquiv.liftNormal γ (AlgebraicClosure (RatFunc k'))
  have hγ' : ∀ x : maxUnram k'[X] (RatFunc k'), γ' (x : AlgebraicClosure (RatFunc k')) = (γ x :) := fun x =>
    AlgEquiv.liftNormal_commutes γ (AlgebraicClosure (RatFunc k')) x
  have hg : ∀ x : E, j (γ'.restrictNormal E x) = γ' (j x) := fun x => AlgEquiv.restrictNormal_commutes γ' E x
  refine ⟨γ'.restrictNormal E, (mem_ker_constRes _).2 fun c => ?_, fun x => ?_⟩
  · apply j.toRingHom.injective
    show j (γ'.restrictNormal E (c : E)) = j c
    rw [hg]
    haveI : CharP (Places.constField k' E) p :=
      charP_of_injective_algebraMap (algebraMap k' (Places.constField k' E)).injective p
    have hc : IsConst (p ^ e) (j (c : E)) :=
      ((isConst_of_finite e c).map (algebraMap (Places.constField k' E) E)).map j
    have hcU : j (c : E) ∈ maxUnram k'[X] (RatFunc k') := Kummer.mem_maxUnram_of_isConst k'[X] he hc
    have h1 := hγ ⟨j (c : E), hcU⟩ (by
      obtain ⟨n, hn, h⟩ := hc
      exact ⟨n, hn, Subtype.ext h⟩)
    have h2 := hγ' ⟨j (c : E), hcU⟩
    rw [h1] at h2
    exact h2
  · apply j.toRingHom.injective
    show j (γ'.restrictNormal E (ι x)) = j (ι _)
    rw [hg, hj, hj, resPt_apply]
    exact hγ' (IntermediateField.inclusion hLU x)

end

end RamanujanPetersson.SpaceFillA


end

-- ===== S4.Def_RP_SpaceFill_A_ChebL =====
section

/-!
# S4-SpaceFill-A, file ChebL: Chebotarev on `A¹` at one finite level, with values in a finite field

For a finite Galois level `L ≤ K_U` of `K = k'(t)` there are `m₀` and `D > 0` such that for all `m ≥ m₀` with `D ∣ m`,
every `γ ∈ π₁^geo` is, on `L`, a degree-`m` Frobenius at some point `y : O_L → Lf` with values in a finite field
(`cheb_level_fin`). Inputs: the Galois closure `GalE k' L n` with a place of degree `ℓ(0)` (S3-ZetaSB
`exists_galE_place`), `exists_ext_geo` and `exists_twisted_pt`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.SpaceFillA

noncomputable section

open GalCover CurveCoh Lefschetz ZetaSB RR

/-- Numerics: along `m = 2 ℓ j` with `j` large the hypotheses of `exists_twisted_pt` hold with `Q₀ = p ^ (r ℓ j)`. -/
theorem cheb_numerics {p r ℓ g G c j : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r) (hℓ : 1 ≤ ℓ)
    (hj : (g + ℓ) ^ 2 + G * c + 1 ≤ j) : (g + ℓ) ^ 2 < ℓ ^ 2 * p ^ (r * (ℓ * j)) ∧ G * c < p ^ (r * (ℓ * j)) := by
  have hjr : j ≤ r * (ℓ * j) := by
    calc j = 1 * (1 * j) := by ring
      _ ≤ r * (ℓ * j) := Nat.mul_le_mul hr (Nat.mul_le_mul_right j hℓ)
  have hjQ : j < p ^ (r * (ℓ * j)) := by
    calc j < 2 ^ j := j.lt_two_pow_self
      _ ≤ 2 ^ (r * (ℓ * j)) := Nat.pow_le_pow_right two_pos hjr
      _ ≤ _ := Nat.pow_le_pow_left hp _
  have h2 : p ^ (r * (ℓ * j)) ≤ ℓ ^ 2 * p ^ (r * (ℓ * j)) := Nat.le_mul_of_pos_left _ (by positivity)
  constructor <;> omega

/-- The level statement through a Galois function field `E ⊇ L` with a place of degree `ℓ(0)`. -/
theorem cheb_of_place {p : ℕ} [hp : Fact p.Prime] (k' : Type) [Field k'] [Fintype k'] [CharP k' p]
    [DecidableEq (RatFunc k')] {e : ℕ} (he : 0 < e) {L : IntermediateField (RatFunc k') (AlgebraicClosure (RatFunc k'))}
    [FiniteDimensional (RatFunc k') L] [IsGalois (RatFunc k') L] (hLU : L ≤ maxUnram k'[X] (RatFunc k'))
    {E : Type} [Field E] [Algebra k' E] [Algebra k'[X] E] [Algebra (RatFunc k') E]
    [IsScalarTower k'[X] (RatFunc k') E] [IsScalarTower k' k'[X] E] [FunctionField k' E]
    [Algebra.IsSeparable (RatFunc k') E] [IsGalois (RatFunc k') E] (ι : L →ₐ[RatFunc k'] E)
    (P0 : Places.Place k' E) (hP0 : P0.deg = ellF k' E 0) :
    ∃ m0 D : ℕ, 0 < D ∧ ∀ m : ℕ, m0 ≤ m → D ∣ m → ∀ γ ∈ pi1geo k'[X] (RatFunc k') (p ^ e),
      ∃ (Lf : Type) (_ : Field Lf) (_ : Algebra k' Lf) (_ : Finite Lf) (y : integralClosure k'[X] L →+* Lf),
        ∀ b, y (resPt k'[X] (RatFunc k') hLU γ • b) = y b ^ Fintype.card k' ^ m := by
  haveI : CharP E p := (Algebra.charP_iff k' E p).mp inferInstance
  obtain ⟨r, -, hcard⟩ := FiniteField.card k' p
  have hℓ1 : 1 ≤ ellF k' E 0 := by rw [← hP0]; exact P0.deg_pos
  refine ⟨2 * ellF k' E 0 * ((genusF k' E + ellF k' E 0) ^ 2 + Nat.card (E ≃ₐ[RatFunc k'] E) * (2 * genusF k' E + 1) + 1),
    2 * ellF k' E 0, by omega, fun m hm hDm γ hγ => ?_⟩
  obtain ⟨j, rfl⟩ := hDm
  have hj := Nat.le_of_mul_le_mul_left hm (by omega)
  obtain ⟨hQ0lt, hbig⟩ := cheb_numerics (p := p) (r := (r : ℕ)) hp.out.two_le r.pos hℓ1 hj
  have hj1 : 0 < j := by omega
  have hm0 : 2 * ellF k' E 0 * j ≠ 0 := by positivity
  have hq : Fintype.card k' ^ (2 * ellF k' E 0 * j) = (p ^ ((r : ℕ) * (ellF k' E 0 * j))) ^ 2 := by
    rw [hcard, ← pow_mul, ← pow_mul]; congr 1; ring
  have hℓm : finrank k' (Places.constField k' E) ∣ 2 * ellF k' E 0 * j := by
    rw [← RR.ellF_zero]; exact Dvd.intro (2 * j) (by ring)
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * ellF k' E 0 * j * (finrank k'[X] (Places.Rfin k' E)).factorial := ⟨_, rfl⟩
  haveI : NeZero M := ⟨by rw [hM]; exact mul_ne_zero hm0 (Nat.factorial_ne_zero _)⟩
  have hL : 2 * ellF k' E 0 * j * (finrank k'[X] (Places.Rfin k' E)).factorial ∣
      finrank k' (FiniteField.Extension k' p M) := by rw [FiniteField.finrank_extension, hM]
  obtain ⟨g, hg, hgγ⟩ := exists_ext_geo k' he hLU ι hγ
  obtain ⟨y, hy⟩ := exists_twisted_pt (FiniteField.Extension k' p M) p ((r : ℕ) * (ellF k' E 0 * j)) _
    (2 * ellF k' E 0 * j) hm0 rfl hq hℓm hL P0 hP0 hQ0lt hbig g hg
  haveI : IsScalarTower k' k'[X] L := isScalarTower_of_towers k' k'[X] (RatFunc k') L
  haveI : FunctionField k' L := ‹FiniteDimensional (RatFunc k') L›
  refine ⟨FiniteField.Extension k' p M, inferInstance, inferInstance, inferInstance,
    y.toRingHom.comp (finMap k' ι).toRingHom, fun b => ?_⟩
  have h1 : finMap k' ι (resPt k'[X] (RatFunc k') hLU γ • b) = g • finMap k' ι b :=
    Subtype.ext (hgγ (b : L)).symm
  show y (finMap k' ι (resPt k'[X] (RatFunc k') hLU γ • b)) = y (finMap k' ι b) ^ _
  rw [h1, hy]

/-- **Chebotarev at a finite level** (points with values in a finite field). -/
theorem cheb_level_fin {p : ℕ} [hp : Fact p.Prime] (k' : Type) [Field k'] [Fintype k'] [CharP k' p] {e : ℕ}
    (he : 0 < e) {L : IntermediateField (RatFunc k') (AlgebraicClosure (RatFunc k'))}
    [FiniteDimensional (RatFunc k') L] [IsGalois (RatFunc k') L] (hLU : L ≤ maxUnram k'[X] (RatFunc k')) :
    ∃ m0 D : ℕ, 0 < D ∧ ∀ m : ℕ, m0 ≤ m → D ∣ m → ∀ γ ∈ pi1geo k'[X] (RatFunc k') (p ^ e),
      ∃ (Lf : Type) (_ : Field Lf) (_ : Algebra k' Lf) (_ : Finite Lf) (y : integralClosure k'[X] L →+* Lf),
        ∀ b, y (resPt k'[X] (RatFunc k') hLU γ • b) = y b ^ Fintype.card k' ^ m := by
  classical
  haveI : FunctionField k' L := ‹FiniteDimensional (RatFunc k') L›
  haveI : IsScalarTower k' k'[X] L := isScalarTower_of_towers k' k'[X] (RatFunc k') L
  obtain ⟨n, P0, hP0⟩ := exists_galE_place k' L
  exact cheb_of_place k' he hLU (closureEmb k' L n) P0 hP0

end

end RamanujanPetersson.SpaceFillA


end

-- ===== S4.Def_RP_SpaceFill_A_ChebP =====
section

/-!
# S4-SpaceFill-A, file ChebP: from finite-field points to Frobenius elements of `π₁(A¹)`

* `exists_hom_of_finite`: a finite field of characteristic `p` embeds in an algebraically closed field of
  characteristic `p`;
* `exists_isFrobPt_of_level`: a point `w₀ : O_L → Ω` of an unramified finite Galois level `L` with finite image and
  `w₀ ∘ γ = Fr ∘ w₀` gives a point `u` of the base, fixed by `Fr`, and a Frobenius element `F ∈ π₁` at `u` with
  `F|_L = γ|_L` (extend `w₀` to the pro-chart, take any Frobenius element there, and use that the Galois action on
  the points of an unramified cover is free).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial Module

namespace RamanujanPetersson.SpaceFillA

noncomputable section

open GalCover CurveCoh Lefschetz

/-- A finite field of characteristic `p` embeds in every algebraically closed field of characteristic `p`. -/
theorem exists_hom_of_finite (p : ℕ) [Fact p.Prime] (κ Ω : Type) [Field κ] [Finite κ] [CharP κ p] [Field Ω]
    [IsAlgClosed Ω] [CharP Ω p] : Nonempty (κ →+* Ω) := by
  letI : Algebra (ZMod p) κ := ZMod.algebra κ p
  letI : Algebra (ZMod p) Ω := ZMod.algebra Ω p
  haveI : Module.Finite (ZMod p) κ := Module.Finite.of_finite
  haveI : Algebra.IsAlgebraic (ZMod p) κ := Algebra.IsAlgebraic.of_finite (ZMod p) κ
  exact ⟨(IsAlgClosed.lift : κ →ₐ[ZMod p] Ω).toRingHom⟩

end

end RamanujanPetersson.SpaceFillA


end

-- ===== S4.Def_RP_SpaceFill_A_Jordan =====
section

/-!
# S4-SpaceFill-A, file Jordan: a group is not a union of conjugates of a proper subgroup

* `exists_conj_rep`: if every `t` is conjugate into `H`, then every `t` is `c.out * h * c.out⁻¹` for some
  `c : T ⧸ H` and `h ∈ H`;
* **`jordan_core`**: in a finite group `T`, if every element is conjugate into `H` then `H = ⊤`. This is the
  count `|T| - 1 ≤ [T : H] (|H| - 1)`;
* **`jordan_cover`**: the relative form used for Lemma 6. With `H ≤ T` and `H_f` normalising `H` and `T`:
  if every `t ∈ T` is conjugate into `H` by an element of `T · H_f`, then `H = T`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

theorem exists_conj_rep {T : Type} [Group T] (H : Subgroup T) (hc : ∀ t : T, ∃ s : T, s * t * s⁻¹ ∈ H)
    (t : T) : ∃ c : T ⧸ H, ∃ h ∈ H, t = c.out * h * c.out⁻¹ := by
  obtain ⟨s, hs⟩ := hc t
  obtain ⟨h0, hh0⟩ := QuotientGroup.mk_out_eq_mul H s⁻¹
  refine ⟨(QuotientGroup.mk s⁻¹ : T ⧸ H), (h0 : T)⁻¹ * (s * t * s⁻¹) * h0,
    H.mul_mem (H.mul_mem (H.inv_mem h0.2) hs) h0.2, ?_⟩
  rw [hh0]
  group

/-- **Jordan**: a finite group is not the union of the conjugates of a proper subgroup. -/
theorem jordan_core {T : Type} [Group T] [Finite T] (H : Subgroup T)
    (hc : ∀ t : T, ∃ s : T, s * t * s⁻¹ ∈ H) : H = ⊤ := by
  classical
  have : Fintype T := Fintype.ofFinite T
  have : Fintype (T ⧸ H) := Fintype.ofFinite _
  have : Fintype H := Fintype.ofFinite _
  have hsub : Finset.univ.erase (1 : T) ⊆ (Finset.univ ×ˢ Finset.univ.erase (1 : H)).image
      (fun x : (T ⧸ H) × H => x.1.out * (x.2 : T) * x.1.out⁻¹) := by
    intro t ht
    obtain ⟨c, h, hh, rfl⟩ := exists_conj_rep H hc t
    refine Finset.mem_image.2 ⟨(c, ⟨h, hh⟩),
      Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩⟩, rfl⟩
    intro h1
    have h1' : h = 1 := congrArg Subtype.val h1
    apply (Finset.mem_erase.1 ht).1
    rw [h1', mul_one, mul_inv_cancel]
  have h2 := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_product,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ] at h2
  have hL : Fintype.card T = Fintype.card (T ⧸ H) * Fintype.card H := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup H
  have hpos : 0 < Fintype.card H := Fintype.card_pos
  have hposQ : 0 < Fintype.card (T ⧸ H) := Fintype.card_pos
  have hms := Nat.mul_sub_one (Fintype.card (T ⧸ H)) (Fintype.card H)
  rw [hL, hms] at h2
  have hma : Fintype.card (T ⧸ H) ≤ Fintype.card (T ⧸ H) * Fintype.card H :=
    Nat.le_mul_of_pos_right _ hpos
  have hidx : Fintype.card (T ⧸ H) = 1 := by omega
  rw [← Subgroup.index_eq_one, Subgroup.index, Nat.card_eq_fintype_card, hidx]

/-- **Relative Jordan lemma** (Lemma 6 form). -/
theorem jordan_cover {G : Type} [Group G] [Finite G] (T H Hf : Subgroup G) (hHT : H ≤ T)
    (hHn : ∀ h ∈ Hf, ∀ x ∈ H, h⁻¹ * x * h ∈ H) (hTn : ∀ h ∈ Hf, ∀ x ∈ T, h⁻¹ * x * h ∈ T)
    (hcov : ∀ t ∈ T, ∃ τ ∈ T, ∃ h ∈ Hf, τ * h * t * (τ * h)⁻¹ ∈ H) : H = T := by
  have hc : ∀ t : T, ∃ s : T, s * t * s⁻¹ ∈ H.subgroupOf T := by
    intro t
    obtain ⟨τ, hτ, h, hh, hx⟩ := hcov t t.2
    refine ⟨⟨h⁻¹ * τ * h, hTn h hh τ hτ⟩, ?_⟩
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
    show h⁻¹ * τ * h * (t : G) * (h⁻¹ * τ * h)⁻¹ ∈ H
    have heq : h⁻¹ * τ * h * (t : G) * (h⁻¹ * τ * h)⁻¹ = h⁻¹ * (τ * h * t * (τ * h)⁻¹) * h := by group
    rw [heq]
    exact hHn h hh _ hx
  exact le_antisymm hHT (Subgroup.subgroupOf_eq_top.1 (jordan_core (H.subgroupOf T) hc))

end RamanujanPetersson.SpaceFillA

end


end

-- ===== S4.Def_RP_SpaceFill_A_Norm =====
section

/-!
# S4-SpaceFill-A, file Norm: `H ≤ T`, and `H_f` normalises `H` and `T`

For a pull point `w` (B3) and `ρ : π₁(A) → G_f`:
* `map_iStar_geo_le`: `ρ i_*(π₁^geo(B)) ≤ ρ(π₁^geo(A))` (B3 `iStar_mem_pi1geo`);
* `inv_conj_mem_geoB`, `inv_conj_mem_geoA`: `ρ i_*(π₁(B))` normalises `ρ i_*(π₁^geo(B))` and
  `ρ(π₁^geo(A))` (`pi1geo_normal`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open RamanujanPetersson GalCover CurveCoh EtArithB3

section Norm

variable {A K B L : Type} [CommRing A] [Field K] [Algebra A K] [CommRing B] [Field L] [Algebra B L]
  [Algebra A B] [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A]
  (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w)

  -- from Def_RP_EtArith_B3_Frob.lean

theorem inv_conj_mem_geoB (q : ℕ) {Gf : Type} [Group Gf] (ρ : Pi1 A K →* Gf) :
    ∀ h ∈ (ρ.comp (iStar w hw)).range, ∀ x ∈ (pi1geo B L q).map (ρ.comp (iStar w hw)),
      h⁻¹ * x * h ∈ (pi1geo B L q).map (ρ.comp (iStar w hw)) := by
  rintro _ ⟨σ, rfl⟩ _ ⟨g, hg, rfl⟩
  refine ⟨σ⁻¹ * g * σ, ?_, by simp only [map_mul, map_inv]⟩
  have h := (inferInstance : (pi1geo B L q).Normal).conj_mem g hg σ⁻¹
  -- `pi1geo_normal` from Def_RP_CurveCoh_Curve.lean
  rwa [inv_inv] at h

theorem inv_conj_mem_geoA (q : ℕ) {Gf : Type} [Group Gf] (ρ : Pi1 A K →* Gf) :
    ∀ h ∈ (ρ.comp (iStar w hw)).range, ∀ x ∈ (pi1geo A K q).map ρ,
      h⁻¹ * x * h ∈ (pi1geo A K q).map ρ := by
  rintro _ ⟨σ, rfl⟩ _ ⟨g, hg, rfl⟩
  refine ⟨(iStar w hw σ)⁻¹ * g * iStar w hw σ, ?_, by simp only [map_mul, map_inv, MonoidHom.comp_apply]⟩
  have h := (inferInstance : (pi1geo A K q).Normal).conj_mem g hg (iStar w hw σ)⁻¹
  rwa [inv_inv] at h

end Norm

end RamanujanPetersson.SpaceFillA

end


end


