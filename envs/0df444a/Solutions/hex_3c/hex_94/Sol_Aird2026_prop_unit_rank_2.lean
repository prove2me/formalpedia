-- Prove2me | solution 2 for Aird2026.prop_unit_rank
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T19:20:32.24602+00:00
-- url     : https://prove2.me/submissions/6a2c21c4-b431-435c-a39b-578e3465e3b2

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
set_option autoImplicit false
namespace Aird2026

theorem ur_grank_le {G : Type*} [Group G] (S : Finset G)
    (h : Subgroup.closure (S : Set G) = ⊤) : grank G ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, h⟩

theorem ur_grank_spec (G : Type*) [Group G] [Finite G] :
    ∃ S : Finset G, S.card = grank G ∧ Subgroup.closure (S : Set G) = ⊤ := by
  classical
  haveI := Fintype.ofFinite G
  have : {k : ℕ | ∃ S : Finset G, S.card = k ∧ Subgroup.closure (S : Set G) = ⊤}.Nonempty :=
    ⟨_, Finset.univ, rfl, by rw [Finset.coe_univ, Subgroup.closure_univ]⟩
  exact Nat.sInf_mem this

theorem ur_zpow_two {Q : Type*} [CommGroup Q] (a : Q) (ha : a * a = 1) (n : ℤ) :
    a ^ n = 1 ∨ a ^ n = a := by
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · left
    rw [zpow_mul]
    have : a ^ (2:ℤ) = 1 := by rw [zpow_two]; exact ha
    rw [this, one_zpow]
  · right
    rw [zpow_add, zpow_mul]
    have : a ^ (2:ℤ) = 1 := by rw [zpow_two]; exact ha
    rw [this, one_zpow, one_mul, zpow_one]

theorem ur_closure_bound {Q : Type*} [CommGroup Q] [DecidableEq Q] (hQ : ∀ x : Q, x * x = 1)
    (T : Finset Q) : ∃ F : Finset Q, F.card ≤ 2 ^ T.card ∧
      ∀ x ∈ Subgroup.closure (T : Set Q), x ∈ F := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨{1}, by simp, ?_⟩
    intro x hx
    simp only [Finset.coe_empty, Subgroup.closure_empty, Subgroup.mem_bot] at hx
    simp [hx]
  | insert a T haT ih =>
    obtain ⟨F, hF, hFx⟩ := ih
    refine ⟨F ∪ F.image (fun y : Q => a * y), ?_, ?_⟩
    · calc (F ∪ F.image (fun y : Q => a * y)).card ≤ F.card + (F.image (fun y : Q => a * y)).card :=
            Finset.card_union_le _ _
        _ ≤ F.card + F.card := Nat.add_le_add_left (Finset.card_image_le (s := F) (f := fun y : Q => a * y)) _
        _ ≤ 2 ^ T.card + 2 ^ T.card := by gcongr
        _ = 2 ^ (insert a T).card := by rw [Finset.card_insert_of_notMem haT]; ring
    · intro x hx
      rw [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union, Subgroup.mem_sup] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := hx
      rw [← Subgroup.zpowers_eq_closure] at hy
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      have hz' := hFx z hz
      rcases ur_zpow_two a (hQ a) n with h | h
      · rw [h, one_mul]; exact Finset.mem_union_left _ hz'
      · rw [h]; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, hz', rfl⟩)

theorem ur_card_le_of_gen {Q : Type*} [CommGroup Q] [Fintype Q] (hQ : ∀ x : Q, x * x = 1)
    (T : Finset Q) (hT : Subgroup.closure (T : Set Q) = ⊤) : Fintype.card Q ≤ 2 ^ T.card := by
  classical
  obtain ⟨F, hF, hFx⟩ := ur_closure_bound hQ T
  calc Fintype.card Q = (Finset.univ : Finset Q).card := Finset.card_univ.symm
    _ ≤ F.card := Finset.card_le_card (fun x _ => hFx x (by rw [hT]; trivial))
    _ ≤ _ := hF

theorem ur_sq_card {G : Type*} [CommGroup G] [Finite G] (S : Finset G)
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    Nat.card {x : G // x * x = 1} ≤ 2 ^ S.card := by
  classical
  haveI := Fintype.ofFinite G
  let f : G →* G := powMonoidHom 2
  have hker : Nat.card f.ker = Nat.card {x : G // x * x = 1} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight ?_)
    intro x
    simp [f, MonoidHom.mem_ker, pow_two]
  have h1 : Nat.card G = Nat.card (G ⧸ f.range) * Nat.card f.range := by
    rw [← Subgroup.index_eq_card]; exact (Subgroup.index_mul_card f.range).symm
  have h2 : Nat.card G = Nat.card f.ker * Nat.card f.range := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, mul_comm]
  have hpos : 0 < Nat.card f.range := Nat.card_pos
  have h3 : Nat.card (G ⧸ f.range) = Nat.card f.ker := by
    have := h1.symm.trans h2
    exact Nat.eq_of_mul_eq_mul_right hpos this
  rw [← hker, ← h3, Nat.card_eq_fintype_card]
  have hQ : ∀ x : G ⧸ f.range, x * x = 1 := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H g =>
      rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
      exact ⟨g, by simp [f, pow_two]⟩
  have hgen : Subgroup.closure ((S.image (QuotientGroup.mk' f.range) : Finset _) : Set (G ⧸ f.range)) = ⊤ := by
    rw [Finset.coe_image, ← MonoidHom.map_closure, hS, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)
  exact (ur_card_le_of_gen hQ _ hgen).trans (Nat.pow_le_pow_right (by norm_num) Finset.card_image_le)

theorem ur_grank_equiv_le {G H : Type*} [Group G] [Group H] [Finite G] (e : G ≃* H) :
    grank H ≤ grank G := by
  classical
  obtain ⟨S, hS, hc⟩ := ur_grank_spec G
  refine hS ▸ (ur_grank_le (S.image e) ?_).trans Finset.card_image_le
  rw [Finset.coe_image]
  have := MonoidHom.map_closure e.toMonoidHom (S : Set G)
  rw [hc, Subgroup.map_top_of_surjective _ e.surjective] at this
  exact this.symm

theorem ur_grank_equiv {G H : Type*} [Group G] [Group H] [Finite G] (e : G ≃* H) :
    grank G = grank H := by
  haveI : Finite H := Finite.of_equiv G e.toEquiv
  exact le_antisymm (ur_grank_equiv_le e.symm) (ur_grank_equiv_le e)

theorem ur_pi_grank_le {ι : Type*} [Fintype ι] [DecidableEq ι] (H : ι → Type*)
    [∀ i, CommGroup (H i)] (T : ∀ i, Finset (H i))
    (hT : ∀ i, Subgroup.closure (T i : Set (H i)) = ⊤) :
    grank (∀ i, H i) ≤ ∑ i, (T i).card := by
  classical
  let S : Finset (∀ i, H i) := Finset.univ.biUnion (fun i => (T i).image (Pi.mulSingle i))
  have hS : Subgroup.closure (S : Set (∀ i, H i)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [← Finset.univ_prod_mulSingle x]
    refine Subgroup.prod_mem _ (fun i _ => ?_)
    have h1 : Pi.mulSingle i (x i) ∈ Subgroup.map (MonoidHom.mulSingle H i)
        (Subgroup.closure (T i : Set (H i))) := by
      rw [hT i]; exact ⟨x i, trivial, rfl⟩
    rw [MonoidHom.map_closure] at h1
    refine Subgroup.closure_mono ?_ h1
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hy
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion,
      Finset.coe_image, Set.mem_image, S]
    exact ⟨i, z, hz, rfl⟩
  refine (ur_grank_le S hS).trans ?_
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun i _ => Finset.card_image_le))

theorem ur_pi_sq_card {ι : Type*} [Fintype ι] (H : ι → Type*) [∀ i, CommGroup (H i)]
    [∀ i, Finite (H i)] :
    Nat.card {x : ∀ i, H i // x * x = 1} = ∏ i, Nat.card {x : H i // x * x = 1} := by
  classical
  haveI : ∀ i, Fintype (H i) := fun i => Fintype.ofFinite _
  have e : {x : ∀ i, H i // x * x = 1} ≃ ∀ i, {x : H i // x * x = 1} :=
    (Equiv.subtypeEquivRight (fun x => by
      rw [funext_iff]; simp [Pi.mul_apply])).trans (Equiv.subtypePiEquivPi)
  rw [Nat.card_congr e, Nat.card_pi]

theorem ur_lower {G : Type*} [CommGroup G] [Finite G] {k : ℕ}
    (h : 2 ^ k ≤ Nat.card {x : G // x * x = 1}) : k ≤ grank G := by
  obtain ⟨S, hS, hc⟩ := ur_grank_spec G
  have := h.trans (ur_sq_card S hc)
  rw [hS] at this
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this

theorem ur_sq_two (n : ℕ) (hn : 3 ≤ n) : 2 ≤ Nat.card {x : (ZMod n)ˣ // x * x = 1} := by
  haveI : NeZero n := ⟨by omega⟩
  haveI : Fact (2 < n) := ⟨by omega⟩
  have hne : (-1 : (ZMod n)ˣ) ≠ 1 := by
    intro h
    have := congrArg (fun u : (ZMod n)ˣ => (u : ZMod n)) h
    simp at this
    exact ZMod.neg_one_ne_one this
  let f : Bool → {x : (ZMod n)ˣ // x * x = 1} := fun b =>
    if b then ⟨1, by simp⟩ else ⟨-1, by simp⟩
  have hf : Function.Injective f := by
    intro a b h
    cases a <;> cases b <;> simp [f] at h ⊢
    · exact hne h
    · exact hne h.symm
  have := Nat.card_le_card_of_injective f hf
  simpa using this

theorem ur_nat_eq (N x y : ℕ) (hx : x < N) (hy : y < N) (h : (x : ZMod N) = (y : ZMod N)) :
    x = y := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h

theorem ur_sq_four (s : ℕ) : 4 ≤ Nat.card {x : (ZMod (4 * (s + 2)))ˣ // x * x = 1} := by
  haveI : NeZero (4 * (s + 2)) := ⟨by omega⟩
  let v : Fin 4 → ℕ := ![1, 2 * s + 3, 2 * s + 5, 4 * s + 7]
  let q : Fin 4 → ℕ := ![0, s + 1, s + 3, 4 * s + 6]
  have hv : ∀ i, v i < 4 * (s + 2) := by
    intro i; fin_cases i <;> simp [v] <;> omega
  have hkey : ∀ i, v i * v i = 1 + (4 * (s + 2)) * q i := by
    intro i; fin_cases i <;> simp [v, q] <;> ring
  have hsq : ∀ i, ((v i : ℕ) : ZMod (4 * (s + 2))) * (v i : ℕ) = 1 := by
    intro i
    have h0 : ((4 * (s + 2) : ℕ) : ZMod (4 * (s + 2))) = 0 := ZMod.natCast_self _
    calc ((v i : ℕ) : ZMod (4 * (s + 2))) * (v i : ℕ) = ((v i * v i : ℕ) : ZMod (4 * (s + 2))) := by
          push_cast; rfl
      _ = ((1 + (4 * (s + 2)) * q i : ℕ) : ZMod (4 * (s + 2))) := by rw [hkey i]
      _ = 1 := by rw [Nat.cast_add, Nat.cast_mul, h0]; simp
  let f : Fin 4 → {x : (ZMod (4 * (s + 2)))ˣ // x * x = 1} := fun i =>
    ⟨Units.mkOfMulEqOne _ _ (hsq i), by
      apply Units.ext; simpa using hsq i⟩
  have hf : Function.Injective f := by
    intro i j h
    have h1 : ((v i : ℕ) : ZMod (4 * (s + 2))) = (v j : ℕ) := by
      have := congrArg (fun u : {x : (ZMod (4 * (s + 2)))ˣ // x * x = 1} => ((u.1 : (ZMod (4 * (s + 2)))ˣ) : ZMod (4 * (s + 2)))) h
      simpa [f] using this
    have h2 := ur_nat_eq _ _ _ (hv i) (hv j) h1
    fin_cases i <;> fin_cases j <;> simp [v] at h2 ⊢ <;> omega
  simpa using Nat.card_le_card_of_injective f hf

theorem ur_gen_cyclic (H : Type*) [Group H] [IsCyclic H] :
    ∃ T : Finset H, T.card ≤ 1 ∧ Subgroup.closure (T : Set H) = ⊤ := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  refine ⟨{g}, by simp, ?_⟩
  rw [Finset.coe_singleton, ← Subgroup.zpowers_eq_closure, eq_top_iff]
  intro x _; exact hg x

theorem ur_gen_two (n : ℕ) (h : n = 2) :
    ∃ T : Finset (ZMod n)ˣ, T.card ≤ 0 ∧ Subgroup.closure (T : Set (ZMod n)ˣ) = ⊤ := by
  subst h
  refine ⟨∅, by simp, ?_⟩
  have : Subsingleton (ZMod 2)ˣ := by infer_instance
  exact Subsingleton.elim _ _

theorem ur_gen_pow (b : ℕ) :
    ∃ T : Finset (ZMod (2 ^ (b + 3)))ˣ, T.card ≤ 2 ∧
      Subgroup.closure (T : Set (ZMod (2 ^ (b + 3)))ˣ) = ⊤ := by
  classical
  haveI : NeZero (2 ^ (b + 3)) := ⟨by positivity⟩
  have hcop : Nat.Coprime 5 (2 ^ (b + 3)) := Nat.Coprime.pow_right _ (by norm_num)
  let v5 : (ZMod (2 ^ (b + 3)))ˣ := ZMod.unitOfCoprime 5 hcop
  have hv5 : (v5 : ZMod (2 ^ (b + 3))) = 5 := by simp [v5]
  have hord : orderOf v5 = 2 ^ (b + 1) := by
    rw [← orderOf_units, hv5]; exact ZMod.orderOf_five (b + 1)
  have hcard : Nat.card (ZMod (2 ^ (b + 3)))ˣ = 2 * 2 ^ (b + 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow Nat.prime_two (by omega)]
    simp [pow_succ]; ring
  have h4 : 4 ∣ 2 ^ (b + 3) := by
    have : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [this]; exact pow_dvd_pow 2 (by omega)
  let φ : (ZMod (2 ^ (b + 3)))ˣ →* (ZMod 4)ˣ := Units.map (ZMod.castHom h4 (ZMod 4)).toMonoidHom
  have hφ5 : φ v5 = 1 := by
    apply Units.ext
    simp only [φ, Units.coe_map, Units.val_one]
    show (ZMod.castHom h4 (ZMod 4)) (v5 : ZMod (2 ^ (b + 3))) = 1
    rw [hv5, map_ofNat]; decide
  have hφm : φ (-1) ≠ 1 := by
    intro h
    have := congrArg (fun u : (ZMod 4)ˣ => (u : ZMod 4)) h
    simp [φ] at this
    revert this; decide
  let Z := Subgroup.zpowers v5
  have hZφ : Z ≤ φ.ker := by
    rw [Subgroup.zpowers_le]; exact hφ5
  have hnm : (-1 : (ZMod (2 ^ (b + 3)))ˣ) ∉ Z := fun hm => hφm (hZφ hm)
  refine ⟨{-1, v5}, Finset.card_le_two, ?_⟩
  set K := Subgroup.closure ((({-1, v5} : Finset (ZMod (2 ^ (b + 3)))ˣ)) : Set (ZMod (2 ^ (b + 3)))ˣ) with hK
  have hZK : Z ≤ K := by
    rw [Subgroup.zpowers_le]; apply Subgroup.subset_closure; simp
  have hmK : (-1 : (ZMod (2 ^ (b + 3)))ˣ) ∈ K := by
    apply Subgroup.subset_closure; simp
  have hZc : Nat.card Z = 2 ^ (b + 1) := by rw [Nat.card_zpowers, hord]
  have hd1 : Nat.card Z ∣ Nat.card K := Subgroup.card_dvd_of_le hZK
  have hd2 : Nat.card K ∣ Nat.card (ZMod (2 ^ (b + 3)))ˣ := Subgroup.card_subgroup_dvd_card K
  obtain ⟨c, hc⟩ := hd1
  rw [hcard, hc, hZc] at hd2
  have hpos : 0 < 2 ^ (b + 1) := by positivity
  have hc2 : c ∣ 2 := Nat.dvd_of_mul_dvd_mul_left hpos (by rwa [mul_comm 2] at hd2)
  have : c = 1 ∨ c = 2 := (Nat.dvd_prime Nat.prime_two).mp hc2
  rcases this with rfl | rfl
  · exfalso
    have hZK' : Z = K := Subgroup.eq_of_le_of_card_ge hZK (by rw [hc, hZc]; simp)
    exact hnm (hZK' ▸ hmK)
  · exact (Subgroup.card_eq_iff_eq_top K).mp (by rw [hc, hZc, hcard]; ring)


/-- number of generators needed in the `p`-primary coordinate `(ZMod (p^v))ˣ`. -/
def ur_c (p v : ℕ) : ℕ := if p = 2 then (if v = 1 then 0 else if v = 2 then 1 else 2) else 1

theorem ur_sq_four' (N s : ℕ) (h : N = 4 * (s + 2)) :
    4 ≤ Nat.card {x : (ZMod N)ˣ // x * x = 1} := by
  subst h; exact ur_sq_four s

theorem ur_coord (p v : ℕ) (hp : p.Prime) (hv : 1 ≤ v) :
    (∃ T : Finset (ZMod (p ^ v))ˣ, T.card ≤ ur_c p v ∧
      Subgroup.closure (T : Set (ZMod (p ^ v))ˣ) = ⊤) ∧
    2 ^ ur_c p v ≤ Nat.card {x : (ZMod (p ^ v))ˣ // x * x = 1} := by
  by_cases hp2 : p = 2
  · subst hp2
    haveI : NeZero (2 ^ v) := ⟨by positivity⟩
    by_cases h1 : v = 1
    · subst h1
      have hc : ur_c 2 1 = 0 := by simp [ur_c]
      rw [hc]
      refine ⟨ur_gen_two (2 ^ 1) (by norm_num), ?_⟩
      rw [pow_zero]
      exact Nat.card_pos_iff.mpr ⟨⟨⟨1, by simp⟩⟩, inferInstance⟩
    by_cases h2 : v = 2
    · subst h2
      have hc : ur_c 2 2 = 1 := by simp [ur_c]
      rw [hc]
      refine ⟨?_, ?_⟩
      · haveI : IsCyclic (ZMod (2 ^ 2))ˣ := (ZMod.isCyclic_units_two_pow_iff 2).mpr le_rfl
        exact ur_gen_cyclic (ZMod (2 ^ 2))ˣ
      · rw [pow_one]; exact ur_sq_two (2 ^ 2) (by norm_num)
    · obtain ⟨b, rfl⟩ : ∃ b, v = b + 3 := ⟨v - 3, by omega⟩
      have hc : ur_c 2 (b + 3) = 2 := by
        simp [ur_c, show b + 3 ≠ 1 by omega, show b + 3 ≠ 2 by omega]
      rw [hc]
      refine ⟨ur_gen_pow b, ?_⟩
      have hb : 2 ^ (b + 3) = 4 * ((2 * 2 ^ b - 2) + 2) := by
        have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
        have e : (2 * 2 ^ b - 2) + 2 = 2 * 2 ^ b := by omega
        rw [e]; ring
      exact ur_sq_four' _ _ hb
  · haveI : NeZero (p ^ v) := ⟨(pow_pos hp.pos v).ne'⟩
    have hp3 : 3 ≤ p := by
      have := hp.two_le; omega
    have hc : ur_c p v = 1 := by simp [ur_c, hp2]
    rw [hc]
    refine ⟨?_, ?_⟩
    · haveI : IsCyclic (ZMod (p ^ v))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 v
      exact ur_gen_cyclic (ZMod (p ^ v))ˣ
    · have : 3 ≤ p ^ v := le_trans hp3 (Nat.le_self_pow (by omega) p)
      rw [pow_one]; exact ur_sq_two (p ^ v) this


theorem ur_rank_sum (m : ℕ) (hm : 2 ≤ m) :
    grank (ZMod m)ˣ = ∑ p ∈ m.primeFactors, ur_c p (m.factorization p) := by
  classical
  haveI : NeZero m := ⟨by omega⟩
  let ι := {p // p ∈ m.primeFactors}
  let a : ι → ℕ := fun i => i.1 ^ m.factorization i.1
  have hprod : ∏ i, a i = m := by
    rw [Finset.univ_eq_attach, Finset.prod_attach m.primeFactors (fun p => p ^ m.factorization p)]
    have h := Nat.prod_factorization_pow_eq_self (n := m) (by omega)
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact h
  have hcop : Pairwise (Function.onFun Nat.Coprime a) := by
    intro i j hij
    have hp := Nat.prime_of_mem_primeFactors i.2
    have hq := Nat.prime_of_mem_primeFactors j.2
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).mpr (fun h => hij (Subtype.ext h)))
  let e : (ZMod m)ˣ ≃* ∀ i : ι, (ZMod (a i))ˣ :=
    (Units.mapEquiv (ZMod.ringEquivCongr hprod.symm).toMulEquiv).trans
      ((Units.mapEquiv (ZMod.prodEquivPi a hcop).toMulEquiv).trans MulEquiv.piUnits)
  have hcoord : ∀ i : ι, (∃ T : Finset (ZMod (a i))ˣ, T.card ≤ ur_c i.1 (m.factorization i.1) ∧
      Subgroup.closure (T : Set (ZMod (a i))ˣ) = ⊤) ∧
      2 ^ ur_c i.1 (m.factorization i.1) ≤ Nat.card {x : (ZMod (a i))ˣ // x * x = 1} := by
    intro i
    have hp := Nat.prime_of_mem_primeFactors i.2
    have hv : 1 ≤ m.factorization i.1 := by
      have := Nat.dvd_of_mem_primeFactors i.2
      exact (hp.dvd_iff_one_le_factorization (by omega)).mp this
    exact ur_coord i.1 _ hp hv
  haveI : ∀ i : ι, NeZero (a i) := fun i =>
    ⟨(pow_pos (Nat.prime_of_mem_primeFactors i.2).pos _).ne'⟩
  rw [ur_grank_equiv e]
  have hsum : ∑ p ∈ m.primeFactors, ur_c p (m.factorization p) =
      ∑ i : ι, ur_c i.1 (m.factorization i.1) := by
    rw [Finset.univ_eq_attach]
    exact (Finset.sum_attach m.primeFactors (fun p => ur_c p (m.factorization p))).symm
  rw [hsum]
  apply le_antisymm
  · choose T hT using fun i => (hcoord i).1
    refine (ur_pi_grank_le (fun i : ι => (ZMod (a i))ˣ) T (fun i => (hT i).2)).trans ?_
    exact Finset.sum_le_sum (fun i _ => (hT i).1)
  · apply ur_lower
    rw [ur_pi_sq_card, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' (fun i _ => (hcoord i).2)


theorem ur_sum_eval (m : ℕ) (hm : 2 ≤ m) :
    ∑ p ∈ m.primeFactors, ur_c p (m.factorization p) =
      if 2 ∈ m.primeFactors then (m.primeFactors.card - 1) + ur_c 2 (m.factorization 2)
      else m.primeFactors.card := by
  split_ifs with h2
  · rw [← Finset.add_sum_erase _ _ h2, add_comm]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => 1)]
    · simp [Finset.card_erase_of_mem h2]
    · intro p hp
      have : p ≠ 2 := Finset.ne_of_mem_erase hp
      simp [ur_c, this]
  · rw [Finset.sum_congr rfl (g := fun _ => 1)]
    · simp
    · intro p hp
      have : p ≠ 2 := fun h => h2 (h ▸ hp)
      simp [ur_c, this]

theorem main (m : ℕ) (hm : 2 ≤ m) :
    unitRank m = if 8 ∣ m then omega m + 1
      else if ¬ 2 ∣ m ∨ (4 ∣ m ∧ ¬ 8 ∣ m) then omega m else omega m - 1 := by
  have h0 : m ≠ 0 := by omega
  unfold unitRank
  rw [ur_rank_sum m hm, ur_sum_eval m hm]
  have hmem : 2 ∈ m.primeFactors ↔ 2 ∣ m := by
    simp [Nat.mem_primeFactors, Nat.prime_two, h0]
  have hd : ∀ k : ℕ, 2 ^ k ∣ m ↔ k ≤ m.factorization 2 := fun k =>
    Nat.prime_two.pow_dvd_iff_le_factorization h0
  have h4 : 4 ∣ m ↔ 2 ≤ m.factorization 2 := by simpa using hd 2
  have h8 : 8 ∣ m ↔ 3 ≤ m.factorization 2 := by simpa using hd 3
  have h2' : 2 ∣ m ↔ 1 ≤ m.factorization 2 := by simpa using hd 1
  have hω : omega m = m.primeFactors.card := rfl
  rw [hω]
  by_cases h2 : 2 ∣ m
  · have hP : 2 ∈ m.primeFactors := hmem.mpr h2
    have hpos : 0 < m.primeFactors.card := Finset.card_pos.mpr ⟨2, hP⟩
    have hv := h2'.mp h2
    rw [if_pos hP]
    by_cases h8' : 8 ∣ m
    · have := h8.mp h8'
      have hc : ur_c 2 (m.factorization 2) = 2 := by
        simp [ur_c, show m.factorization 2 ≠ 1 by omega, show m.factorization 2 ≠ 2 by omega]
      rw [if_pos h8', hc]; omega
    · by_cases h4' : 4 ∣ m
      · have := h4.mp h4'
        have h3 : m.factorization 2 = 2 := by
          have := mt h8.mpr h8'; omega
        have hc : ur_c 2 (m.factorization 2) = 1 := by simp [ur_c, h3]
        rw [if_neg h8', if_pos (Or.inr ⟨h4', h8'⟩), hc]; omega
      · have h3 : m.factorization 2 = 1 := by
          have := mt h4.mpr h4'; omega
        have hc : ur_c 2 (m.factorization 2) = 0 := by simp [ur_c, h3]
        rw [if_neg h8', if_neg (by tauto), hc]; omega
  · have hP : 2 ∉ m.primeFactors := fun h => h2 (hmem.mp h)
    have h8' : ¬ 8 ∣ m := fun h => h2 (dvd_trans (by norm_num) h)
    rw [if_neg hP, if_neg h8', if_pos (Or.inl h2)]

end Aird2026

theorem solution (m : ℕ) (hm : 2 ≤ m) :
    Aird2026.unitRank m = if 8 ∣ m then Aird2026.omega m + 1
      else if ¬ 2 ∣ m ∨ (4 ∣ m ∧ ¬ 8 ∣ m) then Aird2026.omega m else Aird2026.omega m - 1 :=
  Aird2026.main m hm
