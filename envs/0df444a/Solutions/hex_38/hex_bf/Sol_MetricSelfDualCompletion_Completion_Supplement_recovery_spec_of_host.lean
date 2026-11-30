-- Prove2me | solution 1 for MetricSelfDualCompletion.Completion.Supplement.recovery_spec_of_host
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:29:19.645278+00:00
-- url     : https://prove2.me/submissions/db33a780-fbc2-4245-9411-14c83a15b0d5

import Mathlib
import Definitions.hex_97.hex_81.Def_MetricSelfDualCompletion_Completion_Supplement_Recovery
set_option autoImplicit false
namespace MetricSelfDualCompletion.Completion.Supplement
namespace RSProof
open QAlgorithms
theorem dual_finrank_add {n : ℕ} (C : Code n) :
    Module.finrank (ZMod 2) C + Module.finrank (ZMod 2) (codeDual C) = n := by
  let B : LinearMap.BilinForm (ZMod 2) (V n) := dotProductBilin (ZMod 2) (ZMod 2)
  have hnd : B.Nondegenerate := by
    classical
    constructor
    · intro x hx
      funext i
      have h := hx (Pi.single i 1)
      change x ⬝ᵥ Pi.single i 1 = 0 at h
      simpa using h
    · intro y hy
      funext i
      have h := hy (Pi.single i 1)
      change Pi.single i 1 ⬝ᵥ y = 0 at h
      simpa using h
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) C
  rw [hnd.ker_eq_bot, inf_bot_eq] at h
  have he : codeDual C = B.orthogonal C := rfl
  rw [he]
  convert h using 1 <;> simp [Module.finrank_pi]
theorem dual_dual {n : ℕ} (C : Code n) : codeDual (codeDual C) = C := by
  let B : LinearMap.BilinForm (ZMod 2) (V n) := dotProductBilin (ZMod 2) (ZMod 2)
  have hnd : B.Nondegenerate := by
    classical
    constructor
    · intro x hx
      funext i
      have h := hx (Pi.single i 1)
      change x ⬝ᵥ Pi.single i 1 = 0 at h
      simpa using h
    · intro y hy
      funext i
      have h := hy (Pi.single i 1)
      change Pi.single i 1 ⬝ᵥ y = 0 at h
      simpa using h
  have hr : B.IsRefl := by
    intro x y h
    change y ⬝ᵥ x = 0
    change x ⬝ᵥ y = 0 at h
    rwa [dotProduct_comm]
  have he : ∀ D : Code n, codeDual D = B.orthogonal D := fun _ => rfl
  rw [he, he]
  exact LinearMap.BilinForm.orthogonal_orthogonal hnd hr C
theorem dual_sup {n : ℕ} (C D : Code n) : codeDual (C ⊔ D) = codeDual C ⊓ codeDual D := by
  ext y
  constructor
  · intro h
    exact ⟨fun c hc => h c (Submodule.mem_sup_left hc), fun d hd => h d (Submodule.mem_sup_right hd)⟩
  · rintro ⟨hC, hD⟩ x hx
    obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp hx
    rw [add_dotProduct, hC c hc, hD d hd, zero_add]
theorem dual_inf {n : ℕ} (C D : Code n) : codeDual (C ⊓ D) = codeDual C ⊔ codeDual D := by
  have h := dual_sup (codeDual C) (codeDual D)
  rw [dual_dual, dual_dual] at h
  calc codeDual (C ⊓ D) = codeDual (codeDual (codeDual C ⊔ codeDual D)) := congrArg codeDual h.symm
    _ = codeDual C ⊔ codeDual D := dual_dual _
theorem finrank_map_injective {m n : ℕ} (C : Code m) (f : V m →ₗ[ZMod 2] V n)
    (hf : Function.Injective f) :
    Module.finrank (ZMod 2) (C.map f) = Module.finrank (ZMod 2) C := by
  let g := f.domRestrict C
  have hg : Function.Injective g := fun x y h => Subtype.ext (hf h)
  have he := (LinearEquiv.ofInjective g hg).finrank_eq
  change Module.finrank (ZMod 2) C = Module.finrank (ZMod 2) (LinearMap.range (f.domRestrict C)) at he
  rw [LinearMap.range_domRestrict] at he
  exact he.symm
theorem binary_add_self {n : ℕ} (x : V n) : x + x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (x i)
theorem wt_le {n : ℕ} (x : V n) : hammingNorm x ≤ n := by
  have h : hammingNorm x ≤ Fintype.card (Fin n) := hammingNorm_le_card_fintype
  simpa using h
theorem minDistCode_le_weight {n : ℕ} (C : Code n) {x : V n} (hx : x ∈ C) (h0 : x ≠ 0) :
    minDistCode C ≤ (hammingNorm x : ℕ∞) := by
  unfold minDistCode
  exact iInf_le_of_le x (iInf_le_of_le hx (iInf_le _ h0))
theorem minDistCode_attained {n : ℕ} (C : Code n) (hC : C ≠ ⊥) :
    ∃ x ∈ C, x ≠ 0 ∧ (hammingNorm x : ℕ∞) = minDistCode C := by
  classical
  obtain ⟨x, hx, hx0⟩ := C.ne_bot_iff.mp hC
  obtain ⟨a, ha, hamin⟩ := Set.exists_min_image {x | x ∈ C ∧ x ≠ 0}
    (fun x => hammingNorm x) (Set.toFinite _) ⟨x, hx, hx0⟩
  refine ⟨a, ha.1, ha.2, le_antisymm ?_ (minDistCode_le_weight C ha.1 ha.2)⟩
  unfold minDistCode
  refine le_iInf fun b => le_iInf fun hb => le_iInf fun hb0 => ?_
  exact_mod_cast hamin b ⟨hb, hb0⟩
theorem distToCode_le_weight {n : ℕ} (C : Code n) (y : V n) {c : V n} (hc : c ∈ C) :
    distToCode y C ≤ hammingNorm (y + c) :=
  csInf_le (OrderBot.bddBelow _) ⟨c, hc, rfl⟩
theorem distToCode_witness {n : ℕ} (C : Code n) (y : V n) :
    ∃ c ∈ C, hammingNorm (y + c) = distToCode y C := by
  have hne : ((fun c => hammingNorm (y + c)) '' (C : Set (V n))).Nonempty :=
    ⟨hammingNorm (y + 0), 0, C.zero_mem, rfl⟩
  exact csInf_mem hne
theorem coord_overlap (x y : ZMod 2) :
    ((if x + y ≠ 0 then 1 else 0) + 2 * if x ≠ 0 ∧ y ≠ 0 then 1 else 0 : ℕ) =
      (if x ≠ 0 then 1 else 0) + if y ≠ 0 then 1 else 0 := by
  fin_cases x <;> fin_cases y <;> decide
theorem coord_cast (x y : ZMod 2) :
    (((if x ≠ 0 ∧ y ≠ 0 then 1 else 0 : ℕ)) : ZMod 2) = x * y := by
  fin_cases x <;> fin_cases y <;> decide
theorem wt_add_overlap {n : ℕ} (a b : V n) :
    hammingNorm (a + b) + 2 * (Finset.univ.filter fun i => a i ≠ 0 ∧ b i ≠ 0).card =
      hammingNorm a + hammingNorm b := by
  classical
  unfold hammingNorm
  simp only [Finset.card_filter]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => coord_overlap (a i) (b i)
theorem overlap_cast {n : ℕ} (a b : V n) :
    (((Finset.univ.filter fun i => a i ≠ 0 ∧ b i ≠ 0).card : ℕ) : ZMod 2) = a ⬝ᵥ b := by
  classical
  simp only [Finset.card_filter, dotProduct]
  push_cast [← coord_cast]
  rfl
theorem four_dvd_add {n : ℕ} (a b : V n) (ha : 4 ∣ hammingNorm a) (hb : 4 ∣ hammingNorm b)
    (hab : a ⬝ᵥ b = 0) : 4 ∣ hammingNorm (a + b) := by
  have h1 := wt_add_overlap a b
  have h2 := overlap_cast a b
  rw [hab, ZMod.natCast_eq_zero_iff] at h2
  omega
section Main
variable {m N : ℕ} {s H : ℕ} {M : Code N} {τ : V m →ₗ[ZMod 2] V N} {C : Code m}
theorem prot (hA : HostAssumptions s H M τ) {u : V N} (hu : u ∈ M) (hu0 : u ≠ 0) (x : V m) :
    H < hammingNorm (u + τ x) := hA.2.2.2.2.2.2.2.2 u hu hu0 x
theorem wt_tau (hA : HostAssumptions s H M τ) (x : V m) : hammingNorm (τ x) = s * hammingNorm x :=
  hA.2.2.2.2.2.2.2.1 x
theorem wt_tau_le (hA : HostAssumptions s H M τ) (x : V m) : s * hammingNorm x ≤ H := by
  have h1 := wt_le x
  have h2 : s * m ≤ H := hA.2.2.2.1
  have h3 : s * hammingNorm x ≤ s * m := Nat.mul_le_mul_left s h1
  omega
theorem M_tau_zero (hA : HostAssumptions s H M τ) {x : V m} (hx : τ x ∈ M) : τ x = 0 := by
  by_contra h0
  have := prot hA hx h0 x
  rw [binary_add_self] at this
  simp at this
theorem M_inf_range (hA : HostAssumptions s H M τ) {v : V N} (hvM : v ∈ M)
    (hv : v ∈ LinearMap.range τ) : v = 0 := by
  obtain ⟨x, rfl⟩ := hv
  exact M_tau_zero hA hvM
theorem K_le_M : generalK M τ C ≤ M := inf_le_left
theorem K_le_A : generalK M τ C ≤ generalA M τ C := le_sup_left
theorem Ctau_le_A : C.map τ ≤ generalA M τ C := le_sup_right
theorem tau_mem_A_of {x : V m} (hx : x ∈ C) : τ x ∈ generalA M τ C :=
  Ctau_le_A ⟨x, hx, rfl⟩
theorem A_decomp {p : V N} (hp : p ∈ generalA M τ C) :
    ∃ u ∈ generalK M τ C, ∃ c ∈ C, p = u + τ c := by
  obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp hp
  obtain ⟨c, hc, rfl⟩ := hv
  exact ⟨u, hu, c, hc, he.symm⟩
theorem tau_mem_A_iff (hA : HostAssumptions s H M τ) (x : V m) :
    τ x ∈ generalA M τ C ↔ x ∈ C := by
  constructor
  · intro h
    obtain ⟨u, hu, c, hc, he⟩ := A_decomp h
    have hu' : u = τ (x + c) := by
      rw [map_add, he, add_assoc, binary_add_self, add_zero]
    have hu0 : u = 0 := by
      have := M_tau_zero hA (x := x + c) (hu' ▸ hu.1)
      rw [hu', this]
    rw [hu0] at hu'
    have hinj : Function.Injective τ := hA.2.2.2.2.2.1
    have : x + c = 0 := hinj (by rw [← hu', map_zero])
    have hxc : x = c := by
      have h2 := congrArg (· + c) this
      simpa [add_assoc, binary_add_self] using h2
    rw [hxc]; exact hc
  · intro h; exact tau_mem_A_of h
theorem K_selfOrth (hA : HostAssumptions s H M τ) : IsSelfOrthogonal (generalK M τ C) := by
  intro y hy x hx
  have hM : IsSelfDual M := hA.2.2.2.2.1
  have hyM : y ∈ codeDual M := by rw [hM]; exact hy.1
  exact hyM x hx.1
theorem range_selfOrth (hA : HostAssumptions s H M τ) {a b : V N} (ha : a ∈ LinearMap.range τ)
    (hb : b ∈ LinearMap.range τ) : a ⬝ᵥ b = 0 :=
  hA.2.2.2.2.2.2.1 hb a ha
theorem A_selfOrth (hA : HostAssumptions s H M τ) : IsSelfOrthogonal (generalA M τ C) := by
  intro y hy x hx
  obtain ⟨ky, hky, cy, hcy, rfl⟩ := A_decomp hy
  obtain ⟨kx, hkx, cx, hcx, rfl⟩ := A_decomp hx
  have hkk := K_selfOrth hA hky kx hkx
  have huu := range_selfOrth hA (LinearMap.mem_range_self τ cx) (LinearMap.mem_range_self τ cy)
  have hku : kx ⬝ᵥ τ cy = 0 := by
    rw [dotProduct_comm]; exact hkx.2 _ ⟨cy, hcy, rfl⟩
  have huk : τ cx ⬝ᵥ ky = 0 := hky.2 _ ⟨cx, hcx, rfl⟩
  change (kx + τ cx) ⬝ᵥ (ky + τ cy) = 0
  rw [add_dotProduct, dotProduct_add, dotProduct_add, hkk, hku, huk, huu]
  simp
theorem M_inf_Ctau (hA : HostAssumptions s H M τ) : M ⊓ C.map τ = ⊥ := by
  apply le_antisymm _ bot_le
  rintro v ⟨hvM, x, hx, rfl⟩
  rw [M_tau_zero hA hvM]
  exact (⊥ : Code N).zero_mem
theorem dims (hA : HostAssumptions s H M τ) :
    2 * Module.finrank (ZMod 2) (generalK M τ C) + 2 * Module.finrank (ZMod 2) C = N := by
  have hM : IsSelfDual M := hA.2.2.2.2.1
  have hinj : Function.Injective τ := hA.2.2.2.2.2.1
  have hm : 2 * Module.finrank (ZMod 2) M = N := by
    have h : Module.finrank (ZMod 2) M + Module.finrank (ZMod 2) M = N := by
      have h := dual_finrank_add M
      rwa [hM] at h
    omega
  have hu := finrank_map_injective C τ hinj
  have hs := Submodule.finrank_sup_add_finrank_inf_eq M (C.map τ)
  rw [M_inf_Ctau hA] at hs
  simp only [finrank_bot, add_zero, hu] at hs
  have hdual : codeDual (generalK M τ C) = M ⊔ C.map τ := by
    unfold generalK; rw [dual_inf, hM, dual_dual]
  have hk := dual_finrank_add (generalK M τ C)
  rw [hdual, hs] at hk
  omega
theorem A_selfDual (hA : HostAssumptions s H M τ) : IsSelfDual (generalA M τ C) := by
  have hd := dims (C := C) hA
  have hinj : Function.Injective τ := hA.2.2.2.2.2.1
  have hu := finrank_map_injective C τ hinj
  have hi : generalK M τ C ⊓ C.map τ = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    have hv' : v ∈ M ⊓ C.map τ := ⟨hv.1.1, hv.2⟩
    rwa [M_inf_Ctau hA] at hv'
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (generalK M τ C) (C.map τ)
  rw [hi] at hs
  simp only [finrank_bot, add_zero, hu] at hs
  have ha : 2 * Module.finrank (ZMod 2) (generalA M τ C) = N := by
    unfold generalA; omega
  have hdual := dual_finrank_add (generalA M τ C)
  have he : Module.finrank (ZMod 2) (generalA M τ C) =
      Module.finrank (ZMod 2) (codeDual (generalA M τ C)) := by omega
  exact (Submodule.eq_of_le_of_finrank_eq (A_selfOrth hA) he).symm
theorem dist_clause (hA : HostAssumptions s H M τ) (z : V m) :
    distToCode (τ z) (generalA M τ C) = s * distToCode z C := by
  apply le_antisymm
  · obtain ⟨c, hc, hcmin⟩ := distToCode_witness C z
    have ht := distToCode_le_weight (generalA M τ C) (τ z) (tau_mem_A_of hc)
    rw [← map_add, wt_tau hA, hcmin] at ht
    exact ht
  · obtain ⟨a, ha, hamin⟩ := distToCode_witness (generalA M τ C) (τ z)
    obtain ⟨u, hu, c, hc, rfl⟩ := A_decomp ha
    have hrepr : τ z + (u + τ c) = u + τ (z + c) := by rw [map_add]; abel
    rw [hrepr] at hamin
    have hy := distToCode_le_weight C z C.zero_mem
    simp only [add_zero] at hy
    have hz := wt_tau_le hA z
    have hy2 : s * distToCode z C ≤ s * hammingNorm z := Nat.mul_le_mul_left s hy
    by_cases hu0 : u = 0
    · rw [hu0, zero_add, wt_tau hA] at hamin
      have ht := distToCode_le_weight C z hc
      have := Nat.mul_le_mul_left s ht
      omega
    · have hgt := prot hA hu.1 hu0 (z + c)
      omega
theorem ball_clause (hA : HostAssumptions s H M τ) (y : V m) (r : ℕ) (hr : r ≤ H) :
    {p : V N | p + τ y ∈ generalA M τ C ∧ hammingNorm p ≤ r} =
      τ '' {x : V m | x + y ∈ C ∧ hammingNorm x ≤ r / s} := by
  have hs : 0 < s := hA.2.1
  ext p
  constructor
  · rintro ⟨hp, hwp⟩
    obtain ⟨u, hu, c, hc, he⟩ := A_decomp hp
    have hrepr : p = u + τ (c + y) := by
      have := congrArg (· + τ y) he
      simp only [add_assoc, binary_add_self, add_zero] at this
      rw [this, map_add]
    have hu0 : u = 0 := by
      by_contra hn
      have := prot hA hu.1 hn (c + y)
      rw [← hrepr] at this; omega
    rw [hu0, zero_add] at hrepr
    refine ⟨c + y, ⟨?_, ?_⟩, hrepr.symm⟩
    · rw [add_assoc, binary_add_self, add_zero]; exact hc
    · rw [Nat.le_div_iff_mul_le hs, mul_comm, ← wt_tau hA, ← hrepr]; exact hwp
  · rintro ⟨x, ⟨hx, hwx⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← map_add]; exact tau_mem_A_of hx
    · rw [wt_tau hA]
      rw [Nat.le_div_iff_mul_le hs] at hwx
      rw [mul_comm]; exact hwx
theorem minDist_clause (hA : HostAssumptions s H M τ) (hC : C ≠ ⊥) :
    minDistCode (generalA M τ C) = (s : ℕ∞) * minDistCode C := by
  obtain ⟨a, ha, ha0, hamin⟩ := minDistCode_attained C hC
  have hinj : Function.Injective τ := hA.2.2.2.2.2.1
  rw [← hamin]
  apply le_antisymm
  · have hta0 : τ a ≠ 0 := fun h => ha0 (hinj (by rw [h, map_zero]))
    have := minDistCode_le_weight (generalA M τ C) (tau_mem_A_of ha) hta0
    rw [wt_tau hA] at this
    exact_mod_cast this
  · unfold minDistCode
    refine le_iInf fun v => le_iInf fun hv => le_iInf fun hv0 => ?_
    obtain ⟨u, hu, c, hc, rfl⟩ := A_decomp hv
    by_cases hu0 : u = 0
    · subst hu0
      rw [zero_add] at hv0 ⊢
      have hc0 : c ≠ 0 := fun h => hv0 (by rw [h, map_zero])
      have h1 := minDistCode_le_weight C hc hc0
      rw [← hamin] at h1
      have h2 : hammingNorm a ≤ hammingNorm c := by exact_mod_cast h1
      rw [wt_tau hA]
      have := Nat.mul_le_mul_left s h2
      exact_mod_cast this
    · have hgt := prot hA hu.1 hu0 c
      have h3 := wt_tau_le hA a
      have : s * hammingNorm a ≤ hammingNorm (u + τ c) := by omega
      exact_mod_cast this
theorem bot_clause (hA : HostAssumptions s H M τ) (hC : C = ⊥) :
    (H : ℕ∞) < minDistCode (generalA M τ C) := by
  have h : ((H + 1 : ℕ) : ℕ∞) ≤ minDistCode (generalA M τ C) := by
    unfold minDistCode
    refine le_iInf fun v => le_iInf fun hv => le_iInf fun hv0 => ?_
    obtain ⟨u, hu, c, hc, rfl⟩ := A_decomp hv
    rw [hC] at hc
    have hc0 : c = 0 := (Submodule.mem_bot _).mp hc
    subst hc0
    have hu0 : u ≠ 0 := by intro h; apply hv0; rw [h, map_zero, add_zero]
    have := prot hA hu.1 hu0 0
    exact_mod_cast this
  have : (H : ℕ∞) < ((H + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self H
  exact lt_of_lt_of_le this h
theorem D_eq : recoveryDomain M τ C = generalK M τ C ⊔ LinearMap.range τ := by
  unfold recoveryDomain generalA
  rw [sup_assoc]
  congr 1
  apply sup_eq_right.mpr
  rintro v ⟨x, _, rfl⟩
  exact LinearMap.mem_range_self τ x
theorem K_disj (hA : HostAssumptions s H M τ) : Disjoint (generalK M τ C) (LinearMap.range τ) := by
  rw [Submodule.disjoint_def]
  intro v hv hw
  exact M_inf_range hA hv.1 hw
theorem D_decomp {p : V N} (hp : p ∈ recoveryDomain M τ C) :
    ∃ u ∈ generalK M τ C, ∃ x, p = u + τ x := by
  rw [D_eq] at hp
  obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp hp
  obtain ⟨x, rfl⟩ := hv
  exact ⟨u, hu, x, he.symm⟩
theorem unique_clause (hA : HostAssumptions s H M τ) (p : V N) (hp : p ∈ recoveryDomain M τ C) :
    ∃! q : generalK M τ C × V m, p = q.1.val + τ q.2 := by
  obtain ⟨u, hu, x, rfl⟩ := D_decomp hp
  refine ⟨(⟨u, hu⟩, x), rfl, ?_⟩
  rintro ⟨⟨u', hu'⟩, x'⟩ he
  simp only at he
  have h1 : u - u' = τ (x' - x) := by
    rw [map_sub, sub_eq_sub_iff_add_eq_add, he, add_comm]
  have hK : u - u' ∈ generalK M τ C := (generalK M τ C).sub_mem hu hu'
  have h0 : u - u' = 0 := M_inf_range hA hK.1 (h1 ▸ LinearMap.mem_range_self τ _)
  have huu : u' = u := (sub_eq_zero.mp h0).symm
  have hinj : Function.Injective τ := hA.2.2.2.2.2.1
  have hxx : x' - x = 0 := hinj (by rw [← h1, h0, map_zero])
  have : x' = x := sub_eq_zero.mp hxx
  subst huu; subst this; rfl
theorem rho_eval (ρ : V N →ₗ[ZMod 2] V m) (hK : ∀ u ∈ generalK M τ C, ρ u = 0)
    (hτ : ∀ x, ρ (τ x) = x) {u : V N} (hu : u ∈ generalK M τ C) (x : V m) : ρ (u + τ x) = x := by
  rw [map_add, hK u hu, hτ, zero_add]
theorem tau_mem_D (x : V m) : τ x ∈ recoveryDomain M τ C :=
  Submodule.mem_sup_right (LinearMap.mem_range_self τ x)
theorem iso_clause (hA : HostAssumptions s H M τ) (ρ : V N →ₗ[ZMod 2] V m)
    (hK : ∀ u ∈ generalK M τ C, ρ u = 0) (hτ : ∀ x, ρ (τ x) = x) :
    ∃ e : (V m ⧸ C) ≃ₗ[ZMod 2] (recoveryDomain M τ C ⧸ quotientKernel M τ C),
      (∀ x (p : recoveryDomain M τ C), p.val = τ x →
        e (Submodule.Quotient.mk x) = Submodule.Quotient.mk p) ∧
      (∀ p : recoveryDomain M τ C, e.symm (Submodule.Quotient.mk p) =
        Submodule.Quotient.mk (ρ p)) := by
  let ψ : V m →ₗ[ZMod 2] recoveryDomain M τ C := τ.codRestrict _ (fun x => tau_mem_D x)
  let φ : V m →ₗ[ZMod 2] (recoveryDomain M τ C ⧸ quotientKernel M τ C) :=
    (quotientKernel M τ C).mkQ ∘ₗ ψ
  have hφ : ∀ x, φ x = Submodule.Quotient.mk (ψ x) := fun _ => rfl
  have hQ : ∀ p : recoveryDomain M τ C, p ∈ quotientKernel M τ C ↔ p.val ∈ generalA M τ C :=
    fun _ => Iff.rfl
  have hker : LinearMap.ker φ = C := by
    ext x
    rw [LinearMap.mem_ker, hφ, Submodule.Quotient.mk_eq_zero, hQ]
    exact tau_mem_A_iff hA x
  have hmkeq : ∀ (p : recoveryDomain M τ C) (x : V m), p.val - τ x ∈ generalA M τ C →
      φ x = Submodule.Quotient.mk p := by
    intro p x h
    rw [hφ, eq_comm, Submodule.Quotient.eq, hQ]
    exact h
  have hdec : ∀ p : recoveryDomain M τ C, p.val - τ (ρ p) ∈ generalA M τ C := by
    intro p
    obtain ⟨u, hu, x, hpx⟩ := D_decomp p.2
    rw [hpx, rho_eval ρ hK hτ hu, add_sub_cancel_right]
    exact K_le_A hu
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨ρ p, hmkeq p _ (hdec p)⟩
  let e := (Submodule.quotEquivOfEq C (LinearMap.ker φ) hker.symm).trans
    (φ.quotKerEquivOfSurjective hsurj)
  have he : ∀ x, e (Submodule.Quotient.mk x) = φ x := fun x => rfl
  refine ⟨e, ?_, ?_⟩
  · intro x p hp
    rw [he]
    apply hmkeq
    rw [hp, sub_self]; exact (generalA M τ C).zero_mem
  · intro p
    rw [LinearEquiv.symm_apply_eq, he]
    exact (hmkeq p _ (hdec p)).symm
theorem typeII_clause (hA : HostAssumptions s H M τ) (hM : DoublyEven M)
    (hW : DoublyEven (LinearMap.range τ)) : TypeII (generalA M τ C) := by
  refine ⟨A_selfDual hA, ?_⟩
  intro v hv
  obtain ⟨u, hu, c, hc, rfl⟩ := A_decomp hv
  apply four_dvd_add u (τ c) (hM u hu.1) (hW _ (LinearMap.mem_range_self τ c))
  rw [dotProduct_comm]
  exact hu.2 _ ⟨c, hc, rfl⟩
theorem typeI_clause (hA : HostAssumptions s H M τ)
    (h : ∃ u ∈ M ⊓ codeDual (LinearMap.range τ), hammingNorm u % 4 = 2) :
    TypeI (generalA M τ C) := by
  refine ⟨A_selfDual hA, ?_⟩
  intro hD
  obtain ⟨u, ⟨huM, huW⟩, hu2⟩ := h
  have huK : u ∈ generalK M τ C := ⟨huM, fun c hc => by
    obtain ⟨x, _, rfl⟩ := hc
    exact huW _ (LinearMap.mem_range_self τ x)⟩
  have := hD u (K_le_A huK)
  omega
theorem recovery_spec_main (hA : HostAssumptions s H M τ) (ρ : V N →ₗ[ZMod 2] V m)
    (hK : ∀ u ∈ generalK M τ C, ρ u = 0) (hτ : ∀ x, ρ (τ x) = x) :
    RecoverySpec s H M τ C ρ := by
  unfold RecoverySpec
  intro K A D
  refine ⟨A_selfDual hA, iso_clause hA ρ hK hτ, ?_, fun y r hr => ball_clause hA y r hr,
    fun hC => minDist_clause hA hC, fun hC => bot_clause hA hC, D_eq, K_disj hA,
    fun p hp => unique_clause hA p hp, fun u x => rho_eval ρ hK hτ u.2 x, hτ, ?_, ?_,
    fun h1 h2 => typeII_clause hA h1 h2, fun h => typeI_clause hA h⟩
  · intro x y
    rw [← map_add]
    exact dist_clause hA (x + y)
  · intro p hp
    obtain ⟨u, hu, x, rfl⟩ := D_decomp hp
    rw [rho_eval ρ hK hτ hu]
    rw [(generalA M τ C).add_mem_iff_right (K_le_A hu)]
    exact tau_mem_A_iff hA x
  · intro p hp
    obtain ⟨u, hu, x, rfl⟩ := D_decomp hp
    rw [rho_eval ρ hK hτ hu]
    refine ⟨?_, ?_⟩
    · rw [add_assoc, binary_add_self, add_zero]; exact K_le_A hu
    · by_cases hu0 : u = 0
      · rw [hu0, zero_add, wt_tau hA]
      · have := prot hA hu.1 hu0 x
        have := wt_tau_le hA x
        omega
end Main
end RSProof
end MetricSelfDualCompletion.Completion.Supplement
open MetricSelfDualCompletion.Completion.Supplement QAlgorithms in
theorem solution {m N : ℕ} (s H : ℕ) (M : Code N) (τ : V m →ₗ[ZMod 2] V N)
    (C : Code m) (ρ : V N →ₗ[ZMod 2] V m)
    (hA : HostAssumptions s H M τ)
    (hK : ∀ u ∈ generalK M τ C, ρ u = 0) (hτ : ∀ x, ρ (τ x) = x) :
    RecoverySpec s H M τ C ρ :=
  MetricSelfDualCompletion.Completion.Supplement.RSProof.recovery_spec_main hA ρ hK hτ
