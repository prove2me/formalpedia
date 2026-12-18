-- Prove2me | solution 1 for RandQLDPCGV.proposition_4_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:22:33.298985+00:00
-- url     : https://prove2.me/submissions/f6946234-9cae-447a-8e94-4c0fce9b4390

import Mathlib
import Definitions.hex_80.hex_5d.Def_RandQLDPCGV_Concat
import Theorems.hex_29.hex_99.Thm_RandQLDPCGV_lemma_4_3

open RandQLDPCGV
namespace P25

variable {p : ℕ}

lemma symp_apply {ι : Type*} [Fintype ι] (v w : QV p ι) :
    symp v w = ∑ i, ((v i).1 * (w i).2 - (v i).2 * (w i).1) := rfl

lemma symp_antisymm {ι : Type*} [Fintype ι] (v w : QV p ι) : symp v w = - symp w v := by
  rw [symp_apply, symp_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma symp_single {ι : Type*} [Fintype ι] [DecidableEq ι] (v : QV p ι) (i : ι)
    (x : ZMod p × ZMod p) : symp v (Pi.single i x) = (v i).1 * x.2 - (v i).2 * x.1 := by
  rw [symp_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

lemma symp_nondeg {ι : Type*} [Fintype ι] :
    (symp : LinearMap.BilinForm (ZMod p) (QV p ι)).Nondegenerate := by
  classical
  have left : ∀ v : QV p ι, (∀ w, symp v w = 0) → v = 0 := by
    intro v hv
    funext i
    have h1 := hv (Pi.single i (0, 1))
    have h2 := hv (Pi.single i (1, 0))
    rw [symp_single] at h1 h2
    simp only [mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h1 h2
    ext
    · simpa using h1
    · simpa using h2
  refine ⟨left, fun w hw => left w fun v => ?_⟩
  rw [symp_antisymm, hw v, neg_zero]

lemma finrank_QV [Fact p.Prime] {ι : Type*} [Fintype ι] :
    Module.finrank (ZMod p) (QV p ι) = 2 * Fintype.card ι := by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_prod]
  ring

lemma finrank_sympPerp [Fact p.Prime] {ι : Type*} [Fintype ι] (L : Submodule (ZMod p) (QV p ι)) :
    Module.finrank (ZMod p) (sympPerp L) = 2 * Fintype.card ι - Module.finrank (ZMod p) L := by
  have := LinearMap.BilinForm.finrank_orthogonal (symp_nondeg (p := p) (ι := ι)) L
  rw [finrank_QV] at this
  exact this

lemma symp_blocks {κ ν : Type*} [Fintype κ] [Fintype ν] (w z : QV p (κ × ν)) :
    symp w z = ∑ i, symp (block w i) (block z i) := by
  rw [symp_apply, Fintype.sum_prod_type]
  rfl

lemma mem_sympPerp {ι : Type*} [Fintype ι] (L : Submodule (ZMod p) (QV p ι)) (v : QV p ι) :
    v ∈ sympPerp L ↔ ∀ u ∈ L, symp u v = 0 := Iff.rfl

lemma mem_innerSum {κ ν : Type*} [Fintype κ] [Fintype ν] (L : κ → Submodule (ZMod p) (QV p ν))
    (v : QV p (κ × ν)) : v ∈ innerSum L ↔ ∀ i, block v i ∈ L i := by
  simp only [innerSum, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

lemma block_Phi {κ μ ν : Type*} [Fintype κ] [Fintype μ] [Fintype ν]
    (φ : κ → (QV p μ →ₗ[ZMod p] QV p ν)) (u : QV p (κ × μ)) (i : κ) :
    block (PhiMap φ u) i = φ i (block u i) := by
  funext t
  simp [PhiMap, block, blockMap]
  rfl

lemma block_add {κ μ : Type*} (v w : QV p (κ × μ)) (i : κ) :
    block (v + w) i = block v i + block w i := rfl

lemma wt_blocks {κ ν : Type*} [Fintype κ] [Fintype ν] (v : QV p (κ × ν)) :
    wt v = ∑ i, wt (block v i) := by
  classical
  unfold wt
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_filter]
  rfl

lemma cosetWt_le {ι : Type*} [Fintype ι] (M : Submodule (ZMod p) (QV p ι)) (v : QV p ι)
    (a : M) : cosetWt wt M v ≤ wt (v + (a : QV p ι)) :=
  ciInf_le (OrderBot.bddBelow _) a

lemma cosetWt_mem {ι : Type*} [Fintype ι] (M : Submodule (ZMod p) (QV p ι)) (v : QV p ι) :
    ∃ a : M, cosetWt wt M v = wt (v + (a : QV p ι)) := by
  obtain ⟨a, ha⟩ := Nat.sInf_mem (Set.range_nonempty (fun a : M => wt (v + (a : QV p ι))))
  exact ⟨a, ha.symm⟩

section Concat

variable {n m ninn : ℕ} (Lout : Submodule (ZMod p) (QV p (Fin n × Fin m)))
  (L : Fin n → Submodule (ZMod p) (QV p (Fin ninn)))
  (φ : Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin ninn)))

lemma symp_pair (hφ : ∀ i, IsInnerEncoding (L i) (φ i)) (a b : QV p (Fin n × Fin ninn))
    (ha : a ∈ innerSum L) (hb : b ∈ innerSum L) (u u' : QV p (Fin n × Fin m)) :
    symp (a + PhiMap φ u) (b + PhiMap φ u') = symp u u' := by
  rw [symp_blocks, symp_blocks]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [block_add, block_add, block_Phi, block_Phi]
  have hai := (mem_innerSum L a).mp ha i
  have hbi := (mem_innerSum L b).mp hb i
  have h1 : symp (block a i) (block b i) = 0 :=
    (mem_sympPerp _ _).mp ((hφ i).1 hbi) _ hai
  have h2 : symp (block a i) (φ i (block u' i)) = 0 :=
    (mem_sympPerp _ _).mp ((hφ i).2.2.2.1 _) _ hai
  have h3 : symp (φ i (block u i)) (block b i) = 0 := by
    rw [symp_antisymm, (mem_sympPerp _ _).mp ((hφ i).2.2.2.1 _) _ hbi, neg_zero]
  simp only [map_add, LinearMap.add_apply]
  rw [h1, h2, h3, (hφ i).2.2.1]
  ring

lemma phi_inner (hφ : ∀ i, IsInnerEncoding (L i) (φ i)) (u : QV p (Fin n × Fin m))
    (hu : PhiMap φ u ∈ innerSum L) : u = 0 := by
  funext iℓ
  obtain ⟨i, ℓ⟩ := iℓ
  have h := (mem_innerSum L _).mp hu i
  rw [block_Phi] at h
  have := (hφ i).2.2.2.2 _ h
  exact congrFun this ℓ

lemma decomp [Fact p.Prime] (hφ : ∀ i, IsInnerEncoding (L i) (φ i)) (v : QV p (Fin n × Fin ninn))
    (hv : v ∈ sympPerp (concat Lout L φ)) :
    ∃ A ∈ innerSum L, ∃ y ∈ sympPerp Lout, v = A + PhiMap φ y := by
  classical
  have hblock : ∀ i, block v i ∈ sympPerp (L i) := by
    intro i
    rw [mem_sympPerp]
    intro l hl
    let e : QV p (Fin n × Fin ninn) := fun jt => if jt.1 = i then l jt.2 else 0
    have he : e ∈ concat Lout L φ := by
      apply Submodule.mem_sup_left
      rw [mem_innerSum]
      intro j
      by_cases hj : j = i
      · subst hj
        convert hl using 1
        funext t
        simp [block, e]
      · convert (L j).zero_mem using 1
        funext t
        simp [block, e, hj]
    have h0 := (mem_sympPerp _ v).mp hv e he
    rw [symp_blocks, Finset.sum_eq_single i] at h0
    · have hbe : block e i = l := by
        funext t
        simp [block, e]
      rw [hbe] at h0
      exact h0
    · intro j _ hj
      have : block e j = 0 := by
        funext t
        simp [block, e, hj]
      rw [this, map_zero, LinearMap.zero_apply]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hdecomp : ∀ i, sympPerp (L i) = L i ⊔ LinearMap.range (φ i) := by
    intro i
    obtain ⟨hiso, hdim, -, himg, hinj⟩ := hφ i
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le hiso (by rintro _ ⟨y, rfl⟩; exact himg y)
    · have hinj' : Function.Injective (φ i) := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro y hy
        exact hinj y (by rw [LinearMap.mem_ker.mp hy]; exact (L i).zero_mem)
      have hdisj : L i ⊓ LinearMap.range (φ i) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro x ⟨hxL, ⟨y, rfl⟩⟩
        rw [hinj y hxL, map_zero]
      have hrange : Module.finrank (ZMod p) (LinearMap.range (φ i)) = 2 * m := by
        rw [LinearMap.finrank_range_of_inj hinj', finrank_QV, Fintype.card_fin]
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (L i) (LinearMap.range (φ i))
      rw [hdisj, finrank_bot, add_zero, hrange] at hsup
      rw [finrank_sympPerp, Fintype.card_fin, hsup]
      simp only [Fintype.card_fin] at hdim
      omega
  have hex : ∀ i, ∃ a ∈ L i, ∃ yi : QV p (Fin m), block v i = a + φ i yi := by
    intro i
    have h := hblock i
    rw [hdecomp i, Submodule.mem_sup] at h
    obtain ⟨a, ha, w, ⟨yi, rfl⟩, hsum⟩ := h
    exact ⟨a, ha, yi, hsum.symm⟩
  choose a ha yv hyv using hex
  set y : QV p (Fin n × Fin m) := fun iℓ => yv iℓ.1 iℓ.2 with hy
  set A : QV p (Fin n × Fin ninn) := fun it => a it.1 it.2 with hA
  have hAin : A ∈ innerSum L := by
    rw [mem_innerSum]
    intro i
    exact ha i
  have hblock_y : ∀ i, block y i = yv i := fun i => rfl
  have hv_eq : v = A + PhiMap φ y := by
    funext it
    obtain ⟨i, t⟩ := it
    have h1 := congrFun (hyv i) t
    have h2 := congrFun (block_Phi φ y i) t
    simp only [block] at h1 h2
    rw [Pi.add_apply, h2, hblock_y i]
    simpa [hA] using h1
  refine ⟨A, hAin, y, ?_, hv_eq⟩
  rw [mem_sympPerp]
  intro u hu
  have hPu : PhiMap φ u ∈ concat Lout L φ :=
    Submodule.mem_sup_right (Submodule.mem_map_of_mem hu)
  have h0 := (mem_sympPerp _ v).mp hv _ hPu
  rw [hv_eq, ← zero_add (PhiMap φ u)] at h0
  rw [symp_pair L φ hφ 0 A (innerSum L).zero_mem hAin u y] at h0
  exact h0

end Concat

end P25

namespace L33

lemma count {p : ℕ} [Fact p.Prime] {n m : ℕ}
    (L : Submodule (ZMod p) (QV p (Fin n × Fin m)))
    (d₀ : ℕ) (hd₀ : 1 ≤ d₀) (hd₀d : (d₀ : ℕ∞) ≤ codeDist wtBlk L) (S : Finset (Fin n)) :
    (countSupp (logicals L) S : ℝ) ≤
      ((p : ℝ) ^ (2 * m)) ^ ((S.card : ℤ) - d₀ + 1) * (countLt (L : Set (QV p (Fin n × Fin m))) d₀ : ℝ) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  -- a symplectic-orthogonal vector of small block weight is a stabilizer
  have hlow : ∀ z ∈ sympPerp L, wtBlk z < d₀ → z ∈ L := by
    intro z hz hw
    by_contra hzL
    have h1 : codeDist wtBlk L ≤ (wtBlk z : ℕ∞) := by
      unfold codeDist
      exact iInf₂_le z ⟨hz, hzL⟩
    have h2 : (d₀ : ℕ∞) ≤ (wtBlk z : ℕ∞) := hd₀d.trans h1
    have h3 : d₀ ≤ wtBlk z := by exact_mod_cast h2
    omega
  set Y : Finset (QV p (Fin n × Fin m)) :=
    Finset.univ.filter fun y => y ∈ logicals L ∧ blockSupp y = S with hYdef
  set Lo : Finset (QV p (Fin n × Fin m)) :=
    Finset.univ.filter fun y => y ∈ L ∧ wtBlk y < d₀ with hLodef
  have hY : countSupp (logicals L) S = Y.card := by
    unfold countSupp
    rw [← Set.ncard_coe_finset]
    congr 1
    ext y
    simp [hYdef]
  have hLo : countLt (L : Set (QV p (Fin n × Fin m))) d₀ = Lo.card := by
    unfold countLt
    rw [← Set.ncard_coe_finset]
    congr 1
    ext y
    simp [hLodef]
  rw [hY, hLo]
  have hzero_out : ∀ y : QV p (Fin n × Fin m), blockSupp y = S → ∀ i ∉ S, block y i = 0 := by
    intro y hy i hi
    by_contra hne
    apply hi
    rw [← hy]
    unfold blockSupp
    simp [hne]
  by_cases hS : S.card < d₀
  · have hYe : Y = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro y hy
      simp only [hYdef, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨⟨hyp, hyL⟩, hys⟩ := hy
      exact hyL (hlow y hyp (by unfold wtBlk; rw [hys]; exact hS))
    rw [hYe, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ ((p : ℝ) ^ (2 * m)) ^ ((S.card : ℤ) - d₀ + 1) := by positivity
    positivity
  push_neg at hS
  obtain ⟨S', hS'S, hS'card⟩ :=
    Finset.exists_subset_card_eq (show S.card - d₀ + 1 ≤ S.card by omega)
  let ρ : QV p (Fin n × Fin m) → (S' × Fin m → ZMod p × ZMod p) := fun y x => y (x.1.1, x.2)
  have hfib : ∀ r ∈ Y.image ρ, (Y.filter fun y => ρ y = r).card ≤ Lo.card := by
    intro r hr
    obtain ⟨y0, hy0, hy0r⟩ := Finset.mem_image.mp hr
    simp only [hYdef, Finset.mem_filter, Finset.mem_univ, true_and] at hy0
    obtain ⟨⟨hy0p, -⟩, hy0s⟩ := hy0
    apply Finset.card_le_card_of_injOn (fun y => y - y0)
    · intro y hy
      simp only [Finset.coe_filter, hYdef, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_setOf_eq] at hy
      obtain ⟨⟨⟨hyp, -⟩, hys⟩, hyr⟩ := hy
      simp only [Finset.coe_filter, hLodef, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      have hzp : y - y0 ∈ sympPerp L := Submodule.sub_mem _ hyp hy0p
      have hsupp : blockSupp (y - y0) ⊆ S \ S' := by
        intro i hi
        unfold blockSupp at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [Finset.mem_sdiff]
        by_contra hcon
        apply hi
        by_cases hiS : i ∈ S
        · have hiS' : i ∈ S' := by
            by_contra h'
            exact hcon ⟨hiS, h'⟩
          funext ℓ
          have := congrFun (hyr.trans hy0r.symm) (⟨i, hiS'⟩, ℓ)
          simp only [ρ] at this
          simp only [block, Pi.sub_apply, this, sub_self, Pi.zero_apply]
        · have h1 := hzero_out y hys i hiS
          have h2 := hzero_out y0 hy0s i hiS
          funext ℓ
          have e1 := congrFun h1 ℓ
          have e2 := congrFun h2 ℓ
          simp only [block, Pi.zero_apply] at e1 e2
          simp only [block, Pi.sub_apply, e1, e2, sub_self, Pi.zero_apply]
      have hw : wtBlk (y - y0) < d₀ := by
        unfold wtBlk
        have h1 := Finset.card_le_card hsupp
        rw [Finset.card_sdiff_of_subset hS'S, hS'card] at h1
        omega
      exact ⟨hlow _ hzp hw, hw⟩
    · intro a _ b _ hab
      simpa using hab
  have hcount := Finset.card_le_mul_card_image Y Lo.card hfib
  have himage : (Y.image ρ).card ≤ (p * p) ^ (S'.card * m) := by
    calc (Y.image ρ).card ≤ Fintype.card (S' × Fin m → ZMod p × ZMod p) := Finset.card_le_univ _
      _ = (p * p) ^ (S'.card * m) := by
          simp [Fintype.card_fun, Fintype.card_prod, ZMod.card]
  have e : ((p : ℝ) ^ (2 * m)) ^ ((S.card : ℤ) - d₀ + 1) = ((p * p : ℕ) : ℝ) ^ (S'.card * m) := by
    have : (S.card : ℤ) - d₀ + 1 = (S'.card : ℤ) := by rw [hS'card]; omega
    rw [this, zpow_natCast]
    push_cast
    rw [← pow_mul, ← pow_two, ← pow_mul]
    ring_nf
  rw [e]
  calc (Y.card : ℝ) ≤ (Lo.card * (Y.image ρ).card : ℕ) := by exact_mod_cast hcount
    _ = (Lo.card : ℝ) * (Y.image ρ).card := by push_cast; ring
    _ ≤ (Lo.card : ℝ) * ((p * p : ℕ) : ℝ) ^ (S'.card * m) := by
        gcongr
        exact_mod_cast himage
    _ = ((p * p : ℕ) : ℝ) ^ (S'.card * m) * Lo.card := by ring

end L33

/-- Proposition 4.4 (arXiv:2610.02648v1, p. 18): under Random Model 2, for every integer `h ≥ 0`,
`Pr[d(L_con) ≤ h] ≤ ∑_{w=d_out}^n A_w (p^{−(n_inn+m)}/(1 − p^{−2n_inn}))^w (p²)^{w n_inn H̃_{p²}(h/(w n_inn))}`
with `A_w = A_w(L_out^{⊥sym} \ L_out)`; and if `L_out` is `η`-degenerate below `d₀ ≤ d`, then
`Pr[d(L_con) ≤ h] ≤ |L_out|^η ∑_{w=d₀}^n C(n,w) (p^{2m})^{w−d₀+1} (⋯)^w (p²)^{w n_inn H̃_{p²}(h/(w n_inn))}`. -/
theorem solution {p : ℕ} [Fact p.Prime] {n m ninn : ℕ} (hm : m ≤ ninn)
    (Lout : Submodule (ZMod p) (QV p (Fin n × Fin m))) (hLout : IsIsotropic Lout) (h : ℕ) :
    unifProb (model2Space p (Fin n) (Fin m) (Fin ninn))
        (fun Ψ => codeDist wt (model2Code Lout Ψ) ≤ (h : ℕ∞)) ≤
      ∑ w ∈ (Finset.range (n + 1)).filter (fun w : ℕ => codeDist wtBlk Lout ≤ (w : ℕ∞)),
        (countWt (logicals Lout) w : ℝ) *
          ((p : ℝ) ^ (-((ninn + m : ℕ) : ℝ)) / (1 - (p : ℝ) ^ (-((2 * ninn : ℕ) : ℝ)))) ^ w *
          ((p : ℝ) ^ 2) ^ (((w * ninn : ℕ) : ℝ) * Htilde (p ^ 2) ((h : ℝ) / ((w * ninn : ℕ) : ℝ))) ∧
    ∀ (d₀ : ℕ) (η : ℝ), IsDegenerateBelow Lout d₀ η →
      unifProb (model2Space p (Fin n) (Fin m) (Fin ninn))
          (fun Ψ => codeDist wt (model2Code Lout Ψ) ≤ (h : ℕ∞)) ≤
        (Nat.card Lout : ℝ) ^ η * ∑ w ∈ Finset.Icc d₀ n,
          (n.choose w : ℝ) * ((p : ℝ) ^ (2 * m)) ^ (w - d₀ + 1) *
          ((p : ℝ) ^ (-((ninn + m : ℕ) : ℝ)) / (1 - (p : ℝ) ^ (-((2 * ninn : ℕ) : ℝ)))) ^ w *
          ((p : ℝ) ^ 2) ^ (((w * ninn : ℕ) : ℝ) * Htilde (p ^ 2) ((h : ℝ) / ((w * ninn : ℕ) : ℝ))) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  set θ : ℝ := (p : ℝ) ^ (-((ninn + m : ℕ) : ℝ)) / (1 - (p : ℝ) ^ (-((2 * ninn : ℕ) : ℝ))) with hθ
  set F : ℕ → ℝ := fun w => θ ^ w * ((p : ℝ) ^ 2) ^ (((w * ninn : ℕ) : ℝ) *
    Htilde (p ^ 2) ((h : ℝ) / ((w * ninn : ℕ) : ℝ))) with hF
  have hθ0 : 0 ≤ θ := by
    rw [hθ]
    apply div_nonneg (by positivity)
    rw [Real.rpow_neg hp0.le, sub_nonneg]
    apply inv_le_one_of_one_le₀
    exact Real.one_le_rpow hp1.le (Nat.cast_nonneg _)
  have hF0 : ∀ w, 0 ≤ F w := fun w => by
    simp only [hF]
    have := pow_nonneg hθ0 w
    positivity
  haveI hfinS : Finite (Submodule (ZMod p) (QV p (Fin ninn))) :=
    Finite.of_injective (fun L : Submodule (ZMod p) (QV p (Fin ninn)) => (L : Set (QV p (Fin ninn))))
      SetLike.coe_injective
  haveI hfinL : Finite (QV p (Fin m) →ₗ[ZMod p] QV p (Fin ninn)) := Module.finite_of_finite (ZMod p)
  letI : Fintype (Submodule (ZMod p) (QV p (Fin ninn)) × (QV p (Fin m) →ₗ[ZMod p] QV p (Fin ninn))) :=
    Fintype.ofFinite _
  set Y : Finset (QV p (Fin n × Fin m)) := Finset.univ.filter (· ∈ logicals Lout) with hY
  set SPF : Finset (Fin n → Submodule (ZMod p) (QV p (Fin ninn)) ×
      (QV p (Fin m) →ₗ[ZMod p] QV p (Fin ninn))) :=
    Finset.univ.filter fun Ψ => Ψ ∈ model2Space p (Fin n) (Fin m) (Fin ninn) with hSPF
  have hspace : model2Space p (Fin n) (Fin m) (Fin ninn) = ↑SPF := by
    ext Ψ
    simp [hSPF]
  set EvF := SPF.filter fun Ψ => codeDist wt (model2Code Lout Ψ) ≤ (h : ℕ∞) with hEvF
  set EyF : QV p (Fin n × Fin m) → Finset (Fin n → Submodule (ZMod p) (QV p (Fin ninn)) ×
      (QV p (Fin m) →ₗ[ZMod p] QV p (Fin ninn))) :=
    fun y => SPF.filter fun Ψ => cosetWt wt (model2Inner Ψ) (model2Phi Ψ y) ≤ h with hEyF
  have hunif : ∀ (E : (Fin n → Submodule (ZMod p) (QV p (Fin ninn)) ×
      (QV p (Fin m) →ₗ[ZMod p] QV p (Fin ninn))) → Prop) [DecidablePred E],
      unifProb (model2Space p (Fin n) (Fin m) (Fin ninn)) E = ((SPF.filter E).card : ℝ) / SPF.card := by
    intro E _
    unfold unifProb
    rw [hspace, Set.ncard_coe_finset]
    congr 2
    rw [← Set.ncard_coe_finset]
    congr 1
    ext Ψ
    simp
  -- the per-vector bound (Lemma 4.3)
  have h43 : ∀ y ∈ Y, ((EyF y).card : ℝ) / SPF.card ≤ F (wtBlk y) := by
    intro y hy
    have hyl : y ∈ logicals Lout := by simpa [hY] using hy
    have := lemma_4_3 hm Lout hLout y hyl (wtBlk y) rfl h
    rw [hunif] at this
    exact this
  -- a short logical of the concatenated code yields an outer logical of small coset weight
  have hsub : EvF ⊆ Y.biUnion EyF := by
    intro Ψ hΨ
    simp only [hEvF, hSPF, Finset.mem_filter, Finset.mem_univ, true_and] at hΨ
    obtain ⟨hΨs, hd⟩ := hΨ
    have hΨs' : ∀ i, IsInnerEncoding (Ψ i).1 (Ψ i).2 := hΨs
    obtain ⟨v, hv1, hv2, hvw⟩ : ∃ v, v ∈ sympPerp (model2Code Lout Ψ) ∧ v ∉ model2Code Lout Ψ ∧
        wt v ≤ h := by
      by_contra hno
      push_neg at hno
      have hge : ((h + 1 : ℕ) : ℕ∞) ≤ codeDist wt (model2Code Lout Ψ) := by
        unfold codeDist
        apply le_iInf₂
        intro v hv
        have := hno v hv.1 hv.2
        exact_mod_cast this
      have := hd.trans' hge
      have h2 : ((h + 1 : ℕ) : ℕ∞) ≤ (h : ℕ∞) := le_trans hge hd
      have h3 : h + 1 ≤ h := by exact_mod_cast h2
      omega
    obtain ⟨A, hA, y, hy, rfl⟩ := P25.decomp Lout (fun i => (Ψ i).1) (fun i => (Ψ i).2) hΨs' v hv1
    have hyL : y ∉ Lout := fun hyL =>
      hv2 (Submodule.add_mem_sup hA (Submodule.mem_map_of_mem hyL))
    rw [Finset.mem_biUnion]
    refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hy, hyL⟩⟩, ?_⟩
    simp only [hEyF, hSPF, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hΨs, ?_⟩
    calc cosetWt wt (model2Inner Ψ) (model2Phi Ψ y)
        ≤ wt (model2Phi Ψ y + A) := P25.cosetWt_le _ _ ⟨A, hA⟩
      _ = wt (A + PhiMap (fun i => (Ψ i).2) y) := by rw [add_comm]; rfl
      _ ≤ h := hvw
  -- union bound
  have hP : unifProb (model2Space p (Fin n) (Fin m) (Fin ninn))
      (fun Ψ => codeDist wt (model2Code Lout Ψ) ≤ (h : ℕ∞)) ≤ ∑ y ∈ Y, F (wtBlk y) := by
    rw [hunif]
    have h1 : ((SPF.filter fun Ψ => codeDist wt (model2Code Lout Ψ) ≤ (h : ℕ∞)).card : ℝ)
        ≤ ∑ y ∈ Y, ((EyF y).card : ℝ) := by
      have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      exact_mod_cast this
    rcases eq_or_lt_of_le (Nat.cast_nonneg SPF.card : (0 : ℝ) ≤ SPF.card) with h0 | hpos
    · rw [← h0, div_zero]
      exact Finset.sum_nonneg fun y _ => hF0 _
    · calc ((SPF.filter fun Ψ => codeDist wt (model2Code Lout Ψ) ≤ (h : ℕ∞)).card : ℝ) / SPF.card
          ≤ (∑ y ∈ Y, ((EyF y).card : ℝ)) / SPF.card := (div_le_div_iff_of_pos_right hpos).mpr h1
        _ = ∑ y ∈ Y, ((EyF y).card : ℝ) / SPF.card := by rw [Finset.sum_div]
        _ ≤ ∑ y ∈ Y, F (wtBlk y) := Finset.sum_le_sum h43
  -- grouping by weight
  have hwle : ∀ y ∈ Y, wtBlk y ∈ Finset.range (n + 1) := by
    intro y _
    rw [Finset.mem_range]
    have : wtBlk y ≤ n := by
      unfold wtBlk
      simpa using Finset.card_le_univ (blockSupp y)
    omega
  have hA : ∀ w, (countWt (logicals Lout) w : ℝ) = (Y.filter fun y => wtBlk y = w).card := by
    intro w
    unfold countWt
    rw [← Set.ncard_coe_finset]
    congr 2
    ext y
    simp [hY]
  have hgroup : ∑ y ∈ Y, F (wtBlk y) =
      ∑ w ∈ Finset.range (n + 1), (countWt (logicals Lout) w : ℝ) * F w := by
    rw [← Finset.sum_fiberwise_of_maps_to hwle]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hA, Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2]),
      Finset.sum_const, nsmul_eq_mul]
  have hlogw : ∀ y ∈ Y, codeDist wtBlk Lout ≤ (wtBlk y : ℕ∞) := by
    intro y hy
    have hyl : y ∈ logicals Lout := by simpa [hY] using hy
    unfold codeDist
    exact iInf₂_le y hyl
  have hAzero : ∀ w : ℕ, ¬ (codeDist wtBlk Lout ≤ (w : ℕ∞)) → (countWt (logicals Lout) w : ℝ) = 0 := by
    intro w hw
    rw [hA]
    have : (Y.filter fun y => wtBlk y = w) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro y hy
      rw [Finset.mem_filter] at hy
      apply hw
      have := hlogw y hy.1
      rw [hy.2] at this
      exact this
    rw [this, Finset.card_empty, Nat.cast_zero]
  refine ⟨?_, ?_⟩
  · rw [hgroup] at hP
    refine hP.trans (le_of_eq ?_)
    rw [Finset.sum_filter_of_ne]
    · exact Finset.sum_congr rfl fun w _ => by simp only [hF]; ring
    · intro w _ hne
      by_contra hcon
      exact hne (by rw [hAzero w hcon]; ring)
  · intro d₀ η hdeg
    obtain ⟨hd1, hdd, hη0, hη1, hcnt⟩ := hdeg
    rw [hgroup] at hP
    refine hP.trans ?_
    have hterm : ∀ w ∈ Finset.range (n + 1), (countWt (logicals Lout) w : ℝ) * F w ≤
        if d₀ ≤ w then (Nat.card Lout : ℝ) ^ η * ((n.choose w : ℝ) *
          ((p : ℝ) ^ (2 * m)) ^ (w - d₀ + 1) * F w) else 0 := by
      intro w hw
      split_ifs with hdw
      · -- `A_w ≤ C(n,w) (p^{2m})^{w-d₀+1} A_{<d₀}(L)`
        have hsplit : (Y.filter fun y => wtBlk y = w) =
            (Finset.univ.powersetCard w).biUnion (fun S => Y.filter fun y => blockSupp y = S) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard,
            Finset.subset_univ, true_and]
          constructor
          · rintro ⟨hy, hyw⟩
            exact ⟨blockSupp y, hyw, hy, rfl⟩
          · rintro ⟨S, hS, hy, rfl⟩
            exact ⟨hy, hS⟩
        have hAS : ∀ S : Finset (Fin n), ((Y.filter fun y => blockSupp y = S).card : ℝ) =
            countSupp (logicals Lout) S := by
          intro S
          unfold countSupp
          rw [← Set.ncard_coe_finset]
          congr 2
          ext y
          simp [hY]
        have hle1 : (countWt (logicals Lout) w : ℝ) ≤
            ∑ S ∈ Finset.univ.powersetCard w, (countSupp (logicals Lout) S : ℝ) := by
          rw [hA, hsplit]
          have := Finset.card_biUnion_le (s := Finset.univ.powersetCard w)
            (t := fun S => Y.filter fun y => blockSupp y = S)
          calc (((Finset.univ.powersetCard w).biUnion
                fun S => Y.filter fun y => blockSupp y = S).card : ℝ)
              ≤ ∑ S ∈ Finset.univ.powersetCard w, ((Y.filter fun y => blockSupp y = S).card : ℝ) := by
                exact_mod_cast this
            _ = _ := Finset.sum_congr rfl fun S _ => hAS S
        have hle2 : ∀ S ∈ Finset.univ.powersetCard w, (countSupp (logicals Lout) S : ℝ) ≤
            ((p : ℝ) ^ (2 * m)) ^ (w - d₀ + 1) * (Nat.card Lout : ℝ) ^ η := by
          intro S hS
          have hScard := (Finset.mem_powersetCard.mp hS).2
          have h33 := L33.count Lout d₀ hd1 hdd S
          have hz : ((S.card : ℤ) - d₀ + 1) = ((w - d₀ + 1 : ℕ) : ℤ) := by
            rw [hScard]
            push_cast [Nat.cast_sub hdw]
            ring
          rw [hz, zpow_natCast] at h33
          refine h33.trans ?_
          apply mul_le_mul_of_nonneg_left hcnt (by positivity)
        have hle3 : (countWt (logicals Lout) w : ℝ) ≤
            (n.choose w : ℝ) * (((p : ℝ) ^ (2 * m)) ^ (w - d₀ + 1) * (Nat.card Lout : ℝ) ^ η) := by
          refine hle1.trans ?_
          calc ∑ S ∈ Finset.univ.powersetCard w, (countSupp (logicals Lout) S : ℝ)
              ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
                  ((p : ℝ) ^ (2 * m)) ^ (w - d₀ + 1) * (Nat.card Lout : ℝ) ^ η :=
                Finset.sum_le_sum hle2
            _ = _ := by
                rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]
        calc (countWt (logicals Lout) w : ℝ) * F w
            ≤ ((n.choose w : ℝ) * (((p : ℝ) ^ (2 * m)) ^ (w - d₀ + 1) *
                (Nat.card Lout : ℝ) ^ η)) * F w := mul_le_mul_of_nonneg_right hle3 (hF0 w)
          _ = (Nat.card Lout : ℝ) ^ η * ((n.choose w : ℝ) *
                ((p : ℝ) ^ (2 * m)) ^ (w - d₀ + 1) * F w) := by ring
      · have hw0 : (countWt (logicals Lout) w : ℝ) = 0 := by
          rw [hA]
          have : (Y.filter fun y => wtBlk y = w) = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro y hy
            rw [Finset.mem_filter] at hy
            have h1 := hlogw y hy.1
            rw [hy.2] at h1
            have h2 : (d₀ : ℕ∞) ≤ (w : ℕ∞) := hdd.trans h1
            have h3 : d₀ ≤ w := by exact_mod_cast h2
            exact hdw h3
          rw [this, Finset.card_empty, Nat.cast_zero]
        rw [hw0, zero_mul]
    calc ∑ w ∈ Finset.range (n + 1), (countWt (logicals Lout) w : ℝ) * F w
        ≤ ∑ w ∈ Finset.range (n + 1), (if d₀ ≤ w then (Nat.card Lout : ℝ) ^ η * ((n.choose w : ℝ) *
            ((p : ℝ) ^ (2 * m)) ^ (w - d₀ + 1) * F w) else 0) := Finset.sum_le_sum hterm
      _ = ∑ w ∈ (Finset.range (n + 1)).filter (fun w => d₀ ≤ w), (Nat.card Lout : ℝ) ^ η *
            ((n.choose w : ℝ) * ((p : ℝ) ^ (2 * m)) ^ (w - d₀ + 1) * F w) := by
          rw [Finset.sum_filter]
      _ = (Nat.card Lout : ℝ) ^ η * ∑ w ∈ Finset.Icc d₀ n,
            (n.choose w : ℝ) * ((p : ℝ) ^ (2 * m)) ^ (w - d₀ + 1) * F w := by
          rw [← Finset.mul_sum]
          congr 1
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext w
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
          omega
      _ = (Nat.card Lout : ℝ) ^ η * ∑ w ∈ Finset.Icc d₀ n,
            (n.choose w : ℝ) * ((p : ℝ) ^ (2 * m)) ^ (w - d₀ + 1) * θ ^ w *
              ((p : ℝ) ^ 2) ^ (((w * ninn : ℕ) : ℝ) * Htilde (p ^ 2) ((h : ℝ) / ((w * ninn : ℕ) : ℝ))) := by
          congr 1
          exact Finset.sum_congr rfl fun w _ => by simp only [hF]; ring
