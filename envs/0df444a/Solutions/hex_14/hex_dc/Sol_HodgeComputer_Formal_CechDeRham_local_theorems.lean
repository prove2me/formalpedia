-- Prove2me | solution 1 for HodgeComputer.Formal.CechDeRham.local_theorems
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T15:58:26.741174+00:00
-- url     : https://prove2.me/submissions/ee24f3d4-e005-4d70-81c5-7c6fbd4dbc8a

import Definitions.hex_49.hex_a6.Def_HodgeComputerFormal_CechDeRham_Local
import Definitions.hex_61.hex_ec.Def_HodgeComputerFormal_CechDeRham_BicomplexAPI

set_option autoImplicit false

noncomputable section

open scoped TensorProduct DirectSum
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u

section CechExactProof

variable {K : Type u} [CommRing K] {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))

/-- **Split-Cover Exactness:** If `W ≤ V i₀` for some `i₀`, the augmented Čech complex is
contractible (hence exact). -/
theorem cechAugExact_of_split {m : ℕ} (V : Fin m → X.Opens) (W : X.Opens)
    (hVW : ∀ i, V i ≤ W) (i₀ : Fin m) (hi₀ : W ≤ V i₀) (p : ℕ) :
    CechAugExact sX V W hVW p := by
  have hWi₀ : W ≤ opensInter V (fun _ : Fin 1 => i₀) := le_iInf fun _ => hi₀
  have hcons : ∀ {q : ℕ} (α : Fin (q + 1) → Fin m),
      opensInter V α ≤ opensInter V (Fin.cons i₀ α) := by
    intro q α
    refine le_iInf fun k => ?_
    refine Fin.cases ?_ ?_ k
    · exact (opensInter_le_of_le hVW α).trans hi₀
    · intro j; exact opensInter_le V α j
  refine ⟨?_, ?_, ?_⟩
  · -- Injectivity via retraction at `i₀`
    intro x₁ x₂ h
    have h0 := congrFun h (fun _ => i₀)
    have h1 := congrArg (deRhamSecRes sX hWi₀ p) h0
    change deRhamSecRes sX hWi₀ p (deRhamSecRes sX _ p x₁) =
      deRhamSecRes sX hWi₀ p (deRhamSecRes sX _ p x₂) at h1
    rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply, deRhamSecRes_id,
        LinearMap.id_apply, LinearMap.id_apply] at h1
    exact h1
  · -- Exactness at `q = 0`
    intro c hc
    refine ⟨deRhamSecRes sX hWi₀ p (c (fun _ => i₀)), ?_⟩
    funext α
    have h0 := congrFun hc (Fin.cons i₀ α)
    change ∑ k : Fin 2, (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face V (Fin.cons i₀ α) k) p
          (c (Fin.cons i₀ α ∘ k.succAbove)) = 0 at h0
    rw [Fin.sum_univ_two] at h0
    have hres0 := congrArg (deRhamSecRes sX (hcons α) p) h0
    rw [map_add, map_zero] at hres0
    have hface0 : Fin.cons i₀ α ∘ (0 : Fin 2).succAbove = α := by
      funext j; fin_cases j; rfl
    have hface1 : Fin.cons i₀ α ∘ (1 : Fin 2).succAbove = (fun _ : Fin 1 => i₀) := by
      funext j; fin_cases j; rfl
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, one_zsmul,
      map_neg, deRhamSecRes_comp_apply] at hres0
    have hfirst : deRhamSecRes sX
        ((hcons α).trans (opensInter_le_face V (Fin.cons i₀ α) 0)) p
        (c (Fin.cons i₀ α ∘ (0 : Fin 2).succAbove)) = c α := by
      rw [deRhamSecRes_cech_congr sX V c hface0 _ (le_refl _), deRhamSecRes_id, LinearMap.id_apply]
    have hsecond : deRhamSecRes sX
        ((hcons α).trans (opensInter_le_face V (Fin.cons i₀ α) 1)) p
        (c (Fin.cons i₀ α ∘ (1 : Fin 2).succAbove)) =
        cechAug sX V W hVW p (deRhamSecRes sX hWi₀ p (c (fun _ => i₀))) α := by
      change _ = deRhamSecRes sX (opensInter_le_of_le hVW α) p
        (deRhamSecRes sX hWi₀ p (c (fun _ => i₀)))
      rw [deRhamSecRes_comp_apply]
      exact deRhamSecRes_cech_congr sX V c hface1 _ _
    rw [hfirst, hsecond] at hres0
    exact (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hres0)).symm
  · -- Exactness at `q + 1`
    intro q c hc
    let b : cechObj sX V p q := fun β => deRhamSecRes sX (hcons β) p (c (Fin.cons i₀ β))
    refine ⟨b, ?_⟩
    funext α
    have h0 := congrFun hc (Fin.cons i₀ α)
    have hres0 := congrArg (deRhamSecRes sX (hcons α) p) h0
    change _ = deRhamSecRes sX (hcons α) p 0 at hres0
    rw [map_zero] at hres0
    change deRhamSecRes sX (hcons α) p
      (∑ k : Fin (q + 3), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face V (Fin.cons i₀ α) k) p
          (c (Fin.cons i₀ α ∘ k.succAbove))) = 0 at hres0
    rw [Fin.sum_univ_succ, map_add, map_sum] at hres0
    have hhead : deRhamSecRes sX (hcons α) p
        ((-1 : ℤ) ^ (0 : Fin (q + 3)).1 •
          deRhamSecRes sX (opensInter_le_face V (Fin.cons i₀ α) 0) p
            (c (Fin.cons i₀ α ∘ (0 : Fin (q + 3)).succAbove))) = c α := by
      simp only [Fin.val_zero, pow_zero, one_zsmul, deRhamSecRes_comp_apply]
      have hface0 : Fin.cons i₀ α ∘ (0 : Fin (q + 3)).succAbove = α := by funext j; rfl
      rw [deRhamSecRes_cech_congr sX V c hface0 _ (le_refl _), deRhamSecRes_id, LinearMap.id_apply]
    have htail :
        ∑ j : Fin (q + 2),
          deRhamSecRes sX (hcons α) p
            ((-1 : ℤ) ^ j.succ.1 •
              deRhamSecRes sX (opensInter_le_face V (Fin.cons i₀ α) j.succ) p
                (c (Fin.cons i₀ α ∘ j.succ.succAbove))) =
        -(cechDiff sX V p q b α) := by
      change _ = -(∑ j : Fin (q + 2), (-1 : ℤ) ^ j.1 •
        deRhamSecRes sX (opensInter_le_face V α j) p
          (deRhamSecRes sX (hcons (α ∘ j.succAbove)) p (c (Fin.cons i₀ (α ∘ j.succAbove)))))
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply, Fin.val_succ, pow_succ,
          mul_neg_one, neg_smul]
      congr 2
      have hface : Fin.cons i₀ α ∘ j.succ.succAbove = Fin.cons i₀ (α ∘ j.succAbove) := by
        funext r
        refine Fin.cases rfl (fun x => ?_) r
        have h : j.succ.succAbove x.succ = (j.succAbove x).succ := by
          ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
          split_ifs <;> simp <;> omega
        simp only [Function.comp_apply, h, Fin.cons_succ]
      exact deRhamSecRes_cech_congr sX V c hface _ _
    rw [hhead, htail] at hres0
    exact (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hres0)).symm

/-- Partition of unity: if `Ideal.span (Set.range s) = ⊤` in `R`, then for every `N : ℕ`
there exist `b : Fin m → R` with `∑ i, b i * s i ^ N = 1`. -/
lemma exists_partition_of_unity_pow {R : Type*} [CommRing R] {m : ℕ} (s : Fin m → R)
    (hs : Ideal.span (Set.range s) = ⊤) (N : ℕ) :
    ∃ b : Fin m → R, ∑ i : Fin m, b i * s i ^ N = 1 := by
  have hpow : Ideal.span ((fun x : R => x ^ N) '' Set.range s) = ⊤ :=
    Ideal.span_pow_eq_top (Set.range s) hs N
  have hrange : (fun x : R => x ^ N) '' Set.range s = Set.range (fun i => s i ^ N) := by
    ext y; simp
  rw [hrange] at hpow
  have h1 : (1 : R) ∈ Ideal.span (Set.range (fun i => s i ^ N)) := by
    rw [hpow]; trivial
  rw [Ideal.mem_span_range_iff_exists_fun] at h1
  obtain ⟨b, hb⟩ := h1
  exact ⟨b, by simpa [smul_eq_mul] using hb⟩

/-- The finite family of principal basic opens `X.basicOpen (s i)` inside `W`. -/
def basicOpenFam {W : X.Opens} {m : ℕ} (s : Fin m → Sec sX W) : Fin m → X.Opens :=
  fun i => X.basicOpen (secToΓ sX W (s i))

lemma basicOpenFam_le {W : X.Opens} {m : ℕ} (s : Fin m → Sec sX W) (i : Fin m) :
    basicOpenFam sX s i ≤ W :=
  X.basicOpen_le (secToΓ sX W (s i))

/-- Helper: every finite intersection of basic opens of an affine open `W` is affine. -/
private lemma basicOpen_inter_isAffine {W : X.Opens} (hW : IsAffineOpen W)
    {m : ℕ} (s : Fin m → Sec sX W) {q : ℕ} (α : Fin (q + 1) → Fin m) :
    IsAffineOpen (opensInter (basicOpenFam sX s) α) := by
  induction q with
  | zero =>
    have heq : opensInter (basicOpenFam sX s) α = X.basicOpen (secToΓ sX W (s (α 0))) := by
      apply Opens.ext; ext x
      change x ∈ opensInter (basicOpenFam sX s) α ↔ x ∈ X.basicOpen (secToΓ sX W (s (α 0)))
      simp [mem_opensInter, basicOpenFam]
    rw [heq]
    exact hW.basicOpen (secToΓ sX W (s (α 0)))
  | succ q ih =>
    have hsplit : opensInter (basicOpenFam sX s) α =
        X.basicOpen (secToΓ sX W (s (α 0))) ⊓ opensInter (basicOpenFam sX s) (Fin.tail α) := by
      apply Opens.ext; ext x
      change x ∈ opensInter (basicOpenFam sX s) α ↔
        x ∈ basicOpenFam sX s (α 0) ⊓ opensInter (basicOpenFam sX s) (Fin.tail α)
      simp only [mem_opensInter, Opens.mem_inf, Fin.forall_fin_succ, Fin.tail]
    have hres : opensInter (basicOpenFam sX s) α =
        X.basicOpen (secToΓ sX (opensInter (basicOpenFam sX s) (Fin.tail α))
          (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (Fin.tail α)) (s (α 0)))) := by
      rw [hsplit, inf_comm]
      exact (Scheme.basicOpen_res X (secToΓ sX W (s (α 0)))
        (homOfLE (opensInter_le_of_le (basicOpenFam_le sX s) (Fin.tail α))).op).symm
    rw [hres]
    exact (ih (Fin.tail α)).basicOpen _

/-- Helper: adding `X.basicOpen (s i)` to a finite intersection `V_α` is the basic open of
`res(s i)` inside `V_α`. -/
private lemma basicOpen_cons_eq {W : X.Opens} {m : ℕ} (s : Fin m → Sec sX W)
    {q : ℕ} (i : Fin m) (α : Fin (q + 1) → Fin m) :
    opensInter (basicOpenFam sX s) (Fin.cons i α) =
      X.basicOpen (secToΓ sX (opensInter (basicOpenFam sX s) α)
        (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) α) (s i))) := by
  have hsplit : opensInter (basicOpenFam sX s) (Fin.cons i α) =
      opensInter (basicOpenFam sX s) α ⊓ basicOpenFam sX s i := by
    apply Opens.ext; ext x
    change x ∈ opensInter (basicOpenFam sX s) (Fin.cons i α) ↔
      x ∈ opensInter (basicOpenFam sX s) α ⊓ basicOpenFam sX s i
    simp only [mem_opensInter, Opens.mem_inf, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    exact and_comm
  rw [hsplit]
  exact (Scheme.basicOpen_res X (secToΓ sX W (s i))
    (homOfLE (opensInter_le_of_le (basicOpenFam_le sX s) α)).op).symm

private lemma basicOpen_span_eq_top {W : X.Opens} (hW : IsAffineOpen W)
    {m : ℕ} (s : Fin m → Sec sX W)
    (hcov : ⨆ i : Fin m, basicOpenFam sX s i = W) :
    Ideal.span (Set.range s) = ⊤ := by
  change Ideal.span (Set.range (fun i => secToΓ sX W (s i))) = ⊤
  rw [← hW.iSup_basicOpen_eq_self_iff]
  refine le_antisymm (iSup_le fun f => X.basicOpen_le f.1) ?_
  exact hcov.symm.le.trans (iSup_le fun i => le_iSup_of_le ⟨secToΓ sX W (s i), ⟨i, rfl⟩⟩ (le_refl _))

private lemma basicOpen_inj {W : X.Opens} (hW : IsAffineOpen W)
    {m : ℕ} (s : Fin m → Sec sX W)
    (hcov : ⨆ i : Fin m, basicOpenFam sX s i = W) (p : ℕ) :
    Function.Injective (cechAug sX (basicOpenFam sX s) W (basicOpenFam_le sX s) p) := by
  have hspan := basicOpen_span_eq_top sX hW s hcov
  intro x₁ x₂ hEq
  have hdiff : ∀ i : Fin m, deRhamSecRes sX (basicOpenFam_le sX s i) p (x₁ - x₂) = 0 := by
    intro i
    have hi := congrFun hEq (fun _ => i)
    have hVeq : basicOpenFam sX s i = opensInter (basicOpenFam sX s) (fun _ : Fin 1 => i) := by
      ext x; simp [mem_opensInter, basicOpenFam]
    have h0 : deRhamSecRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => i)) p
        (x₁ - x₂) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr hi
    have h1 := congrArg (deRhamSecRes sX (le_of_eq hVeq) p) h0
    rw [deRhamSecRes_comp_apply, map_zero] at h1
    exact h1
  have hex : ∀ i : Fin m, ∃ n : ℕ, s i ^ n • (x₁ - x₂) = 0 := fun i =>
    deRhamSec_basicOpen_exists_of_eq_zero sX hW (s i) p (x₁ - x₂) (hdiff i)
  choose n hn using hex
  let N : ℕ := Finset.univ.sup n
  have hN : ∀ i : Fin m, s i ^ N • (x₁ - x₂) = 0 := by
    intro i
    have hle : n i ≤ N := Finset.le_sup (Finset.mem_univ i)
    have hpow : s i ^ N = s i ^ (N - n i) * s i ^ n i := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow, mul_smul, hn i, smul_zero]
  obtain ⟨b, hb⟩ := exists_partition_of_unity_pow s hspan N
  have hzero : x₁ - x₂ = 0 := by
    calc x₁ - x₂ = (1 : Sec sX W) • (x₁ - x₂) := (one_smul _ _).symm
      _ = (∑ i : Fin m, b i * s i ^ N) • (x₁ - x₂) := by rw [hb]
      _ = ∑ i : Fin m, b i • (s i ^ N • (x₁ - x₂)) := by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ => mul_smul _ _ _
      _ = 0 := Finset.sum_eq_zero fun i _ => by rw [hN i, smul_zero]
  exact sub_eq_zero.mp hzero

private lemma basicOpen_exact0 {W : X.Opens} (hW : IsAffineOpen W)
    {m : ℕ} (s : Fin m → Sec sX W)
    (hcov : ⨆ i : Fin m, basicOpenFam sX s i = W) (p : ℕ)
    (c : cechObj sX (basicOpenFam sX s) p 0)
    (hc : cechDiff sX (basicOpenFam sX s) p 0 c = 0) :
    ∃ x : deRhamSec sX W p,
      cechAug sX (basicOpenFam sX s) W (basicOpenFam_le sX s) p x = c := by
  have hspan := basicOpen_span_eq_top sX hW s hcov
  have hVeq : ∀ i : Fin m, opensInter (basicOpenFam sX s) (fun _ : Fin 1 => i) =
      basicOpenFam sX s i := fun i => by
    ext x; simp [mem_opensInter, basicOpenFam]
  have hsurj : ∀ i : Fin m, ∃ (n : ℕ) (z : deRhamSec sX W p),
      (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => i)) (s i)) ^ n •
          c (fun _ => i) =
        deRhamSecRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => i)) p z :=
    fun i =>
      deRhamSec_eq_basicOpen_surj sX hW (s i) (hVeq i)
        (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => i)) p (c (fun _ => i))
  choose n z hz using hsurj
  let N₀ : ℕ := Finset.univ.sup n
  let z₀ : Fin m → deRhamSec sX W p := fun i => s i ^ (N₀ - n i) • z i
  have hz₀ : ∀ i : Fin m,
      deRhamSecRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => i)) p (z₀ i) =
        (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => i)) (s i)) ^ N₀ •
          c (fun _ => i) := by
    intro i
    have hle : n i ≤ N₀ := Finset.le_sup (Finset.mem_univ i)
    dsimp only [z₀]
    rw [deRhamSecRes_smul, map_pow, ← hz i, smul_smul, ← pow_add, Nat.sub_add_cancel hle]
  have hkill : ∀ (i j : Fin m), ∃ r : ℕ,
      (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => j)) (s i)) ^ r •
        ((secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => j)) (s i)) ^ N₀ •
          c (fun _ => j) -
          cechAug sX (basicOpenFam sX s) W (basicOpenFam_le sX s) p (z₀ i) (fun _ => j)) = 0 := by
    intro i j
    have hle_ij : opensInter (basicOpenFam sX s) (Fin.cons i (fun _ : Fin 1 => j)) ≤
        opensInter (basicOpenFam sX s) (fun _ : Fin 1 => j) :=
      opensInter_cons_le (basicOpenFam sX s) i (fun _ : Fin 1 => j)
    refine deRhamSec_eq_basicOpen_exists_of_eq_zero sX
      (basicOpen_inter_isAffine sX hW s (fun _ : Fin 1 => j))
      (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => j)) (s i))
      (basicOpen_cons_eq sX s i (fun _ : Fin 1 => j)) hle_ij p _ ?_
    rw [map_sub, deRhamSecRes_smul, map_pow]
    have h0 := congrFun hc (Fin.cons i (fun _ : Fin 1 => j))
    change ∑ k : Fin 2, (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face (basicOpenFam sX s) (Fin.cons i (fun _ : Fin 1 => j)) k) p
          (c (Fin.cons i (fun _ : Fin 1 => j) ∘ k.succAbove)) = 0 at h0
    rw [Fin.sum_univ_two] at h0
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, one_zsmul] at h0
    have hf0 : Fin.cons i (fun _ : Fin 1 => j) ∘ (0 : Fin 2).succAbove = (fun _ => j) := by
      funext r; fin_cases r; rfl
    have hf1 : Fin.cons i (fun _ : Fin 1 => j) ∘ (1 : Fin 2).succAbove = (fun _ => i) := by
      funext r; fin_cases r; rfl
    have h1 := deRhamSecRes_cech_congr sX (basicOpenFam sX s) c hf0
      (opensInter_le_face (basicOpenFam sX s) (Fin.cons i (fun _ : Fin 1 => j)) 0) hle_ij
    have h2 := deRhamSecRes_cech_congr sX (basicOpenFam sX s) c hf1
      (opensInter_le_face (basicOpenFam sX s) (Fin.cons i (fun _ : Fin 1 => j)) 1)
      (opensInter_cons_le_head (basicOpenFam sX s) i (fun _ : Fin 1 => j))
    rw [h1, h2] at h0
    have heq_c :
        deRhamSecRes sX hle_ij p (c (fun _ => j)) =
          deRhamSecRes sX (opensInter_cons_le_head (basicOpenFam sX s) i (fun _ : Fin 1 => j)) p
            (c (fun _ => i)) :=
      eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
    have haug_ij :
        deRhamSecRes sX hle_ij p
            (cechAug sX (basicOpenFam sX s) W (basicOpenFam_le sX s) p (z₀ i) (fun _ => j)) =
          (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s)
              (Fin.cons i (fun _ : Fin 1 => j))) (s i)) ^ N₀ •
            deRhamSecRes sX (opensInter_cons_le_head (basicOpenFam sX s) i (fun _ : Fin 1 => j)) p
              (c (fun _ => i)) := by
      change deRhamSecRes sX hle_ij p
          (deRhamSecRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => j)) p
            (z₀ i)) = _
      rw [deRhamSecRes_comp_apply]
      have hcomp2 :
          deRhamSecRes sX (opensInter_cons_le_head (basicOpenFam sX s) i (fun _ : Fin 1 => j)) p
            (deRhamSecRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => i)) p
              (z₀ i)) =
          deRhamSecRes sX
            (hle_ij.trans (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => j))) p
            (z₀ i) := by
        rw [deRhamSecRes_comp_apply]
      rw [← hcomp2, hz₀ i, deRhamSecRes_smul, map_pow]
      congr 2
      exact AlgHom.congr_fun (secRes_comp sX _ _) (s i)
    rw [haug_ij, ← heq_c]
    have hres_s :
        secRes sX hle_ij
          (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => j)) (s i)) =
        secRes sX (opensInter_le_of_le (basicOpenFam_le sX s)
          (Fin.cons i (fun _ : Fin 1 => j))) (s i) :=
      AlgHom.congr_fun (secRes_comp sX _ _) (s i)
    rw [hres_s, sub_self]
  choose r hr using hkill
  let R : ℕ := Finset.univ.sup fun ij : Fin m × Fin m => r ij.1 ij.2
  let N : ℕ := N₀ + R
  obtain ⟨b, hb⟩ := exists_partition_of_unity_pow s hspan N
  refine ⟨∑ i : Fin m, b i • (s i ^ R • z₀ i), ?_⟩
  funext α
  have hα : α = fun _ : Fin 1 => α 0 := by funext k; fin_cases k; rfl
  rw [hα]
  set j := α 0
  have hterm : ∀ i : Fin m,
      cechAug sX (basicOpenFam sX s) W (basicOpenFam_le sX s) p (b i • (s i ^ R • z₀ i))
          (fun _ => j) =
        (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => j))
          (b i * s i ^ N)) • c (fun _ => j) := by
    intro i
    change deRhamSecRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => j)) p
        (b i • (s i ^ R • z₀ i)) = _
    rw [deRhamSecRes_smul, deRhamSecRes_smul, map_pow, map_mul, map_pow, mul_smul]
    congr 1
    have hleR : r i j ≤ R :=
      Finset.le_sup (f := fun ij : Fin m × Fin m => r ij.1 ij.2) (Finset.mem_univ (i, j))
    have h0 := congrArg
      (fun u => (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => j))
        (s i)) ^ (R - r i j) • u)
      (hr i j)
    rw [smul_zero, smul_smul, ← pow_add, Nat.sub_add_cancel hleR, smul_sub, smul_smul,
        ← pow_add, add_comm R N₀] at h0
    exact (sub_eq_zero.mp h0).symm
  change deRhamSecRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => j)) p
      (∑ i : Fin m, b i • (s i ^ R • z₀ i)) = c (fun _ => j)
  rw [map_sum]
  have hterm' : ∀ i : Fin m,
      deRhamSecRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => j)) p
        (b i • (s i ^ R • z₀ i)) =
      (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => j))
        (b i * s i ^ N)) • c (fun _ => j) := hterm
  simp_rw [hterm']
  rw [← Finset.sum_smul, ← map_sum, hb, map_one, one_smul]

private lemma fin_cons_comp_succ_succAbove {α : Type*} {q : ℕ}
    (i : α) (β : Fin (q + 2) → α) (k : Fin (q + 2)) :
    Fin.cons i β ∘ k.succ.succAbove = Fin.cons i (β ∘ k.succAbove) := by
  funext r
  refine Fin.cases rfl (fun x => ?_) r
  have h : k.succ.succAbove x.succ = (k.succAbove x).succ := by
    ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> simp <;> omega
  simp only [Function.comp_apply, h, Fin.cons_succ]

private lemma basicOpen_exactSucc_kill_alg {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : ℕ} (a : R) (f : Fin (q + 3) → M) (g : Fin (q + 2) → M)
    (hf0 : ∑ k : Fin (q + 3), (-1 : ℤ) ^ k.1 • f k = 0)
    (htail : ∀ k : Fin (q + 2), a • f k.succ = g k) :
    a • f 0 - ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 • g k = 0 := by
  rw [Fin.sum_univ_succ] at hf0
  have h0 := congrArg (fun u => a • u) hf0
  rw [smul_zero, smul_add, Finset.smul_sum] at h0
  simp only [Fin.val_zero, pow_zero, one_zsmul] at h0
  have hsum : ∑ k : Fin (q + 2), a • ((-1 : ℤ) ^ k.succ.1 • f k.succ) =
      - ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 • g k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, smul_neg, smul_comm, htail k]
  rw [hsum, ← sub_eq_add_neg] at h0
  exact h0

private lemma basicOpen_exactSucc_kill {W : X.Opens} (hW : IsAffineOpen W)
    {m : ℕ} (s : Fin m → Sec sX W) (p q : ℕ)
    (c : cechObj sX (basicOpenFam sX s) p (q + 1))
    (hc : cechDiff sX (basicOpenFam sX s) p (q + 1) c = 0)
    (N₀ : ℕ) (z₀ : Fin m → cechObj sX (basicOpenFam sX s) p q)
    (hz₀ : ∀ (i : Fin m) (α : Fin (q + 1) → Fin m),
      deRhamSecRes sX (opensInter_cons_le (basicOpenFam sX s) i α) p (z₀ i α) =
        (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (Fin.cons i α)) (s i)) ^ N₀ •
          c (Fin.cons i α))
    (i : Fin m) (β : Fin (q + 2) → Fin m) :
    ∃ r : ℕ,
      (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) β) (s i)) ^ r •
        ((secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) β) (s i)) ^ N₀ • c β -
          cechDiff sX (basicOpenFam sX s) p q (z₀ i) β) = 0 := by
  have hle_iβ : opensInter (basicOpenFam sX s) (Fin.cons i β) ≤
      opensInter (basicOpenFam sX s) β :=
    opensInter_cons_le (basicOpenFam sX s) i β
  refine deRhamSec_eq_basicOpen_exists_of_eq_zero sX (basicOpen_inter_isAffine sX hW s β)
    (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) β) (s i))
    (basicOpen_cons_eq sX s i β) hle_iβ p _ ?_
  have hcomp_s : secRes sX hle_iβ
      (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) β) (s i)) =
      secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (Fin.cons i β)) (s i) :=
    AlgHom.congr_fun (secRes_comp sX _ _) (s i)
  rw [map_sub, deRhamSecRes_smul, map_pow, hcomp_s]
  have hdiff_res :
      deRhamSecRes sX hle_iβ p (cechDiff sX (basicOpenFam sX s) p q (z₀ i) β) =
      ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (hle_iβ.trans (opensInter_le_face (basicOpenFam sX s) β k)) p
          (z₀ i (β ∘ k.succAbove)) := by
    change deRhamSecRes sX hle_iβ p
      (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face (basicOpenFam sX s) β k) p
          (z₀ i (β ∘ k.succAbove))) = _
    simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
  rw [hdiff_res]
  have h0_face :
      deRhamSecRes sX hle_iβ p (c β) =
      deRhamSecRes sX (opensInter_le_face (basicOpenFam sX s) (Fin.cons i β) 0) p
        (c (Fin.cons i β ∘ (0 : Fin (q + 3)).succAbove)) :=
    deRhamSecRes_cech_congr sX (basicOpenFam sX s) c
      (by funext k; simp) _ _
  rw [h0_face]
  refine basicOpen_exactSucc_kill_alg
    ((secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (Fin.cons i β)) (s i)) ^ N₀)
    (fun k : Fin (q + 3) =>
      deRhamSecRes sX (opensInter_le_face (basicOpenFam sX s) (Fin.cons i β) k) p
        (c (Fin.cons i β ∘ k.succAbove)))
    (fun k : Fin (q + 2) =>
      deRhamSecRes sX (hle_iβ.trans (opensInter_le_face (basicOpenFam sX s) β k)) p
        (z₀ i (β ∘ k.succAbove)))
    (congrFun hc (Fin.cons i β)) (fun k => ?_)
  have hface : Fin.cons i β ∘ k.succ.succAbove = Fin.cons i (β ∘ k.succAbove) :=
    fin_cons_comp_succ_succAbove i β k
  have hle_face : opensInter (basicOpenFam sX s) (Fin.cons i β) ≤
      opensInter (basicOpenFam sX s) (Fin.cons i (β ∘ k.succAbove)) := by
    rw [← hface]
    exact opensInter_le_face (basicOpenFam sX s) (Fin.cons i β) k.succ
  have hres_z :
      deRhamSecRes sX (hle_iβ.trans (opensInter_le_face (basicOpenFam sX s) β k)) p
        (z₀ i (β ∘ k.succAbove)) =
      deRhamSecRes sX hle_face p
        (deRhamSecRes sX (opensInter_cons_le (basicOpenFam sX s) i (β ∘ k.succAbove)) p
          (z₀ i (β ∘ k.succAbove))) := by
    rw [deRhamSecRes_comp_apply]
  have hcomp_s2 : secRes sX hle_face
      (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (Fin.cons i (β ∘ k.succAbove)))
        (s i)) =
      secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (Fin.cons i β)) (s i) :=
    AlgHom.congr_fun (secRes_comp sX _ _) (s i)
  rw [hres_z, hz₀ i (β ∘ k.succAbove), deRhamSecRes_smul, map_pow, hcomp_s2]
  congr 1
  exact deRhamSecRes_cech_congr sX (basicOpenFam sX s) c hface _ _

private lemma basicOpen_exactSucc_diff_y {W : X.Opens}
    {m : ℕ} (s : Fin m → Sec sX W) (p q : ℕ)
    (z₀ : Fin m → cechObj sX (basicOpenFam sX s) p q)
    (coeff : Fin m → Sec sX W) (β : Fin (q + 2) → Fin m) :
    cechDiff sX (basicOpenFam sX s) p q
        (fun α => ∑ i : Fin m,
          secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) α) (coeff i) • z₀ i α) β =
      ∑ i : Fin m,
        secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) β) (coeff i) •
          cechDiff sX (basicOpenFam sX s) p q (z₀ i) β := by
  change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
      deRhamSecRes sX (opensInter_le_face (basicOpenFam sX s) β k) p
        (∑ i : Fin m,
          secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (β ∘ k.succAbove))
            (coeff i) • z₀ i (β ∘ k.succAbove)) = _
  simp_rw [map_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
      deRhamSecRes sX (opensInter_le_face (basicOpenFam sX s) β k) p
        (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (β ∘ k.succAbove))
          (coeff i) • z₀ i (β ∘ k.succAbove)) =
    secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) β) (coeff i) •
      ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face (basicOpenFam sX s) β k) p
          (z₀ i (β ∘ k.succAbove))
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcomp_bs : secRes sX (opensInter_le_face (basicOpenFam sX s) β k)
      (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (β ∘ k.succAbove)) (coeff i)) =
      secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) β) (coeff i) :=
    AlgHom.congr_fun (secRes_comp sX _ _) _
  rw [deRhamSecRes_smul, hcomp_bs, smul_comm]

private lemma basicOpen_exactSucc {W : X.Opens} (hW : IsAffineOpen W)
    {m : ℕ} (s : Fin m → Sec sX W)
    (hcov : ⨆ i : Fin m, basicOpenFam sX s i = W) (p q : ℕ)
    (c : cechObj sX (basicOpenFam sX s) p (q + 1))
    (hc : cechDiff sX (basicOpenFam sX s) p (q + 1) c = 0) :
    ∃ b : cechObj sX (basicOpenFam sX s) p q,
      cechDiff sX (basicOpenFam sX s) p q b = c := by
  have hspan := basicOpen_span_eq_top sX hW s hcov
  have hsurj : ∀ (i : Fin m) (α : Fin (q + 1) → Fin m),
      ∃ (n : ℕ) (z : deRhamSec sX (opensInter (basicOpenFam sX s) α) p),
        (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (Fin.cons i α)) (s i)) ^ n •
            c (Fin.cons i α) =
          deRhamSecRes sX (opensInter_cons_le (basicOpenFam sX s) i α) p z := by
    intro i α
    obtain ⟨n, z, hz⟩ := deRhamSec_eq_basicOpen_surj sX (basicOpen_inter_isAffine sX hW s α)
      (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) α) (s i))
      (basicOpen_cons_eq sX s i α) (opensInter_cons_le (basicOpenFam sX s) i α) p (c (Fin.cons i α))
    have hcomp_s : secRes sX (opensInter_cons_le (basicOpenFam sX s) i α)
        (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) α) (s i)) =
        secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (Fin.cons i α)) (s i) :=
      AlgHom.congr_fun (secRes_comp sX _ _) (s i)
    rw [hcomp_s] at hz
    exact ⟨n, z, hz⟩
  choose n z hz using hsurj
  let N₀ : ℕ := Finset.univ.sup fun iα : Fin m × (Fin (q + 1) → Fin m) => n iα.1 iα.2
  let z₀ : Fin m → cechObj sX (basicOpenFam sX s) p q := fun i α =>
    (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) α) (s i)) ^ (N₀ - n i α) • z i α
  have hz₀ : ∀ (i : Fin m) (α : Fin (q + 1) → Fin m),
      deRhamSecRes sX (opensInter_cons_le (basicOpenFam sX s) i α) p (z₀ i α) =
        (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (Fin.cons i α)) (s i)) ^ N₀ •
          c (Fin.cons i α) := by
    intro i α
    have hle : n i α ≤ N₀ :=
      Finset.le_sup (f := fun iα : Fin m × (Fin (q + 1) → Fin m) => n iα.1 iα.2)
        (Finset.mem_univ (i, α))
    dsimp only [z₀]
    have hcomp_s : secRes sX (opensInter_cons_le (basicOpenFam sX s) i α)
        (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) α) (s i)) =
        secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (Fin.cons i α)) (s i) :=
      AlgHom.congr_fun (secRes_comp sX _ _) (s i)
    rw [deRhamSecRes_smul, map_pow, hcomp_s, ← hz i α, smul_smul, ← pow_add,
        Nat.sub_add_cancel hle]
  have hkill := basicOpen_exactSucc_kill sX hW s p q c hc N₀ z₀ hz₀
  choose r hr using hkill
  let R : ℕ := Finset.univ.sup fun iβ : Fin m × (Fin (q + 2) → Fin m) => r iβ.1 iβ.2
  let N : ℕ := N₀ + R
  obtain ⟨b, hb⟩ := exists_partition_of_unity_pow s hspan N
  let y : cechObj sX (basicOpenFam sX s) p q := fun α =>
    ∑ i : Fin m, secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) α) (b i * s i ^ R) • z₀ i α
  refine ⟨y, ?_⟩
  funext β
  rw [basicOpen_exactSucc_diff_y sX s p q z₀ (fun i => b i * s i ^ R) β]
  have hterm : ∀ i : Fin m,
      secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) β) (b i * s i ^ R) •
          cechDiff sX (basicOpenFam sX s) p q (z₀ i) β =
        secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) β) (b i * s i ^ N) • c β := by
    intro i
    rw [map_mul, map_pow, map_mul, map_pow, mul_smul, mul_smul]
    congr 1
    have hleR : r i β ≤ R :=
      Finset.le_sup (f := fun iβ : Fin m × (Fin (q + 2) → Fin m) => r iβ.1 iβ.2)
        (Finset.mem_univ (i, β))
    have h0 := congrArg
      (fun u => (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) β) (s i)) ^ (R - r i β) • u)
      (hr i β)
    rw [smul_zero, smul_smul, ← pow_add, Nat.sub_add_cancel hleR, smul_sub, smul_smul,
        ← pow_add, add_comm R N₀] at h0
    exact (sub_eq_zero.mp h0).symm
  simp_rw [hterm]
  rw [← Finset.sum_smul, ← map_sum, hb, map_one, one_smul]

/-- **Principal Basic-Open Exactness:** For an affine open `W` and sections `s : Fin m → Sec sX W`
whose basic opens cover `W`, the augmented Čech complex of `Ω^p` on `{X.basicOpen (s i)}` is
exact in every degree (uniform-exponent partition-of-unity proof). -/
theorem cechAugExact_of_basicOpen {W : X.Opens} (hW : IsAffineOpen W)
    {m : ℕ} (s : Fin m → Sec sX W)
    (hcov : ⨆ i : Fin m, X.basicOpen (secToΓ sX W (s i)) = W) (p : ℕ) :
    CechAugExact sX (fun i => X.basicOpen (secToΓ sX W (s i))) W
      (fun i => X.basicOpen_le (secToΓ sX W (s i))) p :=
  ⟨basicOpen_inj sX hW s hcov p,
   basicOpen_exact0 sX hW s hcov p,
   basicOpen_exactSucc sX hW s hcov p⟩

/-- Every finite open cover of an affine open `W` admits a finite refinement by principal basic
opens `X.basicOpen (s j)` of `W`. -/
lemma exists_basicOpen_refinement {W : X.Opens} (hW : IsAffineOpen W)
    {m : ℕ} (V : Fin m → X.Opens) (hcov : ⨆ i : Fin m, V i = W) :
    ∃ (k : ℕ) (s : Fin k → Sec sX W) (ρ : Fin k → Fin m),
      (⨆ j : Fin k, X.basicOpen (secToΓ sX W (s j)) = W) ∧
      (∀ j : Fin k, X.basicOpen (secToΓ sX W (s j)) ≤ V (ρ j)) := by
  have hpt : ∀ x : W, ∃ (i : Fin m) (f : Sec sX W),
      X.basicOpen (secToΓ sX W f) ≤ V i ∧ (x : X) ∈ X.basicOpen (secToΓ sX W f) := by
    intro x
    have hx : (x : X) ∈ ⨆ i : Fin m, V i := by rw [hcov]; exact x.2
    rw [Opens.mem_iSup] at hx
    obtain ⟨i, hi⟩ := hx
    obtain ⟨f, hfle, hfx⟩ := hW.exists_basicOpen_le (⟨x.1, hi⟩ : V i) x.2
    exact ⟨i, (secToΓ sX W).symm f, hfle, hfx⟩
  choose idx sec hle hmem using hpt
  have hopen : ∀ x : W, IsOpen (X.basicOpen (secToΓ sX W (sec x)) : Set X) := fun x =>
    (X.basicOpen (secToΓ sX W (sec x))).isOpen
  have hsub : (W : Set X) ⊆ ⋃ x : W, (X.basicOpen (secToΓ sX W (sec x)) : Set X) := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hmem ⟨y, hy⟩⟩
  obtain ⟨t, ht⟩ := hW.isCompact.elim_finite_subcover
    (fun x : W => (X.basicOpen (secToΓ sX W (sec x)) : Set X)) hopen hsub
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  refine ⟨Fintype.card t, fun j => sec (e j).1, fun j => idx (e j).1, ?_, fun j => hle (e j).1⟩
  refine le_antisymm (iSup_le fun j => X.basicOpen_le _) ?_
  intro y hy
  have hy' := ht hy
  simp only [Set.mem_iUnion, exists_prop] at hy'
  obtain ⟨x, hxt, hyx⟩ := hy'
  rw [Opens.mem_iSup]
  refine ⟨e.symm ⟨x, hxt⟩, ?_⟩
  simpa using hyx

/-- If every `V_α` has exact augmented Čech complex for `{V_α ∩ D_j}`, then `pureDoubleCechColMap`
is a quasi-isomorphism. -/
theorem pureDoubleCechColMap_isQuasiIso {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (p : ℕ)
    (hcolExact : ∀ (a : ℕ) (α : Fin (a + 1) → Fin m),
      CechAugExact sX (fun j => opensInter V α ⊓ D j) (opensInter V α) (fun _ => inf_le_left) p) :
    (pureDoubleCechColMap sX V D p).IsQuasiIso := by
  refine (pureDoubleCech sX V D p).augToTot_isQuasiIso (cechObj sX V p) (cechDiff sX V p)
    (cechDiff_comp_cechDiff sX V p) (pureDoubleCechAugV sX V D p) _ _ ?_ ?_ ?_
  · intro a c₁ c₂ hEq
    funext α
    refine (hcolExact a α).inj ?_
    funext β
    have h0 := congrFun (congrFun hEq α) β
    have h1 := congrArg
      (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β)) p) h0
    change deRhamSecRes sX _ p (deRhamSecRes sX _ p (c₁ α)) =
      deRhamSecRes sX _ p (deRhamSecRes sX _ p (c₂ α)) at h1
    rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply] at h1
    exact h1
  · intro a y hy
    have hpt : ∀ α : Fin (a + 1) → Fin m, ∃ x : deRhamSec sX (opensInter V α) p,
        ∀ β : Fin 1 → Fin k, deRhamSecRes sX inf_le_left p x = y α β := by
      intro α
      let colFam : Fin k → X.Opens := fun j => opensInter V α ⊓ D j
      let yα : cechObj sX colFam p 0 := fun β =>
        deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β)) p (y α β)
      have hyα : cechDiff sX colFam p 0 yα = 0 := by
        funext β
        have h0 := congrFun (congrFun hy α) β
        have h1 := congrArg
          (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β)) p) h0
        change _ = deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β)) p 0 at h1
        rw [map_zero] at h1
        change _ = (0 : deRhamSec sX (opensInter colFam β) p)
        rw [← h1]
        change ∑ j : Fin 2, (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (opensInter_le_face colFam β j) p
              (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D (β ∘ j.succAbove))) p
                (y α (β ∘ j.succAbove))) =
          deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β)) p
            (∑ j : Fin 2, (-1 : ℤ) ^ j.1 •
              deRhamSecRes sX (inf_le_inf_left (opensInter V α) (opensInter_le_face D β j)) p
                (y α (β ∘ j.succAbove)))
        simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
      obtain ⟨x, hx⟩ := (hcolExact a α).exact0 yα hyα
      refine ⟨x, fun β => ?_⟩
      have hβ := congrArg
        (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β).symm) p)
        (congrFun hx β)
      change deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β).symm) p
          (deRhamSecRes sX (opensInter_le_of_le (fun _ => inf_le_left) β) p x) =
        deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β).symm) p
          (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β)) p (y α β)) at hβ
      rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply, deRhamSecRes_id,
          LinearMap.id_apply] at hβ
      exact hβ
    choose c hc using hpt
    exact ⟨c, by funext α β; exact hc α β⟩
  · intro a b y hy
    have hpt : ∀ α : Fin (a + 1) → Fin m, ∃ zα : (β : Fin (b + 1) → Fin k) →
        deRhamSec sX (opensInter V α ⊓ opensInter D β) p,
        ∀ β : Fin (b + 2) → Fin k,
          ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (inf_le_inf_left (opensInter V α) (opensInter_le_face D β j)) p
              (zα (β ∘ j.succAbove)) = y α β := by
      intro α
      let colFam : Fin k → X.Opens := fun j => opensInter V α ⊓ D j
      let yα : cechObj sX colFam p (b + 1) := fun β =>
        deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β)) p (y α β)
      have hyα : cechDiff sX colFam p (b + 1) yα = 0 := by
        funext β
        have h0 := congrFun (congrFun hy α) β
        have h1 := congrArg
          (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β)) p) h0
        change _ = deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β)) p 0 at h1
        rw [map_zero] at h1
        change _ = (0 : deRhamSec sX (opensInter colFam β) p)
        rw [← h1]
        change ∑ j : Fin (b + 3), (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (opensInter_le_face colFam β j) p
              (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D (β ∘ j.succAbove))) p
                (y α (β ∘ j.succAbove))) =
          deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β)) p
            (∑ j : Fin (b + 3), (-1 : ℤ) ^ j.1 •
              deRhamSecRes sX (inf_le_inf_left (opensInter V α) (opensInter_le_face D β j)) p
                (y α (β ∘ j.succAbove)))
        simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
      obtain ⟨zα', hzα'⟩ := (hcolExact a α).exactSucc b yα hyα
      refine ⟨fun β =>
        deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β).symm) p (zα' β),
        fun β => ?_⟩
      have hβ := congrArg
        (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β).symm) p)
        (congrFun hzα' β)
      have hβ' : deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β).symm) p
          (cechDiff sX colFam p b zα' β) = y α β := by
        simpa [yα, deRhamSecRes_comp_apply, deRhamSecRes_id] using hβ
      rw [← hβ']
      change ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
          deRhamSecRes sX (inf_le_inf_left (opensInter V α) (opensInter_le_face D β j)) p
            (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D (β ∘ j.succAbove)).symm) p
              (zα' (β ∘ j.succAbove))) =
        deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β).symm) p
          (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (opensInter_le_face colFam β j) p (zα' (β ∘ j.succAbove)))
      simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
    choose z hz using hpt
    exact ⟨z, by funext α β; exact hz α β⟩

/-- If every `D_β` has exact augmented Čech complex for `{V_i ∩ D_β}`, then `pureDoubleCechRowMap`
is a quasi-isomorphism. -/
theorem pureDoubleCechRowMap_isQuasiIso {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (p : ℕ)
    (hrowExact : ∀ (b : ℕ) (β : Fin (b + 1) → Fin k),
      CechAugExact sX (fun i => V i ⊓ opensInter D β) (opensInter D β) (fun _ => inf_le_right) p) :
    (pureDoubleCechRowMap sX V D p).IsQuasiIso := by
  refine (pureDoubleCech sX V D p).augRowToTot_isQuasiIso (cechObj sX D p) (cechDiff sX D p)
    (cechDiff_comp_cechDiff sX D p) (pureDoubleCechAugD sX V D p) _ _ ?_ ?_ ?_
  · intro b c₁ c₂ hEq
    funext β
    refine (hrowExact b β).inj ?_
    funext α
    have h0 := congrFun (congrFun hEq α) β
    have h1 := congrArg
      (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α)) p) h0
    change deRhamSecRes sX _ p (deRhamSecRes sX _ p (c₁ β)) =
      deRhamSecRes sX _ p (deRhamSecRes sX _ p (c₂ β)) at h1
    rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply] at h1
    exact h1
  · intro b y hy
    have hpt : ∀ β : Fin (b + 1) → Fin k, ∃ x : deRhamSec sX (opensInter D β) p,
        ∀ α : Fin 1 → Fin m, deRhamSecRes sX inf_le_right p x = y α β := by
      intro β
      let rowFam : Fin m → X.Opens := fun i => V i ⊓ opensInter D β
      let yβ : cechObj sX rowFam p 0 := fun α =>
        deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α)) p (y α β)
      have hyβ : cechDiff sX rowFam p 0 yβ = 0 := by
        funext α
        have h0 := congrFun (congrFun hy α) β
        have h1 := congrArg
          (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α)) p) h0
        change _ = deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α)) p 0 at h1
        rw [map_zero] at h1
        change _ = (0 : deRhamSec sX (opensInter rowFam α) p)
        rw [← h1]
        change ∑ i : Fin 2, (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (opensInter_le_face rowFam α i) p
              (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) (α ∘ i.succAbove))) p
                (y (α ∘ i.succAbove) β)) =
          deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α)) p
            (∑ i : Fin 2, (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (inf_le_inf_right (opensInter D β) (opensInter_le_face V α i)) p
                (y (α ∘ i.succAbove) β))
        simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
      obtain ⟨x, hx⟩ := (hrowExact b β).exact0 yβ hyβ
      refine ⟨x, fun α => ?_⟩
      have hα := congrArg
        (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α).symm) p)
        (congrFun hx α)
      change deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α).symm) p
          (deRhamSecRes sX (opensInter_le_of_le (fun _ => inf_le_right) α) p x) =
        deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α).symm) p
          (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α)) p (y α β)) at hα
      rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply, deRhamSecRes_id,
          LinearMap.id_apply] at hα
      exact hα
    choose c hc using hpt
    exact ⟨c, by funext α β; exact hc β α⟩
  · intro a b y hy
    have hpt : ∀ β : Fin (b + 1) → Fin k, ∃ zβ : (α : Fin (a + 1) → Fin m) →
        deRhamSec sX (opensInter V α ⊓ opensInter D β) p,
        ∀ α : Fin (a + 2) → Fin m,
          ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (inf_le_inf_right (opensInter D β) (opensInter_le_face V α i)) p
              (zβ (α ∘ i.succAbove)) = y α β := by
      intro β
      let rowFam : Fin m → X.Opens := fun i => V i ⊓ opensInter D β
      let yβ : cechObj sX rowFam p (a + 1) := fun α =>
        deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α)) p (y α β)
      have hyβ : cechDiff sX rowFam p (a + 1) yβ = 0 := by
        funext α
        have h0 := congrFun (congrFun hy α) β
        have h1 := congrArg
          (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α)) p) h0
        change _ = deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α)) p 0 at h1
        rw [map_zero] at h1
        change _ = (0 : deRhamSec sX (opensInter rowFam α) p)
        rw [← h1]
        change ∑ i : Fin (a + 3), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (opensInter_le_face rowFam α i) p
              (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) (α ∘ i.succAbove))) p
                (y (α ∘ i.succAbove) β)) =
          deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α)) p
            (∑ i : Fin (a + 3), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (inf_le_inf_right (opensInter D β) (opensInter_le_face V α i)) p
                (y (α ∘ i.succAbove) β))
        simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
      obtain ⟨zβ', hzβ'⟩ := (hrowExact b β).exactSucc a yβ hyβ
      refine ⟨fun α =>
        deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α).symm) p (zβ' α),
        fun α => ?_⟩
      have hα := congrArg
        (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α).symm) p)
        (congrFun hzβ' α)
      have hα' : deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α).symm) p
          (cechDiff sX rowFam p a zβ' α) = y α β := by
        simpa [yβ, deRhamSecRes_comp_apply, deRhamSecRes_id] using hα
      rw [← hα']
      change ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
          deRhamSecRes sX (inf_le_inf_right (opensInter D β) (opensInter_le_face V α i)) p
            (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) (α ∘ i.succAbove)).symm) p
              (zβ' (α ∘ i.succAbove))) =
        deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α).symm) p
          (∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (opensInter_le_face rowFam α i) p (zβ' (α ∘ i.succAbove)))
      simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
    choose z hz using hpt
    exact ⟨fun α β => z β α, by funext α β; exact hz β α⟩

/-- **General Affine-Cover Exactness:** On a separated `K`-scheme `X`, for any affine open `W`
and ANY finite affine open cover `{V_i}` of `W`, the augmented Čech complex
`0 → Ω^p(W) → C^0(V, Ω^p) → C^1(V, Ω^p) → …` is exact in every degree! -/
theorem cechAugExact_of_affine [X.IsSeparated] {W : X.Opens} (hW : IsAffineOpen W)
    {m : ℕ} (V : Fin m → X.Opens) (hVaff : ∀ i, IsAffineOpen (V i))
    (hcov : ⨆ i : Fin m, V i = W) (p : ℕ) :
    CechAugExact sX V W (fun i => by rw [← hcov]; exact le_iSup V i) p := by
  have hVW : ∀ i, V i ≤ W := fun i => by rw [← hcov]; exact le_iSup V i
  obtain ⟨k, s, ρ, hscov, hsle⟩ := exists_basicOpen_refinement sX hW V hcov
  let D : Fin k → X.Opens := basicOpenFam sX s
  have hDW : ∀ j, D j ≤ W := basicOpenFam_le sX s
  have hcolExact : ∀ (a : ℕ) (α : Fin (a + 1) → Fin m),
      CechAugExact sX (fun j => opensInter V α ⊓ D j) (opensInter V α) (fun _ => inf_le_left) p := by
    intro a α
    have hαAff : IsAffineOpen (opensInter V α) :=
      IsAffineOpen.iInf fun i => hVaff (α i)
    let sα : Fin k → Sec sX (opensInter V α) := fun j =>
      secRes sX (opensInter_le_of_le hVW α) (s j)
    have hEqFam : (fun j => X.basicOpen (secToΓ sX (opensInter V α) (sα j))) =
        (fun j => opensInter V α ⊓ D j) := by
      funext j
      exact Scheme.basicOpen_res X (secToΓ sX W (s j))
        (homOfLE (opensInter_le_of_le hVW α)).op
    have hcovα : ⨆ j : Fin k, X.basicOpen (secToΓ sX (opensInter V α) (sα j)) =
        opensInter V α := by
      rw [hEqFam]
      apply Opens.ext; ext x
      change x ∈ (⨆ j : Fin k, opensInter V α ⊓ D j) ↔ x ∈ opensInter V α
      simp only [Opens.mem_iSup, Opens.mem_inf]
      constructor
      · rintro ⟨j, hx1, _⟩; exact hx1
      · intro hx
        have hDcov : ⨆ j : Fin k, D j = W := hscov
        have hxW : x ∈ ⨆ j : Fin k, D j := by rw [hDcov]; exact opensInter_le_of_le hVW α hx
        rw [Opens.mem_iSup] at hxW
        obtain ⟨j, hj⟩ := hxW
        exact ⟨j, hx, hj⟩
    exact (cechAugExact_of_basicOpen sX hαAff sα hcovα p).congr sX hEqFam
  have hrowExact : ∀ (b : ℕ) (β : Fin (b + 1) → Fin k),
      CechAugExact sX (fun i => V i ⊓ opensInter D β) (opensInter D β) (fun _ => inf_le_right) p := by
    intro b β
    refine cechAugExact_of_split sX (fun i => V i ⊓ opensInter D β) (opensInter D β)
      (fun _ => inf_le_right) (ρ (β 0)) ?_ p
    exact le_inf ((opensInter_le D β 0).trans (hsle (β 0))) (le_refl _)
  have hqisV := pureDoubleCechColMap_isQuasiIso sX V D p hcolExact
  have hqisH := pureDoubleCechRowMap_isQuasiIso sX V D p hrowExact
  have hDexact : CechAugExact sX D W hDW p := cechAugExact_of_basicOpen sX hW s hscov p
  let φV := pureDoubleCechColMap sX V D p
  let φD := pureDoubleCechRowMap sX V D p
  have haug_eq : ∀ x : deRhamSec sX W p,
      φV.f 0 (cechAug sX V W hVW p x) = φD.f 0 (cechAug sX D W hDW p x) := by
    intro x
    funext a b hab
    have hd : a + b = 0 := hab.down
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    funext α β
    change deRhamSecRes sX inf_le_left p
        (deRhamSecRes sX (opensInter_le_of_le hVW α) p x) =
      (-1 : ℤ) ^ (0 * 0) • deRhamSecRes sX inf_le_right p
        (deRhamSecRes sX (opensInter_le_of_le hDW β) p x)
    simp only [mul_zero, pow_zero, one_zsmul, deRhamSecRes_comp_apply]
  refine ⟨?_, ?_, ?_⟩
  · intro x₁ x₂ hEq
    apply hDexact.inj
    have hV0_eq : φV.f 0 (cechAug sX V W hVW p x₁) = φV.f 0 (cechAug sX V W hVW p x₂) :=
      congrArg (φV.f 0) hEq
    rw [haug_eq x₁, haug_eq x₂] at hV0_eq
    have hD_cls :
        φD.mapH 0 (KComplex.mkH (cechCohomComplex sX D p) 0 (cechAug sX D W hDW p x₁)
          (LinearMap.congr_fun (cechDiff_comp_cechAug sX D W hDW p) x₁)) =
        φD.mapH 0 (KComplex.mkH (cechCohomComplex sX D p) 0 (cechAug sX D W hDW p x₂)
          (LinearMap.congr_fun (cechDiff_comp_cechAug sX D W hDW p) x₂)) := by
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext; exact hV0_eq
    have hD_eq := (hqisH 0).1 hD_cls
    have hD_sub := (KComplex.mkH_eq_mkH_iff (cechCohomComplex sX D p) 0 _ _ _ _).mp hD_eq
    obtain ⟨y, hy⟩ := hD_sub
    have hy0 : y = PUnit.unit := rfl
    subst hy0
    have hzero : (cechCohomComplex sX D p).dEq (sub_add_cancel (0 : ℤ) 1) PUnit.unit = 0 := rfl
    rw [hzero] at hy
    exact sub_eq_zero.mp hy.symm
  · intro c hc
    have hc' : (cechCohomComplex sX V p).d 0 c = 0 := hc
    obtain ⟨dcls, hdcls⟩ := (hqisH 0).2 (φV.mapH 0 (KComplex.mkH (cechCohomComplex sX V p) 0 c hc'))
    induction dcls using Submodule.Quotient.induction_on with | H d =>
    obtain ⟨x, hx⟩ := hDexact.exact0 d.1 d.2
    refine ⟨x, ?_⟩
    have hcls :
        φV.mapH 0 (KComplex.mkH (cechCohomComplex sX V p) 0 (cechAug sX V W hVW p x)
          (LinearMap.congr_fun (cechDiff_comp_cechAug sX V W hVW p) x)) =
        φV.mapH 0 (KComplex.mkH (cechCohomComplex sX V p) 0 c hc') := by
      rw [← hdcls]
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext
      change φV.f 0 (cechAug sX V W hVW p x) = φD.f 0 d.1
      rw [haug_eq x]
      exact congrArg (φD.f 0) hx
    have hEq := (hqisV 0).1 hcls
    have hV_sub := (KComplex.mkH_eq_mkH_iff (cechCohomComplex sX V p) 0 _ _ _ _).mp hEq
    obtain ⟨y, hy⟩ := hV_sub
    have hy0 : y = PUnit.unit := rfl
    subst hy0
    have hzero : (cechCohomComplex sX V p).dEq (sub_add_cancel (0 : ℤ) 1) PUnit.unit = 0 := rfl
    rw [hzero] at hy
    exact sub_eq_zero.mp hy.symm
  · intro q c hc
    have hDvanish : Subsingleton ((cechCohomComplex sX D p).H (Int.ofNat (q + 1))) := by
      rw [KComplex.H_subsingleton_iff]
      intro d hd
      obtain ⟨b, hb⟩ := hDexact.exactSucc q d hd
      exact (KComplex.mem_boundaries_succ_iff (cechCohomComplex sX D p) q d).mpr ⟨b, hb⟩
    have hBvanish : Subsingleton ((pureDoubleCech sX V D p).tot.H (Int.ofNat (q + 1))) :=
      @Equiv.subsingleton _ _ (hqisH.equiv (Int.ofNat (q + 1))).symm.toEquiv hDvanish
    have hVvanish : Subsingleton ((cechCohomComplex sX V p).H (Int.ofNat (q + 1))) :=
      @Equiv.subsingleton _ _ (hqisV.equiv (Int.ofNat (q + 1))).toEquiv hBvanish
    have hmem : c ∈ (cechCohomComplex sX V p).boundaries (Int.ofNat (q + 1)) :=
      (KComplex.H_subsingleton_iff (cechCohomComplex sX V p) (Int.ofNat (q + 1))).mp hVvanish hc
    exact (KComplex.mem_boundaries_succ_iff (cechCohomComplex sX V p) q c).mp hmem

end CechExactProof

end HodgeComputer.CechDeRham

end

universe u

theorem solution : HodgeComputer.CechDeRham.LocalTheorems.{u} where
  cechAugExact_of_split := @HodgeComputer.CechDeRham.cechAugExact_of_split.{u}
  pureDoubleCechColMap_isQuasiIso := @HodgeComputer.CechDeRham.pureDoubleCechColMap_isQuasiIso.{u}
  pureDoubleCechRowMap_isQuasiIso := @HodgeComputer.CechDeRham.pureDoubleCechRowMap_isQuasiIso.{u}
  cechAugExact_of_affine := @HodgeComputer.CechDeRham.cechAugExact_of_affine.{u}
