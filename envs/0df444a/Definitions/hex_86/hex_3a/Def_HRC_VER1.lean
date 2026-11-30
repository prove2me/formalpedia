-- Prove2me | Definitions.hex_86.hex_3a.Def_HRC_VER1
-- name    : HRC_VER1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T16:14:56.469599+00:00
-- url     : https://prove2.me/theorems/863a179a-2953-5a97-9192-458a430ad5c3
-- title:
--   Hypergraph recovery library, part VER1 (capped-cut verifier)
-- statement:
--   Part `HRC_VER1` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   **Component VER (capped-cut verifier).** This part contains modules of a component that, as a whole (possibly spread over several parts), provides the following. The certified capped-cut verifier of Lemma E.1: polynomial fingerprints, the cancellation identity, the verifier check, a nonzero crossing moment (Lemma 3.2), a block Schwartz–Zippel lemma for near-uniform coins, the probability bounds, explicit prime-range parameters, and the Boolean degree of the measured polynomials.
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.VER.Affine`: VER/Affine — the error fingerprint is affine in each parameter block
--
--   - `Solutions.VER.Prob`: VER/Prob — Lemma E.1 probability bounds
--
--   - `Solutions.VER.Param`: VER/Param — an explicit prime-range parameter `P` for `T` queries and target error `1/N`
--
--   - `Solutions.VER.Deg`: VER/Deg — `P_v` has Boolean degree `≤ q`, so its registers are measurable from `q`-fragments
--
--   It builds on the parts `HRC_ALG1`, `HRC_MEAS1`, `HRC_PR1`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf; Appendix E, Lemma E.1

import Definitions.hex_4e.hex_e4.Def_HRC_ALG1
import Definitions.hex_33.hex_7e.Def_HRC_MEAS1
import Definitions.hex_3f.hex_6a.Def_HRC_PR1

section
namespace HypRecov.VER
open HypRecov.ALG
variable {F : Type} [CommRing F] {n q : ℕ}
def ext (n q : ℕ) (θ : Fin q → Fin (n + 1) → F) : ℕ → ℕ → F :=
  fun t j => if h : t < q ∧ j < n + 1 then θ ⟨t, h.1⟩ ⟨j, h.2⟩ else 0
def Indep (t : Fin q) (f : (Fin q → Fin (n + 1) → F) → F) : Prop :=
  ∀ θ x, f (Function.update θ t x) = f θ
section closure
variable {t : Fin q} {f g : (Fin q → Fin (n + 1) → F) → F}
theorem Indep.affIn (h : Indep t f) : AffIn t f :=
  ⟨f, fun _ _ => 0, fun θ x => by simp [h θ x]⟩
theorem indep_const (c : F) : Indep (n := n) t (fun _ => c) := fun _ _ => rfl
theorem Indep.add (hf : Indep t f) (hg : Indep t g) : Indep t (fun θ => f θ + g θ) :=
  fun θ x => by simp only [hf θ x, hg θ x]
theorem Indep.sub (hf : Indep t f) (hg : Indep t g) : Indep t (fun θ => f θ - g θ) :=
  fun θ x => by simp only [hf θ x, hg θ x]
theorem Indep.mul (hf : Indep t f) (hg : Indep t g) : Indep t (fun θ => f θ * g θ) :=
  fun θ x => by simp only [hf θ x, hg θ x]
theorem indep_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin q → Fin (n + 1) → F) → F)
    (h : ∀ i ∈ s, Indep t (f i)) : Indep t (fun θ => ∑ i ∈ s, f i θ) :=
  fun θ x => Finset.sum_congr rfl (fun i hi => h i hi θ x)
theorem indep_prod {ι : Type*} (s : Finset ι) (f : ι → (Fin q → Fin (n + 1) → F) → F)
    (h : ∀ i ∈ s, Indep t (f i)) : Indep t (fun θ => ∏ i ∈ s, f i θ) :=
  fun θ x => Finset.prod_congr rfl (fun i hi => h i hi θ x)
theorem AffIn.add (hf : AffIn t f) (hg : AffIn t g) : AffIn t (fun θ => f θ + g θ) := by
  obtain ⟨α, β, h⟩ := hf; obtain ⟨α', β', h'⟩ := hg
  refine ⟨fun θ => α θ + α' θ, fun θ j => β θ j + β' θ j, fun θ x => ?_⟩
  simp only [h, h', add_mul, Finset.sum_add_distrib]; ring
theorem AffIn.neg (hf : AffIn t f) : AffIn t (fun θ => - f θ) := by
  obtain ⟨α, β, h⟩ := hf
  refine ⟨fun θ => - α θ, fun θ j => - β θ j, fun θ x => ?_⟩
  simp only [h, neg_mul, Finset.sum_neg_distrib]; ring
theorem AffIn.sub (hf : AffIn t f) (hg : AffIn t g) : AffIn t (fun θ => f θ - g θ) := by
  have := hf.add hg.neg
  simpa only [sub_eq_add_neg] using this
theorem AffIn.mul_indep (hf : AffIn t f) (hg : Indep t g) : AffIn t (fun θ => f θ * g θ) := by
  obtain ⟨α, β, h⟩ := hf
  refine ⟨fun θ => α θ * g θ, fun θ j => β θ j * g θ, fun θ x => ?_⟩
  simp only [h, hg θ x, add_mul, Finset.sum_mul]
  congr 1; apply Finset.sum_congr rfl; intro j _; ring
theorem Indep.mul_affIn (hf : Indep t f) (hg : AffIn t g) : AffIn t (fun θ => f θ * g θ) := by
  have := hg.mul_indep hf
  simpa only [mul_comm] using this
theorem affIn_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → (Fin q → Fin (n + 1) → F) → F)
    (h : ∀ i ∈ s, AffIn t (f i)) : AffIn t (fun θ => ∑ i ∈ s, f i θ) := by
  induction s using Finset.induction_on with
  | empty => simpa using (indep_const (n := n) (t := t) (0 : F)).affIn
  | insert a s ha ih =>
    have h1 := (h a (Finset.mem_insert_self a s)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))
    simpa only [Finset.sum_insert ha] using h1
end closure
theorem coord_indep (t0 : Fin q) (t j : ℕ) (ht : t ≠ t0.val) :
    Indep (F := F) t0 (fun θ => ext n q θ t j) := by
  intro θ x
  unfold ext
  split_ifs with h
  · have hne : (⟨t, h.1⟩ : Fin q) ≠ t0 := fun h' => ht (by rw [← h'])
    simp [Function.update_of_ne hne]
  · rfl
theorem coord_affIn (t0 : Fin q) (t j : ℕ) : AffIn (F := F) t0 (fun θ => ext n q θ t j) := by
  by_cases ht : t = t0.val
  · by_cases hj : j < n + 1
    · refine ⟨fun _ => 0, fun _ j' => if j' = ⟨j, hj⟩ then 1 else 0, fun θ x => ?_⟩
      subst ht
      simp [ext, hj, t0.2]
    · apply Indep.affIn
      intro θ x; simp [ext, hj]
  · exact (coord_indep t0 t j ht).affIn
theorem sF_affIn (t0 : Fin q) (t : ℕ) (X : Finset (Fin n)) :
    AffIn (F := F) t0 (fun θ => sF (ext n q θ) t X) :=
  affIn_sum X _ (fun w _ => coord_affIn t0 t w.val)
theorem sF_indep (t0 : Fin q) (t : ℕ) (ht : t ≠ t0.val) (X : Finset (Fin n)) :
    Indep (F := F) t0 (fun θ => sF (ext n q θ) t X) :=
  indep_sum X _ (fun w _ => coord_indep t0 t w.val ht)
theorem affF_affIn (t0 : Fin q) (i : ℕ) (X : Finset (Fin n)) :
    AffIn (F := F) t0 (fun θ => affF (ext n q θ) n i X) :=
  (coord_affIn t0 (i + 2) n).add (sF_affIn t0 (i + 2) X)
theorem affF_indep (t0 : Fin q) (i : ℕ) (hi : i + 2 ≠ t0.val) (X : Finset (Fin n)) :
    Indep (F := F) t0 (fun θ => affF (ext n q θ) n i X) :=
  (coord_indep t0 (i + 2) n hi).add (sF_indep t0 (i + 2) hi X)
theorem prodAffF_affIn (t0 : Fin q) (X : Finset (Fin n)) :
    AffIn (F := F) t0 (fun θ => prodAffF (ext n q θ) n q X) := by
  unfold prodAffF
  by_cases h : ∃ i0 ∈ Finset.range (q - 2), i0 + 2 = t0.val
  · obtain ⟨i0, hi0, hi0t⟩ := h
    have hrest : Indep (F := F) t0
        (fun θ => ∏ i ∈ (Finset.range (q - 2)).erase i0, affF (ext n q θ) n i X) :=
      indep_prod _ _ (fun i hi => affF_indep t0 i (by
        intro h'; exact (Finset.mem_erase.1 hi).1 (by omega)) X)
    have := (affF_affIn (F := F) t0 i0 X).mul_indep hrest
    have heq : (fun θ : Fin q → Fin (n + 1) → F => ∏ i ∈ Finset.range (q - 2), affF (ext n q θ) n i X) =
        (fun θ => affF (ext n q θ) n i0 X * ∏ i ∈ (Finset.range (q - 2)).erase i0, affF (ext n q θ) n i X) :=
      funext fun θ => (Finset.mul_prod_erase _ (fun i => affF (ext n q θ) n i X) hi0).symm
    rw [heq]; exact this
  · push Not at h
    exact (indep_prod _ _ (fun i hi => affF_indep t0 i (h i hi) X)).affIn
theorem prodAffF_indep (t0 : Fin q) (ht : t0.val < 2) (X : Finset (Fin n)) :
    Indep (F := F) t0 (fun θ => prodAffF (ext n q θ) n q X) :=
  indep_prod _ _ (fun i _ => affF_indep t0 i (by omega) X)
def brk (th : ℕ → ℕ → F) (S e : Finset (Fin n)) : F :=
  sF th 0 (e ∩ S) * sF th 1 (e \ S) - sF th 1 (e ∩ S) * sF th 0 (e \ S)
theorem brk_indep (t0 : Fin q) (ht : 2 ≤ t0.val) (S e : Finset (Fin n)) :
    Indep (F := F) t0 (fun θ => brk (ext n q θ) S e) :=
  ((sF_indep (F := F) t0 0 (by omega) _).mul (sF_indep t0 1 (by omega) _)).sub
    ((sF_indep t0 1 (by omega) _).mul (sF_indep t0 0 (by omega) _))
theorem brk_affIn (t0 : Fin q) (S e : Finset (Fin n)) :
    AffIn (F := F) t0 (fun θ => brk (ext n q θ) S e) := by
  unfold brk
  by_cases h0 : t0.val = 0
  · exact ((sF_affIn t0 0 _).mul_indep (sF_indep t0 1 (by omega) _)).sub
      ((sF_indep t0 1 (by omega) _).mul_affIn (sF_affIn t0 0 _))
  · by_cases h1 : t0.val = 1
    · exact ((sF_indep t0 0 (by omega) _).mul_affIn (sF_affIn t0 1 _)).sub
        ((sF_affIn t0 1 _).mul_indep (sF_indep t0 0 (by omega) _))
    · exact (brk_indep t0 (by omega) S e).affIn
theorem QF_affIn (t0 : Fin q) (S e : Finset (Fin n)) :
    AffIn (F := F) t0 (fun θ => QF (ext n q θ) q S e) := by
  have hQ : ∀ θ : Fin q → Fin (n + 1) → F, QF (ext n q θ) q S e = brk (ext n q θ) S e * prodAffF (ext n q θ) n q e :=
    fun θ => QF_eq _ q S e
  simp only [hQ]
  by_cases ht : t0.val < 2
  · exact (brk_affIn t0 S e).mul_indep (prodAffF_indep t0 ht e)
  · exact (brk_indep t0 (by omega) S e).mul_affIn (prodAffF_affIn t0 e)
theorem errF_affIn (t0 : Fin q) (E : Finset (Finset (Fin n))) (S : Finset (Fin n))
    (D : Finset (Finset (Fin n))) : AffIn (F := F) t0 (fun θ => errF (ext n q θ) q E S D) := by
  unfold errF
  exact (affIn_sum _ _ (fun e _ => QF_affIn t0 S e)).sub (affIn_sum _ _ (fun e _ => QF_affIn t0 S e))
theorem sF_congr {th th' : ℕ → ℕ → F} {t : ℕ} (h : ∀ j < n + 1, th t j = th' t j)
    (X : Finset (Fin n)) : sF th t X = sF th' t X :=
  Finset.sum_congr rfl (fun w _ => h w.val (by omega))
theorem QF_congr {th th' : ℕ → ℕ → F} (hq : 2 ≤ q) (h : ∀ t < q, ∀ j < n + 1, th t j = th' t j)
    (S e : Finset (Fin n)) : QF th q S e = QF th' q S e := by
  rw [QF_eq, QF_eq]
  have h0 := sF_congr (h 0 (by omega)); have h1 := sF_congr (h 1 (by omega))
  have hp : prodAffF th n q e = prodAffF th' n q e := by
    unfold prodAffF affF
    apply Finset.prod_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [h (i + 2) (by omega) n (by omega), sF_congr (h (i + 2) (by omega))]
  rw [h0, h0, h1, h1, hp]
theorem errF_congr {th th' : ℕ → ℕ → F} (hq : 2 ≤ q) (h : ∀ t < q, ∀ j < n + 1, th t j = th' t j)
    (E : Finset (Finset (Fin n))) (S : Finset (Fin n)) (D : Finset (Finset (Fin n))) :
    errF th q E S D = errF th' q E S D := by
  unfold errF; simp only [QF_congr hq h]
theorem ext_restrict (th : ℕ → ℕ → F) :
    ∀ t < q, ∀ j < n + 1, ext n q (fun t j => th t.val j.val) t j = th t j := by
  intro t ht j hj; simp [ext, ht, hj]
end HypRecov.VER

end
section
open PunctSketch
namespace HypRecov.VER
open HypRecov.ALG HypRecov.PR
def decZ (p W : ℕ) (y : Fin W → Fin 2) : ZMod p := ((natOfBits (bitsOf y) : ℕ) : ZMod p)
theorem coinProb_decZ_le (p W : ℕ) (hp : 1 ≤ p) (hpW : p ≤ 2 ^ W) (x : ZMod p) :
    coinProb (fun y : Fin W → Fin 2 => decZ p W y = x) ≤ 2 / p := by
  classical
  haveI : NeZero p := ⟨by omega⟩
  have hiff : ∀ v : ℕ, ((v : ZMod p) = x) ↔ v % p = x.val := by
    intro v
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (ZMod.val_lt x)]
  have h1 : coinProb (fun y : Fin W → Fin 2 => decZ p W y = x)
      = coinProb (fun y : Fin W → Fin 2 => (fun v => v % p = x.val) (natOfBits (bitsOf y))) :=
    PR.coinProb_congr (fun y => hiff _)
  rw [h1, coinProb_bits W (fun v => v % p = x.val)]
  set N := 2 ^ W
  have hc := card_range_mod_eq_le N p x.val (by omega)
  have hNc : ((N : ℕ) : ℝ) = (2 : ℝ) ^ W := by simp [N]
  rw [← hNc]
  have hN : (0 : ℝ) < N := by positivity
  have hpr : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hdiv : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := Nat.cast_div_le
  have h1' : (1 : ℝ) ≤ (N : ℝ) / p := by
    rw [le_div_iff₀ hpr, one_mul]; exact_mod_cast hpW
  rw [div_le_div_iff₀ hN hpr]
  have hc' : (((Finset.range N).filter (fun v => v % p = x.val)).card : ℝ) ≤ 2 * ((N : ℝ) / p) := by
    calc _ ≤ ((N / p + 1 : ℕ) : ℝ) := by exact_mod_cast hc
      _ ≤ _ := by push_cast; linarith
  calc _ ≤ 2 * ((N : ℝ) / p) * p := mul_le_mul_of_nonneg_right hc' hpr.le
    _ = 2 * N := by field_simp
abbrev VCoins (n q P s : ℕ) : Type :=
  (Fin (primeTrials P s) → Fin (primeBits P) → Fin 2) × (Fin q → Fin (n + 1) → Fin (lenP P) → Fin 2)
def vPrime (P s : ℕ) (ω1 : Fin (primeTrials P s) → Fin (primeBits P) → Fin 2) : ℕ :=
  pickPrime P (primeBits P) (primeTrials P s) ω1
def vTable (n q P p : ℕ) (ω2 : Fin q → Fin (n + 1) → Fin (lenP P) → Fin 2) : ℕ → ℕ → ZMod p :=
  ext n q (fun t j => decZ p (lenP P) (ω2 t j))
def idealAns (n r K : ℕ) (E : Finset (Finset (Fin n))) (S : List ℕ) (D : List (List ℕ)) : Bool :=
  wfS n S && wfProp n r K S D && decide (toFam n D = bdry E (toFS n S))
theorem verifyL_of_idealAns {F : Type} [CommRing F] [DecidableEq F] (th : ℕ → ℕ → F) {n q r K : ℕ}
    {E : Finset (Finset (Fin n))} {regs : List F} (hregs : RegsOf th q E regs) {S : List ℕ}
    {D : List (List ℕ)} (h : idealAns n r K E S D = true) : verifyL th n q r K regs S D = true := by
  simp only [idealAns, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [verifyL_iff th hregs h.1.1 h.1.2, errF, h.2, sub_self]
theorem verifyL_ne_ideal {F : Type} [CommRing F] [DecidableEq F] (th : ℕ → ℕ → F) {n q r K : ℕ}
    {E : Finset (Finset (Fin n))} {regs : List F} (hregs : RegsOf th q E regs) {S : List ℕ}
    {D : List (List ℕ)} (h : verifyL th n q r K regs S D ≠ idealAns n r K E S D) :
    wfS n S = true ∧ wfProp n r K S D = true ∧ toFam n D ≠ bdry E (toFS n S) ∧
      errF th q E (toFS n S) (toFam n D) = 0 := by
  by_cases hI : idealAns n r K E S D = true
  · exact absurd (by rw [hI]; exact verifyL_of_idealAns th hregs hI) h
  · have hV : verifyL th n q r K regs S D = true := by
      cases hv : verifyL th n q r K regs S D
      · rw [hv] at h; simp only [Bool.not_eq_true] at hI; rw [hI] at h; exact absurd rfl h
      · rfl
    obtain ⟨h1, h2, h3⟩ := verifyL_sound th hregs hV
    refine ⟨h1, h2, fun heq => hI ?_, h3⟩
    simp [idealAns, h1, h2, heq]
def momBits (n K : ℕ) : ℕ := n + Nat.log 2 K + 1
theorem verifyL_ne_ideal_prob (n r K P s : ℕ) (hr : 2 ≤ r) (hK1 : 1 ≤ K) (hP : 2 ^ 20 ≤ P)
    (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r) (S : List ℕ) (D : List (List ℕ))
    (regs : ∀ ω : VCoins n (qOf r K) P s, List (ZMod (vPrime P s ω.1)))
    (hregs : ∀ ω : VCoins n (qOf r K) P s,
      RegsOf (vTable n (qOf r K) P (vPrime P s ω.1) ω.2) (qOf r K) E (regs ω)) :
    coinProb (fun ω : VCoins n (qOf r K) P s =>
        verifyL (vTable n (qOf r K) P (vPrime P s ω.1) ω.2) n (qOf r K) r K (regs ω) S D
          ≠ idealAns n r K E S D)
      ≤ primeTrials P s * (momBits n K * (2 / (3 * P))) + (1 / 2) ^ s + qOf r K * (2 / P) := by
  classical
  have hq2 : 2 ≤ qOf r K := two_le_qOf hr hK1
  have hP1 : 1 ≤ P := le_trans (Nat.one_le_two_pow) hP
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP1
  have hnn : 0 ≤ primeTrials P s * (momBits n K * (2 / (3 * P : ℝ))) + (1 / 2 : ℝ) ^ s := by positivity
  have hδ : (0 : ℝ) ≤ qOf r K * (2 / P) := by positivity
  by_cases hw : wfS n S = true ∧ wfProp n r K S D = true ∧ toFam n D ≠ bdry E (toFS n S)
  swap
  · refine le_trans (le_of_eq (PR.coinProb_eq_zero_of_forall ?_)) (by linarith)
    intro ω hω
    obtain ⟨h1, h2, h3, -⟩ := verifyL_ne_ideal _ (hregs ω) hω
    exact hw ⟨h1, h2, h3⟩
  obtain ⟨hS, hD, hne⟩ := hw
  set S' := toFS n S
  set Dset := toFam n D
  have hSr := rep_of_wfS hS
  obtain ⟨-, -, hDs, hDK⟩ := wfProp_spec hSr hD
  obtain ⟨B, hBc, hBq, hmom⟩ := exists_moment hr hK1 hE hDs hDK hne
  set c := mom E Dset S' B
  obtain ⟨u, hu⟩ := hBc.1
  obtain ⟨v, hv⟩ := hBc.2
  rw [Finset.mem_inter] at hu
  rw [Finset.mem_sdiff] at hv
  have hfib := coinProb_prod_le
    (fun ω : VCoins n (qOf r K) P s =>
      verifyL (vTable n (qOf r K) P (vPrime P s ω.1) ω.2) n (qOf r K) r K (regs ω) S D
        ≠ idealAns n r K E S D)
    (fun ω1 => ((vPrime P s ω1 : ℕ) : ℤ) ∣ c) (qOf r K * (2 / P)) hδ ?_
  · refine hfib.trans ?_
    have hbad := coinProb_pickPrime_bad_le' P s hP (fun x => (x : ℤ) ∣ c)
      (c.natAbs.primeFactors.filter (P ≤ ·)) (by
        intro x hx hxp hxP _
        exact Finset.mem_filter.2 ⟨mem_primeFactors_of_dvd c hmom x hxp hx, hxP⟩)
    have hcard := card_primeFactors_ge_lt c hmom (momBits n K) P (by omega)
      (natAbs_mom_lt hDK)
    have hcard' : ((c.natAbs.primeFactors.filter (P ≤ ·)).card : ℝ) ≤ momBits n K := by
      exact_mod_cast hcard.le
    have : primeTrials P s * (((c.natAbs.primeFactors.filter (P ≤ ·)).card : ℝ) * (2 / (3 * P)))
        ≤ primeTrials P s * (momBits n K * (2 / (3 * P))) := by gcongr
    simp only [vPrime] at hbad ⊢
    linarith
  · intro ω1 hnd
    have : Fact (vPrime P s ω1).Prime := ⟨pickPrime_prime _ _ _ _⟩
    have hpm : P ≤ vPrime P s ω1 ∧ vPrime P s ω1 < 4 * P :=
      pickPrime_mem P (primeBits P) (primeTrials P s) hP1 ω1
    have hpP : P ≤ vPrime P s ω1 := hpm.1
    have hpW : vPrime P s ω1 ≤ 2 ^ lenP P := by have := lenP_spec P; omega
    have hpr : (0 : ℝ) < vPrime P s ω1 := by exact_mod_cast (show 0 < vPrime P s ω1 by omega)
    let Φ : (Fin (qOf r K) → Fin (n + 1) → ZMod (vPrime P s ω1)) → ZMod (vPrime P s ω1) :=
      fun θ => errF (ext n (qOf r K) θ) (qOf r K) E S' Dset
    have hθs : Φ (fun t j => thStar (F := ZMod (vPrime P s ω1)) n u v (B \ {u, v}).toList t.val j.val)
        ≠ 0 := by
      simp only [Φ]
      rw [errF_congr hq2 (ext_restrict _), errF_thStar hu.1 hu.2 hv.1 hv.2 hBq]
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hnd
    have hsz := coinProb_blocks_zero (decZ (vPrime P s ω1) (lenP P)) (2 / (vPrime P s ω1 : ℝ))
      (by positivity) (coinProb_decZ_le (vPrime P s ω1) (lenP P) (by omega) hpW) Φ (fun t => errF_affIn t E S' Dset) _ hθs
    refine le_trans (PR.coinProb_mono ?_) (hsz.trans ?_)
    · intro ω2 hω
      have h' := verifyL_ne_ideal (vTable n (qOf r K) P (vPrime P s ω1) ω2) (hregs (ω1, ω2)) hω
      exact h'.2.2.2
    · have : (2 : ℝ) / (vPrime P s ω1 : ℝ) ≤ 2 / P := by
        apply div_le_div_of_nonneg_left (by norm_num) hPr; exact_mod_cast hpP
      gcongr
noncomputable def δ (n r K P : ℕ) : ℝ :=
  primeTrials P (lenP P) * (momBits n K * (2 / (3 * P))) + 1 / P + qOf r K * (2 / P)
theorem verifyL_ne_ideal_prob_lenP (n r K P : ℕ) (hr : 2 ≤ r) (hK1 : 1 ≤ K) (hP : 2 ^ 20 ≤ P)
    (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r) (S : List ℕ) (D : List (List ℕ))
    (regs : ∀ ω : VCoins n (qOf r K) P (lenP P), List (ZMod (vPrime P (lenP P) ω.1)))
    (hregs : ∀ ω : VCoins n (qOf r K) P (lenP P),
      RegsOf (vTable n (qOf r K) P (vPrime P (lenP P) ω.1) ω.2) (qOf r K) E (regs ω)) :
    coinProb (fun ω : VCoins n (qOf r K) P (lenP P) =>
        verifyL (vTable n (qOf r K) P (vPrime P (lenP P) ω.1) ω.2) n (qOf r K) r K (regs ω) S D
          ≠ idealAns n r K E S D) ≤ δ n r K P := by
  have h := verifyL_ne_ideal_prob n r K P (lenP P) hr hK1 hP E hE S D regs hregs
  have h2 := half_pow_lenP_le P (le_trans Nat.one_le_two_pow hP)
  unfold δ; linarith
theorem verifyL_list_prob (n r K P : ℕ) (hr : 2 ≤ r) (hK1 : 1 ≤ K) (hP : 2 ^ 20 ≤ P)
    (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r) (Qs : List (List ℕ × List (List ℕ)))
    (regs : ∀ ω : VCoins n (qOf r K) P (lenP P), List (ZMod (vPrime P (lenP P) ω.1)))
    (hregs : ∀ ω : VCoins n (qOf r K) P (lenP P),
      RegsOf (vTable n (qOf r K) P (vPrime P (lenP P) ω.1) ω.2) (qOf r K) E (regs ω)) :
    coinProb (fun ω : VCoins n (qOf r K) P (lenP P) => ∃ Q ∈ Qs,
        verifyL (vTable n (qOf r K) P (vPrime P (lenP P) ω.1) ω.2) n (qOf r K) r K (regs ω) Q.1 Q.2
          ≠ idealAns n r K E Q.1 Q.2) ≤ Qs.length * δ n r K P := by
  induction Qs with
  | nil => simp [PR.coinProb_false]
  | cons Q Qs ih =>
    have h1 := verifyL_ne_ideal_prob_lenP n r K P hr hK1 hP E hE Q.1 Q.2 regs hregs
    calc _ ≤ coinProb (fun ω : VCoins n (qOf r K) P (lenP P) =>
            verifyL (vTable n (qOf r K) P (vPrime P (lenP P) ω.1) ω.2) n (qOf r K) r K (regs ω) Q.1 Q.2
              ≠ idealAns n r K E Q.1 Q.2) +
          coinProb (fun ω : VCoins n (qOf r K) P (lenP P) => ∃ Q ∈ Qs,
            verifyL (vTable n (qOf r K) P (vPrime P (lenP P) ω.1) ω.2) n (qOf r K) r K (regs ω) Q.1 Q.2
              ≠ idealAns n r K E Q.1 Q.2) := by
          refine le_trans (PR.coinProb_mono ?_) (PR.coinProb_or_le _ _)
          intro ω hω
          simp only [List.mem_cons, exists_eq_or_imp] at hω
          exact hω
      _ ≤ δ n r K P + Qs.length * δ n r K P := add_le_add h1 ih
      _ = _ := by simp; ring
end HypRecov.VER

end
section
namespace HypRecov.VER
open HypRecov.PR
def Yv (n r K T N : ℕ) : ℕ := N * T * (4 * momBits n K + 1 + 2 * r) + r
def Pver (n r K T N : ℕ) : ℕ := 2 ^ (2 * (Nat.log 2 (Yv n r K T N) + 1) + 20)
theorem sq_le_two_pow (j : ℕ) : (2 * j + 23) ^ 2 ≤ 2 ^ (j + 20) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have h2 : 2 ^ (j + 1 + 20) = 2 * 2 ^ (j + 20) := by ring
    have h3 : (2 * (j + 1) + 23) ^ 2 ≤ 2 * (2 * j + 23) ^ 2 := by
      ring_nf; nlinarith [Nat.zero_le (j * j)]
    rw [h2]; omega
theorem lenP_two_pow (m : ℕ) : lenP (2 ^ m) = m + 3 := by
  unfold lenP
  rw [show 4 * 2 ^ m = 2 ^ (m + 2) by ring, Nat.log_pow (by norm_num)]
theorem two_pow_20_le_Pver (n r K T N : ℕ) : 2 ^ 20 ≤ Pver n r K T N :=
  Nat.pow_le_pow_right (by norm_num) (by omega)
theorem Yv_lt (n r K T N : ℕ) : Yv n r K T N < 2 ^ (Nat.log 2 (Yv n r K T N) + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) _
theorem r_lt_Pver (n r K T N : ℕ) : r < Pver n r K T N := by
  have h1 := Yv_lt n r K T N
  have h2 : r ≤ Yv n r K T N := by unfold Yv; omega
  have h3 : 2 ^ (Nat.log 2 (Yv n r K T N) + 1) ≤ Pver n r K T N :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega
theorem Pver_le (n r K T N : ℕ) : Pver n r K T N ≤ 2 ^ 22 * (Yv n r K T N + 1) ^ 2 := by
  set Y := Yv n r K T N
  have h : 2 ^ Nat.log 2 Y ≤ Y + 1 := by
    rcases Nat.eq_zero_or_pos Y with h0 | h0
    · rw [h0]; simp
    · exact (Nat.pow_log_le_self 2 (by omega)).trans (by omega)
  unfold Pver
  rw [show 2 * (Nat.log 2 Y + 1) + 20 = 22 + Nat.log 2 Y * 2 by ring, pow_add, pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
theorem key_arith0 (m L q r T N : ℕ) (hm : 1 ≤ m) (hq : q ≤ r) :
    T * N * (4 * m * L + 1 + 2 * q) ≤ T * N * (m * (4 * L + 1 + 2 * r)) := by
  apply Nat.mul_le_mul_left
  have h := Nat.mul_le_mul hm hq
  nlinarith
theorem key_arith (Y j T N L q r : ℕ) (hY : Y < 2 ^ j) (hY' : N * T * (4 * L + 1 + 2 * r) ≤ Y)
    (hq : q ≤ r) :
    T * N * (4 * (2 * j + 23) * (2 * j + 23) * L + 1 + 2 * q) ≤ 2 ^ (2 * j + 20) := by
  have hsq := sq_le_two_pow j
  have hl : 1 ≤ (2 * j + 23) * (2 * j + 23) :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  calc T * N * (4 * (2 * j + 23) * (2 * j + 23) * L + 1 + 2 * q)
      = T * N * (4 * ((2 * j + 23) * (2 * j + 23)) * L + 1 + 2 * q) := by ring
    _ ≤ T * N * ((2 * j + 23) * (2 * j + 23) * (4 * L + 1 + 2 * r)) := key_arith0 _ L q r T N hl hq
    _ = (2 * j + 23) * (2 * j + 23) * (N * T * (4 * L + 1 + 2 * r)) := by ring
    _ ≤ (2 * j + 23) * (2 * j + 23) * Y := Nat.mul_le_mul_left _ hY'
    _ ≤ (2 * j + 23) * (2 * j + 23) * 2 ^ j := Nat.mul_le_mul_left _ hY.le
    _ = (2 * j + 23) ^ 2 * 2 ^ j := by ring
    _ ≤ 2 ^ (j + 20) * 2 ^ j := Nat.mul_le_mul_right _ hsq
    _ = 2 ^ (2 * j + 20) := by rw [← pow_add]; congr 1; ring
theorem Pver_key (n r K T N : ℕ) :
    T * N * (4 * lenP (Pver n r K T N) * lenP (Pver n r K T N) * momBits n K + 1 + 2 * qOf r K)
      ≤ Pver n r K T N := by
  have hl : lenP (Pver n r K T N) = 2 * (Nat.log 2 (Yv n r K T N) + 1) + 23 := by
    unfold Pver; rw [lenP_two_pow]
  rw [hl]
  unfold Pver
  apply key_arith (Yv n r K T N) _ T N (momBits n K) (qOf r K) r (Yv_lt n r K T N) _ (qOf_le r K)
  unfold Yv; omega
theorem δ_mul_eq (n r K P : ℕ) (hP : 1 ≤ P) :
    δ n r K P = (4 * lenP P * lenP P * momBits n K + 1 + 2 * qOf r K : ℕ) / (P : ℝ) := by
  have hPr : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold δ primeTrials
  push_cast
  field_simp
  ring
theorem T_mul_δ_Pver_le (n r K T N : ℕ) (hN : 1 ≤ N) :
    (T : ℝ) * δ n r K (Pver n r K T N) ≤ 1 / N := by
  have hP1 : 1 ≤ Pver n r K T N := le_trans Nat.one_le_two_pow (two_pow_20_le_Pver n r K T N)
  have hPr : (0 : ℝ) < Pver n r K T N := by exact_mod_cast hP1
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [δ_mul_eq n r K _ hP1, mul_div_assoc', div_le_div_iff₀ hPr hNr, one_mul]
  have := Pver_key n r K T N
  have h : ((T * N * (4 * lenP (Pver n r K T N) * lenP (Pver n r K T N) * momBits n K + 1 +
      2 * qOf r K) : ℕ) : ℝ) ≤ (Pver n r K T N : ℝ) := by exact_mod_cast this
  push_cast at h ⊢
  linarith
theorem δ_nonneg (n r K P : ℕ) : 0 ≤ δ n r K P := by unfold δ; positivity
theorem verifyL_list_prob_Pver (n r K T N P : ℕ) (hPdef : P = Pver n r K T N) (hr : 2 ≤ r)
    (hK1 : 1 ≤ K) (hN : 1 ≤ N)
    (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r) (Qs : List (List ℕ × List (List ℕ)))
    (hT : Qs.length ≤ T)
    (regs : ∀ ω : VCoins n (qOf r K) P (lenP P), List (ZMod (vPrime P (lenP P) ω.1)))
    (hregs : ∀ ω : VCoins n (qOf r K) P (lenP P),
      RegsOf (vTable n (qOf r K) P (vPrime P (lenP P) ω.1) ω.2) (qOf r K) E (regs ω)) :
    PunctSketch.coinProb (fun ω : VCoins n (qOf r K) P (lenP P) => ∃ Q ∈ Qs,
        verifyL (vTable n (qOf r K) P (vPrime P (lenP P) ω.1) ω.2) n (qOf r K) r K (regs ω) Q.1 Q.2
          ≠ idealAns n r K E Q.1 Q.2) ≤ 1 / N := by
  have hP20 : 2 ^ 20 ≤ P := by rw [hPdef]; exact two_pow_20_le_Pver n r K T N
  have hTδ : (T : ℝ) * δ n r K P ≤ 1 / N := by rw [hPdef]; exact T_mul_δ_Pver_le n r K T N hN
  have h1 := verifyL_list_prob n r K P hr hK1 hP20 E hE Qs regs hregs
  have hδ : 0 ≤ δ n r K P := δ_nonneg n r K P
  have hT' : (Qs.length : ℝ) ≤ T := by exact_mod_cast hT
  have h2 : (Qs.length : ℝ) * δ n r K P ≤ T * δ n r K P := mul_le_mul_of_nonneg_right hT' hδ
  linarith
end HypRecov.VER

end
section
namespace HypRecov.VER
open HypRecov.MEAS
variable {n : ℕ}
theorem PvF_eq_mul {F : Type} [CommRing F] (th : ℕ → ℕ → F) (q : ℕ) (v : Fin n) (e : Finset (Fin n)) :
    PvF th q v e = (if v ∈ e then 1 else 0) *
      ((th 0 v * ∑ w ∈ e, th 1 w.val - th 1 v * ∑ w ∈ e, th 0 w.val) *
        ∏ i ∈ Finset.range (q - 2), (th (i + 2) n + ∑ w ∈ e, th (i + 2) w.val)) := by
  unfold PvF prodAffF affF sF
  split_ifs <;> simp
theorem PvF_degLE {F : Type} [CommRing F] (th : ℕ → ℕ → F) {q : ℕ} (hq : 2 ≤ q) (v : Fin n) :
    DegLE (PvF th q v) q := by
  have h1 : DegLE (fun e : Finset (Fin n) => (if v ∈ e then (1 : F) else 0)) 1 := degLE_indicator v
  have h2 : DegLE (fun e : Finset (Fin n) =>
      th 0 v * ∑ w ∈ e, th 1 w.val - th 1 v * ∑ w ∈ e, th 0 w.val) 1 :=
    ((degLE_additive (fun w : Fin n => th 1 w.val)).smul (th 0 v)).sub
      ((degLE_additive (fun w : Fin n => th 0 w.val)).smul (th 1 v))
  have h3 : DegLE (fun e : Finset (Fin n) =>
      ∏ i ∈ Finset.range (q - 2), (th (i + 2) n + ∑ w ∈ e, th (i + 2) w.val))
      (∑ _i ∈ Finset.range (q - 2), 1) :=
    DegLE.prod _ (fun i _ =>
      ((degLE_const (th (i + 2) n)).mono (by omega)).add (degLE_additive (fun w : Fin n => th (i + 2) w.val)))
  have h := h1.mul (h2.mul h3)
  have hd : 1 + (1 + ∑ _i ∈ Finset.range (q - 2), 1) = q := by simp; omega
  rw [hd] at h
  have hf : PvF th q v = fun e => (if v ∈ e then (1 : F) else 0) *
      ((th 0 v * ∑ w ∈ e, th 1 w.val - th 1 v * ∑ w ∈ e, th 0 w.val) *
        ∏ i ∈ Finset.range (q - 2), (th (i + 2) n + ∑ w ∈ e, th (i + 2) w.val)) :=
    funext (PvF_eq_mul th q v)
  rw [hf]; exact h
theorem regOdd_PvF_eq_regF {p : ℕ} [Fact p.Prime] {q r : ℕ} (hpr : r < p) (th : ℕ → ℕ → ZMod p)
    (hq : 2 ≤ q) (hqr : q ≤ r) (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r)
    (v : Fin n) : regOdd r q (PvF th q v) (indF E) = regF th q E v := by
  rw [regOdd_indF hqr _ _ (PvF_degLE th hq v) E hE]
  · rfl
  · rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := (Nat.Prime.dvd_factorial (Fact.out : p.Prime)).1 hdvd
    omega
end HypRecov.VER

end


