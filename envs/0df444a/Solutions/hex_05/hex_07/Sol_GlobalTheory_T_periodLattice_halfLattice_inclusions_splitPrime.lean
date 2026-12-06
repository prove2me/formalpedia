-- Prove2me | solution 1 for GlobalTheory.T.periodLattice_halfLattice_inclusions_splitPrime
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:31:16.368486+00:00
-- url     : https://prove2.me/submissions/dc79412d-0169-4672-969d-ea478252d1c9

import Mathlib
import Definitions.hex_39.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrime
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_3f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrimeStatement
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs
import Theorems.hex_13.hex_da.Thm_GlobalTheory_MomT_CocInt_coc_add_left
import Theorems.hex_6d.hex_09.Thm_GlobalTheory_MomT_CocInt_coc_int
import Theorems.hex_bd.hex_dc.Thm_GlobalTheory_MomT_CocInt_coc_zero_left
import Theorems.hex_01.hex_51.Thm_GlobalTheory_MomT_CocInt_hv_smul
import Theorems.hex_02.hex_0b.Thm_GlobalTheory_MomT_CocInt_mem_per_iff
import Theorems.hex_02.hex_c1.Thm_GlobalTheory_MomT_HalfIncl_exists_prime_over
import Theorems.hex_4e.hex_53.Thm_GlobalTheory_MomT_HalfIncl_expS_cases
import Theorems.hex_df.hex_50.Thm_GlobalTheory_MomT_HalfIncl_expS_conj
import Theorems.hex_60.hex_94.Thm_GlobalTheory_MomT_HalfIncl_loc_self
import Theorems.hex_25.hex_1c.Thm_GlobalTheory_MomT_HalfIncl_loc_smul
import Theorems.hex_1f.hex_82.Thm_GlobalTheory_MomT_HalfIncl_mem_mulLat
import Theorems.hex_6e.hex_02.Thm_GlobalTheory_MomT_HalfIncl_mem_of_loc
import Theorems.hex_4a.hex_6f.Thm_GlobalTheory_MomT_HalfIncl_mem_twO
import Theorems.hex_c4.hex_d7.Thm_GlobalTheory_MomT_HalfIncl_nat_notMem
import Theorems.hex_c9.hex_e7.Thm_GlobalTheory_MomT_mem_smulLat
import Theorems.hex_bc.hex_e3.Thm_GlobalTheory_T_per_relIndex_ne_zero_and_mem_locP_iff
import Theorems.hex_b8.hex_11.Thm_P2M_GlobalTheory_MomT_HalfIncl_loc_smul__46d5165bdbde
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Glue
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end Glue
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
namespace GlobalTheory.MomT.CocInt
variable {X : Fields} (A : Amb X) {a b : ℕ}
variable {N : Submodule (𝓞 X.E) (Sp X.E a)} {N' : Submodule (𝓞 X.E) (Sp X.E b)}
theorem cocycle_integral : ∀ (X : Fields) (A : Amb X) (a b : ℕ) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)), X.Ok → A.δ ≠ 0 → LaFacts (X.embC A.σ₀) A.δ A.d A.sc A.AA N N' → (∀ (r : X.E) (x y : HomE X.E a b), coc A (r • x) y = coc A x (star r • y) ∧ imH A (r • x) y = imH A x (star r • y)) ∧ (∀ x : HomE X.E a b, x ∈ per A N N' ↔ ∀ y ∈ per A N N', ∃ n : ℤ, imH A x y = n) ∧ ∀ x y : HomE X.E a b, (∀ Q : HeightOneSpectrum (𝓞 X.E), ∃ k : X.E, k ≠ 0 ∧ k⁻¹ • x ∈ localization₂ Q.asIdeal (per A N N') ∧ star k • y ∈ localization₂ (conjPrime₂ Q).asIdeal (per A N N')) → ∃ n : ℤ, coc A x y = n := by
  intro X A a b N N' hX hδ hL
  have h1 : ∀ (r : X.E) (x y : HomE X.E a b), coc A (r • x) y = coc A x (star r • y) ∧ imH A (r • x) y = imH A x (star r • y) := by
    intro r x y
    simp only [coc, imH, altE, hv_smul A hX, and_self]
  refine ⟨h1, mem_per_iff A hX hδ hL, fun x y h => ?_⟩
  let I : Ideal (𝓞 X.E) :=
    { carrier := {r | ∀ s : 𝓞 X.E, ∃ n : ℤ, coc A ((s * r) • x) y = n}
      zero_mem' := fun s => ⟨0, by simp [coc_zero_left]⟩
      add_mem' := fun {r r'} hr hr' s => by
        obtain ⟨n, hn⟩ := hr s
        obtain ⟨m, hm⟩ := hr' s
        exact ⟨n + m, by rw [mul_add, add_smul, coc_add_left, hn, hm, Int.cast_add]⟩
      smul_mem' := fun c r hr s => by
        rw [smul_eq_mul, ← mul_assoc]
        exact hr _ }
  have hI : I = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    let Q : HeightOneSpectrum (𝓞 X.E) :=
      ⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField X.E)⟩
    obtain ⟨k, hk, hx, hy⟩ := h Q
    obtain ⟨u, hu, hx⟩ := (mem_locP _ _ _).1 hx
    obtain ⟨v, hv, hy⟩ := (mem_locP _ _ _).1 hy
    have hmem : u * cO X.E v ∈ I := by
      intro s
      obtain ⟨n, hn⟩ := coc_int A hX hδ hL (Submodule.smul_mem _ s hx) hy
      refine ⟨n, ?_⟩
      rw [← hn]
      have e1 : (s * (u * cO X.E v)) • x = (star (algebraMap (𝓞 X.E) X.E v) * k) • (s • u • k⁻¹ • x) := by
        rw [← algebraMap_smul X.E s, ← algebraMap_smul X.E u, ← algebraMap_smul X.E (s * _), smul_smul, smul_smul, smul_smul,
          map_mul, map_mul, algebraMap_cO]
        congr 1
        field_simp
      rw [e1, (h1 _ _ _).1, star_mul', star_star, mul_smul, algebraMap_smul]
    rcases hM.isPrime.mem_or_mem (hle hmem) with h' | h'
    · exact hu h'
    · exact hv h'
  have : (1 : 𝓞 X.E) ∈ I := hI ▸ Submodule.mem_top
  simpa using this 1
end GlobalTheory.MomT.CocInt
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
namespace GlobalTheory.MomT.HalfIncl
theorem half_inclusions : ∀ (X : Fields) (A : Amb X) (a b : ℕ) (S SG : Finset (HeightOneSpectrum (𝓞 X.E))) (ϖ : 𝓞 X.E) (p g cA : ℕ) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)), Ctx A a b S SG ϖ p g cA → IsSdLat N → IsSdLat N' → A.AA ≠ ⊥ ∧ (∀ y ∈ per A N N', ((g : X.E) * ((ϖ : X.E) / star (ϖ : X.E))) • y ∈ halfBO S (per A N N') (p * g)) ∧ (∀ y ∈ halfBO S (per A N N') (p * g), ((g : X.E) * (star (ϖ : X.E) / (ϖ : X.E))) • y ∈ per A N N') ∧ (∀ x ∈ divLat cA (homAt S N N'), x ∈ homAt (divs ϖ) N N' → ∀ t ∈ halfAO S (per A N N') (cA * (p * g)), t - x ∈ mulLat (p * g) (homAt S N N') → ((cA * g : ℕ) : X.E) • t ∈ per A N N') ∧ (∀ y ∈ per A N N', y ∈ homAt S N N' ∧ (((cA * g : ℕ) : X.E) * star (ϖ : X.E)) • y ∈ halfAO S (per A N N') (cA * (p * g)) ∧ (((cA * g : ℕ) : X.E) * star (ϖ : X.E)) • y ∈ mulLat (p * g) (homAt SG N N') ∧ ((((cA * g : ℕ) : X.E) * star (ϖ : X.E)) • y ∈ mulLat (p * g) (homAt S N N') ↔ y ∈ smulLat (ϖ : X.E) (per A N N'))) ∧ (∀ (y : HomE X.E a b) (n : ℕ), Nat.Coprime n p → (n : X.E) • y ∈ smulLat ((ϖ : X.E) / star (ϖ : X.E)) (per A N N') → y ∈ mulLat p (homAt (divs ϖ) N N')) ∧ (∀ x ∈ halfBO S (per A N N') (p * g), ∀ y ∈ halfBO S (per A N N') (p * g), ∃ n : ℤ, coc A x y = n) ∧ ∀ x ∈ halfAO S (per A N N') (cA * (p * g)), ∀ y ∈ halfAO S (per A N N') (cA * (p * g)), ∃ n : ℤ, coc A x y = n := by
  intro X A a b S SG ϖ p g cA N N' hC hN hN'
  obtain ⟨hX, ⟨hδ, -, hSc, hAS, hfg, hLa⟩, hAc, -, hp, hϖ, hcop, hS, hSG, hg, hcA⟩ := hC
  have hp0 : p ≠ 0 := hp.ne_zero
  have hg0 : g ≠ 0 := by rintro rfl; exact hp.one_lt.ne' (by simpa using hg)
  have hcA0 : cA ≠ 0 := by rintro rfl; exact hp.one_lt.ne' (by simpa using hcA)
  have hpE : (p : X.E) ≠ 0 := by exact_mod_cast hp0
  have hgE : (g : X.E) ≠ 0 := by exact_mod_cast hg0
  have hcE : (cA : X.E) ≠ 0 := by exact_mod_cast hcA0
  have hpO : (p : 𝓞 X.E) ≠ 0 := by exact_mod_cast hp0
  have hϖO : ϖ ≠ 0 := left_ne_zero_of_mul (hϖ ▸ hpO)
  obtain ⟨w, hw⟩ : ∃ w, w = X.conjO ϖ := ⟨_, rfl⟩
  have hstar : star (ϖ : X.E) = (w : X.E) := by rw [hw]; rfl
  have hconj : ∀ Q : HeightOneSpectrum (𝓞 X.E), w ∈ Q.asIdeal → conjPrime₂ Q ∈ S := fun Q h =>
    (hS _).2 (Or.inl (by rw [hw] at h; exact h))
  rw [← hw] at hϖ hcop hAc
  have hwO : w ≠ 0 := right_ne_zero_of_mul (hϖ ▸ hpO)
  have hpE' : (p : X.E) = (ϖ : X.E) * (w : X.E) := by
    have := congrArg (algebraMap (𝓞 X.E) X.E) hϖ
    rw [map_mul, map_natCast] at this
    exact this.symm
  have hϖE : (ϖ : X.E) ≠ 0 := left_ne_zero_of_mul (hpE' ▸ hpE)
  have hwE : (w : X.E) ≠ 0 := right_ne_zero_of_mul (hpE' ▸ hpE)
  have hSw : ∀ Q ∈ S, w ∉ Q.asIdeal := fun Q hQ h => hSc Q hQ (hconj Q h)
  have hnS : ∀ Q : HeightOneSpectrum (𝓞 X.E), Q ∉ S → ϖ ∉ Q.asIdeal := fun Q hQ h => hQ ((hS Q).2 (Or.inl h))
  have hpm : ∀ Q : HeightOneSpectrum (𝓞 X.E), ϖ ∈ Q.asIdeal → (p : 𝓞 X.E) ∈ Q.asIdeal := fun Q h =>
    hϖ ▸ Q.asIdeal.mul_mem_right _ h
  have hone : ∀ Q : HeightOneSpectrum (𝓞 X.E), (1 : 𝓞 X.E) ∉ Q.asIdeal := fun Q => Q.asIdeal.primeCompl.one_mem
  have hmul : ∀ (Q : HeightOneSpectrum (𝓞 X.E)) {s t : 𝓞 X.E}, s ∉ Q.asIdeal → t ∉ Q.asIdeal → s * t ∉ Q.asIdeal :=
    fun Q _ _ hs ht => Q.asIdeal.primeCompl.mul_mem hs ht
  have hAA : A.AA ≠ ⊥ := by
    obtain ⟨Q, hQ⟩ := exists_prime_over (E := X.E) hp
    have h1 : localization₂ Q.asIdeal A.AA = localization₂ Q.asIdeal 1 := by
      rcases Q.isPrime.mem_or_mem (hϖ ▸ hQ) with h | h
      · exact hAS Q ((hS Q).2 (Or.inl h))
      · exact hAc Q ((mem_divs hwO Q).2 h)
    intro h0
    have h2 : (1 : X.E) ∈ localization₂ Q.asIdeal A.AA := h1 ▸ loc_self Q (Submodule.mem_one.2 ⟨1, map_one _⟩)
    obtain ⟨s, hs, h3⟩ := h2
    rw [h0, Submodule.mem_bot, Algebra.smul_def, mul_one, RingOfIntegers.coe_eq_zero_iff] at h3
    exact hs (h3 ▸ Q.asIdeal.zero_mem)
  have hloc := fun P hP => (GlobalTheory.T.per_relIndex_ne_zero_and_mem_locP_iff X A a b N N' hfg hAA hN hN').2.2.2 P (hAS P hP)
  have hhom : ∀ T : Finset (HeightOneSpectrum (𝓞 X.E)), (∀ P ∈ T, P ∈ S) → ∀ y : HomE X.E a b,
      y ∈ homAt T N N' ↔ ∀ P ∈ T, y ∈ localization₂ P.asIdeal (per A N N') := fun T hT y =>
    forall₂_congr fun P hP => (hloc P (hT P hP) y).symm
  have hhS := hhom S fun _ h => h
  have hhG := hhom SG fun P h => (hS P).2 (Or.inr h)
  have hhD := hhom (divs ϖ) fun P h => (hS P).2 (Or.inl ((mem_divs hϖO P).1 h))
  have hcoc := (GlobalTheory.MomT.CocInt.cocycle_integral X A a b N N' hX hδ (hLa N N' hN hN').2).2.2
  have hpg : p * g ≠ 0 := mul_ne_zero hp0 hg0
  simp only [hstar]
  refine ⟨hAA, fun y hy => ?_, fun y hy => ?_, fun x _ hx t ht htx => ?_, fun y hy => ⟨?_, ?_, ?_, ?_⟩,
    fun y n hn hy => ?_, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
  · refine (mem_twO _ _ _ _).2 fun Q => ?_
    rw [smul_smul]
    rcases expS_cases S Q with ⟨h1, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ <;> rw [e]
    · refine loc_smul' (loc_self Q hy) 1 (w * w) (hmul Q (hSw Q h1) (hSw Q h1)) ?_
      push_cast; simp only [hpE']; field_simp
    · refine loc_smul' (loc_self Q hy) (g * g * ϖ * ϖ) 1 (hone Q) ?_
      push_cast; simp only [hpE']; field_simp
    · refine loc_smul' (loc_self Q hy) (g * ϖ) w (fun h => h2 (hconj Q h)) ?_
      push_cast; field_simp
  · refine mem_of_loc fun Q => ?_
    have h := (mem_twO _ _ _ _).1 hy Q
    rcases expS_cases S Q with ⟨h1, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ <;> rw [e] at h
    · refine loc_smul h (g * g * w * w) 1 (hone Q) ?_
      push_cast; simp only [hpE']; field_simp
    · refine loc_smul h 1 (ϖ * ϖ) (hmul Q (hnS Q h1) (hnS Q h1)) ?_
      push_cast; simp only [hpE']; field_simp
    · refine loc_smul h (g * w) ϖ (hnS Q h1) ?_
      push_cast; field_simp
  · refine mem_of_loc fun Q => ?_
    have h := (mem_twO _ _ _ _).1 ht Q
    rcases expS_cases S Q with ⟨h1, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ <;> simp only [e, neg_zero, neg_neg] at h
    · by_cases hQ : ϖ ∈ Q.asIdeal
      · have h3 := (hhD x).1 hx Q ((mem_divs hϖO Q).2 hQ)
        have h4 := (hhS _).1 ((mem_mulLat _ hpg _).1 htx) Q h1
        have h5 : (1 : X.E) • (t - x) ∈ localization₂ Q.asIdeal (per A N N') := by
          refine loc_smul h4 (p * g) 1 (hone Q) ?_
          push_cast; field_simp
        rw [one_smul] at h5
        have h6 := add_mem h3 h5
        rw [add_sub_cancel] at h6
        refine loc_smul' h6 (cA * g) 1 (hone Q) ?_
        push_cast; field_simp
      · refine loc_smul h 1 p (hSG Q (((hS Q).1 h1).resolve_left hQ)) ?_
        push_cast; field_simp
    · refine loc_smul h (cA * g * (cA * (p * g))) 1 (hone Q) ?_
      push_cast; field_simp
    · refine loc_smul h (cA * g) 1 (hone Q) ?_
      push_cast; field_simp
  · exact (hhS y).2 fun P _ => loc_self P hy
  · refine (mem_twO _ _ _ _).2 fun Q => ?_
    rw [smul_smul]
    rcases expS_cases S Q with ⟨h1, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ <;> simp only [e, neg_zero, neg_neg]
    · refine loc_smul' (loc_self Q hy) (cA * (p * g) * (cA * g * w)) 1 (hone Q) ?_
      push_cast; field_simp
    · refine loc_smul' (loc_self Q hy) 1 ϖ (hnS Q h1) ?_
      push_cast; simp only [hpE']; field_simp
    · refine loc_smul' (loc_self Q hy) (cA * g * w) 1 (hone Q) ?_
      push_cast; field_simp
  · refine (mem_mulLat _ hpg _).2 ((hhG _).2 fun P hP => ?_)
    rw [smul_smul]
    refine loc_smul' (loc_self P hy) cA ϖ (fun h => hSG P hP (hpm P h)) ?_
    push_cast; simp only [hpE']; field_simp
  · rw [mem_mulLat _ hpg, hhS, smul_smul, mem_smulLat]
    constructor
    · intro h
      refine ⟨(ϖ : X.E)⁻¹ • y, mem_of_loc fun Q => ?_, by rw [smul_smul, mul_inv_cancel₀ hϖE, one_smul]⟩
      by_cases hQ : ϖ ∈ Q.asIdeal
      · refine loc_smul (h Q ((hS Q).2 (Or.inl hQ))) 1 cA (nat_notMem hcA (hpm Q hQ)) ?_
        push_cast; simp only [hpE']; field_simp
      · refine loc_smul' (loc_self Q hy) 1 ϖ hQ ?_
        push_cast; field_simp
    · rintro ⟨m, hm, rfl⟩ P _
      rw [smul_smul]
      refine loc_smul' (loc_self P hm) cA 1 (hone P) ?_
      push_cast; simp only [hpE']; field_simp
  · obtain ⟨m, hm, e⟩ := hy
    have hn0 : (n : X.E) ≠ 0 := by
      have : n ≠ 0 := by rintro rfl; exact hp.one_lt.ne' (by simpa using hn)
      exact_mod_cast this
    have e' : y = ((n : X.E)⁻¹ * ((ϖ : X.E) / (w : X.E))) • m := by
      have e2 : ((ϖ : X.E) / (w : X.E)) • m = (n : X.E) • y := e
      rw [mul_smul, e2, smul_smul, inv_mul_cancel₀ hn0, one_smul]
    refine (mem_mulLat _ hp0 _).2 ((hhD _).2 fun P hP => ?_)
    have hP' := (mem_divs hϖO P).1 hP
    have hw' := hSw P ((hS P).2 (Or.inl hP'))
    rw [e', smul_smul]
    refine loc_smul' (loc_self P hm) 1 (n * (w * w)) (hmul P (nat_notMem hn (hpm P hP')) (hmul P hw' hw')) ?_
    push_cast; simp only [hpE']; field_simp
  · refine hcoc x y fun Q => ⟨((p * g : ℕ) : X.E) ^ expS S Q, zpow_ne_zero _ (by exact_mod_cast hpg),
      (mem_twO _ _ _ _).1 hx Q, ?_⟩
    have h := (mem_twO _ _ _ _).1 hy (conjPrime₂ Q)
    rwa [expS_conj hSc, zpow_neg, inv_inv, ← star_natCast (R := X.E), ← star_zpow₀] at h
  · refine hcoc x y fun Q => ⟨((cA * (p * g) : ℕ) : X.E) ^ (-expS S Q),
      zpow_ne_zero _ (by exact_mod_cast mul_ne_zero hcA0 hpg), (mem_twO _ _ _ _).1 hx Q, ?_⟩
    have h := (mem_twO _ _ _ _).1 hy (conjPrime₂ Q)
    rwa [expS_conj hSc, zpow_neg, inv_inv, ← star_natCast (R := X.E), ← star_zpow₀] at h
end GlobalTheory.MomT.HalfIncl
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
set_option maxHeartbeats 1000000
theorem solution : ∀ (X : Fields) (A : Amb X) (a b : ℕ) (S SG : Finset (HeightOneSpectrum (𝓞 X.E))) (ϖ : 𝓞 X.E) (p g cA : ℕ) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)), Ctx A a b S SG ϖ p g cA → IsSdLat N → IsSdLat N' → A.AA ≠ ⊥ ∧ (∀ y ∈ per A N N', ((g : X.E) * ((ϖ : X.E) / star (ϖ : X.E))) • y ∈ halfBO S (per A N N') (p * g)) ∧ (∀ y ∈ halfBO S (per A N N') (p * g), ((g : X.E) * (star (ϖ : X.E) / (ϖ : X.E))) • y ∈ per A N N') ∧ (∀ x ∈ divLat cA (homAt S N N'), x ∈ homAt (divs ϖ) N N' → ∀ t ∈ halfAO S (per A N N') (cA * (p * g)), t - x ∈ mulLat (p * g) (homAt S N N') → ((cA * g : ℕ) : X.E) • t ∈ per A N N') ∧ (∀ y ∈ per A N N', y ∈ homAt S N N' ∧ (((cA * g : ℕ) : X.E) * star (ϖ : X.E)) • y ∈ halfAO S (per A N N') (cA * (p * g)) ∧ (((cA * g : ℕ) : X.E) * star (ϖ : X.E)) • y ∈ mulLat (p * g) (homAt SG N N') ∧ ((((cA * g : ℕ) : X.E) * star (ϖ : X.E)) • y ∈ mulLat (p * g) (homAt S N N') ↔ y ∈ smulLat (ϖ : X.E) (per A N N'))) ∧ (∀ (y : HomE X.E a b) (n : ℕ), Nat.Coprime n p → (n : X.E) • y ∈ smulLat ((ϖ : X.E) / star (ϖ : X.E)) (per A N N') → y ∈ mulLat p (homAt (divs ϖ) N N')) ∧ (∀ x ∈ halfBO S (per A N N') (p * g), ∀ y ∈ halfBO S (per A N N') (p * g), ∃ n : ℤ, coc A x y = n) ∧ ∀ x ∈ halfAO S (per A N N') (cA * (p * g)), ∀ y ∈ halfAO S (per A N N') (cA * (p * g)), ∃ n : ℤ, coc A x y = n := by
  first | exact @GlobalTheory.MomT.HalfIncl.half_inclusions | exact GlobalTheory.MomT.HalfIncl.half_inclusions | (intros; apply GlobalTheory.MomT.HalfIncl.half_inclusions <;> assumption)
