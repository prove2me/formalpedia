-- Prove2me | solution 1 for ZLIPPadding.Padding.dimension_padding_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:30:17.176735+00:00
-- url     : https://prove2.me/submissions/8a183791-4343-45f3-9c50-390f8e4e1016

import Definitions.hex_25.hex_3d.Def_ZLIPPadding_Padding_Red_B
import Definitions.hex_4d.hex_ee.Def_ZLIPPadding_Padding_Red_D
import Definitions.hex_84.hex_56.Def_ZLIPPadding_Padding_Red_E
import Theorems.hex_ac.hex_e2.Thm_HypergraphUnreliability_FPRAS_finite_tm2_of_polyTime
section
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ZLIPPadding.Padding.ZL
open ZLIPPadding.Padding
noncomputable section
open Classical
namespace FIN
theorem exp_neg_le_half' (t : ℝ) (ht : 1 ≤ t) : Real.exp (-t) ≤ 1/2 := by
  have h1 : Real.exp (-t) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
  have h2 : (2:ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
  have h3 : Real.exp (-1) = (Real.exp 1)⁻¹ := by rw [Real.exp_neg]
  rw [h3] at h1
  have : (Real.exp 1)⁻¹ ≤ 1/2 := by rw [one_div]; exact inv_anti₀ (by norm_num) h2
  linarith
theorem vec_numeric (n N b u : ℕ) (hn : 0 < n) (hnN : n ≤ N) (hu : 0 < u) :
    (1 - (5*n : ℚ)/(8*N)) ^ (8*N*(b+u+10)) ≤ errorBudget b u / 2 := by
  set K := b + u + 10
  have hN : 0 < N := lt_of_lt_of_le hn hnN
  suffices h : ((1 - (5*n : ℝ)/(8*N)) ^ (8*N*K)) ≤ ((u:ℝ)/2^b) / 2 by
    have : (((1 - (5*n : ℚ)/(8*N)) ^ (8*N*K) : ℚ) : ℝ) ≤ ((errorBudget b u / 2 : ℚ) : ℝ) := by
      unfold errorBudget; push_cast; exact h
    exact_mod_cast this
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hNR : (n:ℝ) ≤ N := by exact_mod_cast hnN
  have hx0 : 0 ≤ 1 - (5*n : ℝ)/(8*N) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hx8 : (1 - (5*n : ℝ)/(8*N)) ^ (8*N) ≤ 1/2 := by
    have h := Real.one_sub_div_pow_le_exp_neg (n := 8*N) (t := 5*n) (by push_cast; linarith)
    push_cast at h
    exact h.trans (exp_neg_le_half' _ (by linarith))
  rw [pow_mul]
  have h4 : ((1 - (5*n : ℝ)/(8*N)) ^ (8*N)) ^ K ≤ (1/2) ^ K :=
    pow_le_pow_left₀ (pow_nonneg hx0 _) hx8 _
  have hnat : 2^(b+1) ≤ 2^K := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hnatR : (2:ℝ)^(b+1) ≤ 2^K := by exact_mod_cast hnat
  have hu1 : (1:ℝ) ≤ u := by exact_mod_cast hu
  calc ((1 - (5*n : ℝ)/(8*N)) ^ (8*N)) ^ K ≤ (1/2) ^ K := h4
    _ = 1 / 2^K := by rw [_root_.one_div_pow]
    _ ≤ 1 / 2^(b+1) := one_div_le_one_div_of_le (by positivity) hnatR
    _ ≤ ((u : ℝ) / 2^b) / 2 := by
        rw [div_div, ← pow_succ]
        exact div_le_div_of_nonneg_right hu1 (by positivity)
theorem bits_len_le (k : ℕ) : k.bits.length ≤ k := by
  induction k using Nat.binaryRec with
  | zero => simp
  | bit b k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · cases b <;> simp
    · rw [Nat.bits_append_bit _ _ (fun _ => by omega)]
      simp only [List.length_cons]
      have : k + 1 ≤ Nat.bit b k := by cases b <;> simp [Nat.bit] <;> omega
      omega
theorem encNat_len (k : ℕ) : (encNat k).length ≤ 2 * k + 1 := by
  have := bits_len_le k
  simp [encNat]; omega
theorem encRequest_len {n : ℕ} (G : ZMat n) (N b u : ℕ) :
    (encRequest G b u).length ≤ 3 * sizeParameter G N b u := by
  have h1 := encNat_len b
  have h2 := encNat_len u
  simp only [encRequest, sizeParameter, encGram, List.length_append] at *
  omega
def bnd (L k : ℕ) (tm cE cS cF cQ : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C (3 * (L + 1) + 1) *
      (1 + cE * (Polynomial.C k * (tm.comp cS + cS + cF + 1) * (cS + 1))) +
    Polynomial.C 3 * cQ + Polynomial.C 3 * Polynomial.X
theorem bnd_eval (L k : ℕ) (tm cE cS cF cQ : Polynomial ℕ) (s : ℕ) :
    (bnd L k tm cE cS cF cQ).eval s =
      (3 * (L + 1) + 1) * (1 + cE.eval s * (k * (tm.eval (cS.eval s) + cS.eval s + cF.eval s + 1) *
        (cS.eval s + 1))) + 3 * cQ.eval s + 3 * s := by
  simp [bnd, Polynomial.eval_comp]
theorem outDec_eq {α : Type} (dec : Bits → Option α) :
    (fun o : Option (Bits × Req × ℕ) => o.bind fun t => dec t.1) = outDec dec := by
  funext o; rcases o with _ | ⟨a, b, c⟩ <;> rfl
theorem execLaw {α : Type} (ctrl : Bits → Bits) (M : Turing.TM2ComputableAux Bool Bool) (k : ℕ)
    (tm : Polynomial ℕ) (R D : Program) (fR fD : Bits → ℕ)
    (hk : ∀ (A : Oracle) (S F e : ℕ) (input : Bits),
      ElOK ctrl R D fR fD A S F e (false :: input) →
      ∀ B : ℕ, 1 + e * (k * (tm.eval S + S + F + 1) * (S + 1)) ≤ B →
        (∀ {α : Type} (dec : Bits → Option α),
          decodedRun dec (elProg M R D) A B input =
            (absRun ctrl R D fR fD A e (false :: input) [] 0).map
              (fun o => o.bind fun t => dec t.1)) ∧
        ∀ cfg, execute (elProg M R D) A B input cfg ≠ 0 →
          ∃ qc, some (cfg.output, cfg.requests, qc) ∈
              (absRun ctrl R D fR fD A e (false :: input) [] 0).support ∧
            (3 * ((elProg M R D).length + 1) * (1 + e * (k * (tm.eval S + S + F + 1) * (S + 1)))
              + 3 * qc + input.length ≤ B → TraceBound B cfg))
    (A : Oracle) {n : ℕ} (G : ZMat n) (N b u : ℕ) (dec : Bits → Option α) (μ : PMF (Option α))
    (S F e cq : ℕ) (hEL : ElOK ctrl R D fR fD A S F e (false :: encRequest G b u))
    (hlaw : (absRun ctrl R D fR fD A e (false :: encRequest G b u) [] 0).map (outDec dec) = μ)
    (hsup : ∀ o ∈ (absRun ctrl R D fR fD A e (false :: encRequest G b u) [] 0).support,
      ∃ out req qc, o = some (out, req, qc) ∧ qc ≤ cq ∧ ∀ H ∈ req, H.1 = N ∧ ValidGram H.2)
    (B : ℕ)
    (hB : (3 * ((elProg M R D).length + 1) + 1) * (1 + e * (k * (tm.eval S + S + F + 1) * (S + 1)))
      + 3 * cq + (encRequest G b u).length ≤ B) :
    ExecutableLaw (elProg M R D) A G N b u B dec μ ∧
      ∀ c, execute (elProg M R D) A B (encRequest G b u) c ≠ 0 →
        ∃ qc, some (c.output, c.requests, qc) ∈
          (absRun ctrl R D fR fD A e (false :: encRequest G b u) [] 0).support := by
  have key1 : ∀ (L3 T X B : ℕ), (L3 + 1) * T + X ≤ B → T ≤ B := by
    intro L3 T X B h
    have : (L3 + 1) * T = L3 * T + T := by ring
    omega
  have key2 : ∀ (L3 T qc cq len B : ℕ), (L3 + 1) * T + 3 * cq + len ≤ B → qc ≤ cq →
      L3 * T + 3 * qc + len ≤ B := by
    intro L3 T qc cq len B h hq
    have : (L3 + 1) * T = L3 * T + T := by ring
    omega
  have hx := hk A S F e (encRequest G b u) hEL B (key1 _ _ _ _ (by rw [add_assoc] at hB; exact hB))
  refine ⟨⟨?_, fun c hc => ?_⟩, fun c hc => ?_⟩
  · rw [hx.1 dec, outDec_eq, hlaw]
  · obtain ⟨qc, hmem, htb⟩ := hx.2 c hc
    obtain ⟨out, req, qc', ho, hq, hreq⟩ := hsup _ hmem
    simp only [Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl, rfl⟩ := ho
    exact ⟨htb (key2 _ _ _ _ _ _ hB hq), hreq⟩
  · obtain ⟨qc, hmem, _⟩ := hx.2 c hc
    exact ⟨qc, hmem⟩
theorem bnd_ok (L k : ℕ) (tm cE cS cF cQ : Polynomial ℕ) (s cq len : ℕ) (hq : cq ≤ cQ.eval s)
    (hl : len ≤ 3 * s) :
    (3 * (L + 1) + 1) * (1 + cE.eval s * (k * (tm.eval (cS.eval s) + cS.eval s + cF.eval s + 1) *
      (cS.eval s + 1))) + 3 * cq + len ≤ (bnd L k tm cE cS cF cQ).eval s := by
  rw [bnd_eval]; omega
end FIN
end
open ZLIPPadding.Padding.ZL.FIN in
theorem main_reduction (Γ : ℕ → ℝ) (hΓ : ∀ d : ℕ, 0 < d → 1 ≤ Γ d) (R : RandomizerCode)
    (hR : FiniteImplementation R) (D : DimensionCode) (hD : DimensionImplementation Γ D) :
    ∃ C : ReductionCode, FullReduction Γ R D C := by
  obtain ⟨cV, hfV⟩ := HypergraphUnreliability.FPRAS.finite_tm2_of_polyTime ctrlV_poly
  obtain ⟨cB, hfB⟩ := HypergraphUnreliability.FPRAS.finite_tm2_of_polyTime ctrlB_poly
  obtain ⟨cS, hfS⟩ := HypergraphUnreliability.FPRAS.finite_tm2_of_polyTime ctrlS_poly
  obtain ⟨kV, hkV⟩ := el_execute ctrlV cV.toTM2ComputableAux hfV cV.time (fun x => cV.outputsFun x)
    R.code D.code hR.1 hD.1 (fR R) (fD D)
  obtain ⟨kB, hkB⟩ := el_execute ctrlB cB.toTM2ComputableAux hfB cB.time (fun x => cB.outputsFun x)
    R.code D.code hR.1 hD.1 (fR R) (fD D)
  obtain ⟨kS, hkS⟩ := el_execute ctrlS cS.toTM2ComputableAux hfS cS.time (fun x => cS.outputsFun x)
    R.code D.code hR.1 hD.1 (fR R) (fD D)
  obtain ⟨eV, sV, fV, qV, hlV⟩ := ctrlV_law Γ hΓ R hR D hD
  obtain ⟨eB, sB, fB, qB, hlB⟩ := ctrlB_law Γ hΓ R hR D hD
  obtain ⟨eS, sS, fS, qS, hlS⟩ := ctrlS_law Γ hΓ R hR D hD
  set PV := elProg cV.toTM2ComputableAux R.code D.code
  set PB := elProg cB.toTM2ComputableAux R.code D.code
  set PS := elProg cS.toTM2ComputableAux R.code D.code
  refine ⟨⟨PV, PB, PS, bnd PV.length kV cV.time eV sV fV qV, bnd PB.length kB cB.time eB sB fB qB,
    bnd PS.length kS cS.time eS sS fS qS⟩, ?_⟩
  intro δ hδ0 hδ1
  obtain ⟨u, hu0, hu32, hβ0, hβ1, hβ78, hβδ⟩ := prob_dyadic δ hδ0 hδ1
  refine ⟨⌈Real.log (2/δ) / Real.log 2⌉₊ + 3, u, hu0, hu32, rfl, hβ0, hβ1, hβ78, hβδ, ?_⟩
  intro n G hG A hA
  set b := ⌈Real.log (2/δ) / Real.log 2⌉₊ + 3 with hb
  have hn : 0 < n := hG.1
  obtain ⟨hnN, hΓN, hpad, -⟩ := hD.2.2.2 n hn
  set N := D.dimension n with hN
  set s := sizeParameter G N b u with hs
  have hin := encRequest_len G N b u
  have h4n : 4 * n ≤ N := by
    have hN0 : (0:ℝ) < N := by exact_mod_cast lt_of_lt_of_le hn hnN
    have h1 : (n : ℝ) * 1 ≤ (n : ℝ) * Γ N ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    have h2 : (n : ℝ) * Γ N ^ 2 ≤ N / 4 := by
      rw [div_le_iff₀ hN0] at hpad; linarith
    have : (4 * n : ℝ) ≤ N := by linarith
    exact_mod_cast this
  obtain ⟨hEV, hlawV, hsupV⟩ := hlV n G hG A hA b u
  obtain ⟨hEB, hlawB, hsupB⟩ := hlB n G hG A hA b u
  obtain ⟨hES, hlawS, hsupS⟩ := hlS n G hG A hA b u
  have hvec := prob_trials Γ R hR G hG A hA N hnN hΓN hpad (errorBudget b u) hβ0 (8*N*(b+u+10))
    (vec_numeric n N b u hn hnN hu0)
  have hbas := F4.prob_basis Γ R hR G hG A hA N hnN hΓN hpad b u hu0 hβ1
  have hsam := F4.prob_sampler Γ R hR G hG A hA N hnN hΓN hpad δ hδ0 hδ1 b u rfl hu0 hβ1 hβδ
  have hcap := prob_callcap n N hn h4n δ hδ0 hδ1 b u rfl hβ78 hu32
  have exV := execLaw ctrlV cV.toTM2ComputableAux kV cV.time R.code D.code (fR R) (fD D) hkV A G N b u
    (decVec n) _ _ _ _ _ hEV hlawV (fun o ho => by
      obtain ⟨out, req, qc, h1, h2, _, h4⟩ := hsupV o ho; exact ⟨out, req, qc, h1, h2, h4⟩)
    ((bnd PV.length kV cV.time eV sV fV qV).eval s) (bnd_ok _ _ _ _ _ _ _ _ _ _ le_rfl hin)
  have exB := execLaw ctrlB cB.toTM2ComputableAux kB cB.time R.code D.code (fR R) (fD D) hkB A G N b u
    (decMat n) _ _ _ _ _ hEB hlawB hsupB
    ((bnd PB.length kB cB.time eB sB fB qB).eval s) (bnd_ok _ _ _ _ _ _ _ _ _ _ le_rfl hin)
  have exS := execLaw ctrlS cS.toTM2ComputableAux kS cS.time R.code D.code (fR R) (fD D) hkS A G N b u
    (decVec n) _ _ _ _ _ hES hlawS hsupS
    ((bnd PS.length kS cS.time eS sS fS qS).eval s) (bnd_ok _ _ _ _ _ _ _ _ _ _ le_rfl hin)
  have hβR : ((errorBudget b u : ℚ) : ℝ) ≤ δ := hβδ
  refine ⟨exV.1, hvec.1, ?_, ?_, exB.1, hbas.1, ?_, exS.1, hsam.1, hsam.2.1, hsam.2.2⟩
  · have := hvec.2; show Success (exactVectorLaw R A G N b u) ≥ 1 - δ / 2
    unfold exactVectorLaw vectorTrials; linarith
  · intro c hc
    obtain ⟨qc, hmem⟩ := exV.2 c hc
    obtain ⟨out, req, qc', ho, _, hlen, _⟩ := hsupV _ hmem
    simp only [Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl, rfl⟩ := ho
    exact hlen.trans hcap
  · have := hbas.2; linarith
end ZLIPPadding.Padding.ZL
end
open ZLIPPadding.Padding in
theorem solution (Γ : ℕ → ℝ) (hΓ : ∀ d : ℕ, 0 < d → 1 ≤ Γ d) (R : RandomizerCode)
    (hR : FiniteImplementation R) (D : DimensionCode) (hD : DimensionImplementation Γ D) :
    ∃ C : ReductionCode, FullReduction Γ R D C :=
  ZLIPPadding.Padding.ZL.main_reduction Γ hΓ R hR D hD
