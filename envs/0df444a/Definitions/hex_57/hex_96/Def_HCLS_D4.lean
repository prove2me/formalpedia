-- Prove2me | Definitions.hex_57.hex_96.Def_HCLS_D4
-- name    : HCLS_D4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:04:08.682056+00:00
-- url     : https://prove2.me/theorems/5796b97f-d7cb-575f-a7bc-7542c7019f5f
-- title:
--   HCLS factory library, part 4
-- statement:
--   Part 4 of the factory-loop library for the hard-core local sampler: phase dispatch for one loop iteration, the assembly of the loop invariant into the factory specification, and the final theorem facCode_spec stating that the factory subroutine meets FacSpec given correct NODE and Bernoulli subroutines.
-- source:
--   Library for: Thomas Chen, Perfect Local Sampling and Subquadratic Counting below the Hard-Core Uniqueness Threshold, STOC 2027 submission #462, Theorem 1 (simplified rational-coefficient factory).

import Definitions.hex_94.hex_3f.Def_HCLS_D3a
import Definitions.hex_e6.hex_29.Def_HCLS_D3b

set_option maxHeartbeats 1000000

section
namespace HCLS
namespace FAC
open HardCoreLocalSampling.Local Finset

theorem size_le_self' (m : ℕ) : Nat.size m ≤ m := Nat.size_le.2 Nat.lt_two_pow_self

theorem Ch_le_sq (V : ℕ) : Ch V ≤ 4 * (V + 1) ^ 2 := by
  unfold Ch; have := size_le_self' V
  have : (Nat.size V + 1) ^ 2 ≤ (V + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  nlinarith

section Consts
variable (node : Stmt) (Δ : ℕ) (lam : ℚ)

def MC : ℕ := Qmax Δ lam + VC Δ lam + Δ + 16
def Vt (t : ℕ) : ℕ := fsz Δ * (t + 2) + MC Δ lam
noncomputable def Kwf (t : ℕ) : ℕ := 100 * Ch (Vt Δ lam t) + nodeK node Δ lam * t ^ 2
noncomputable def Kbf (lb t : ℕ) : ℕ := 100 * (Ch (Vt Δ lam t) + lb) + nodeK node Δ lam * (lb + 1) * t ^ 2
def Qbf : ℕ := Qmax Δ lam + QS Δ lam + 2
def A0 : ℕ := 2 * fsz Δ + MC Δ lam + 1
noncomputable def Cw : ℕ := 400 * A0 Δ lam ^ 2 + 100 + nodeK node Δ lam

noncomputable def κf (f : ℕ) : ℝ := ((f : ℝ) + 2) ^ 2
noncomputable def Ψf (A B : ℕ) (f : ℕ) : ℝ := (A : ℝ) * ((f : ℝ) + B) ^ 2

theorem Vt_le (t : ℕ) : Vt Δ lam t + 1 ≤ A0 Δ lam * (t + 1) := by
  unfold Vt A0; nlinarith

theorem Ch_Vt (t : ℕ) : Ch (Vt Δ lam t) ≤ 4 * A0 Δ lam ^ 2 * (t + 1) ^ 2 := by
  have h1 := Ch_le_sq (Vt Δ lam t)
  have h2 := Vt_le Δ lam t
  have : (Vt Δ lam t + 1) ^ 2 ≤ (A0 Δ lam * (t + 1)) ^ 2 := Nat.pow_le_pow_left h2 2
  nlinarith

theorem Kwf_le (t : ℕ) : Kwf node Δ lam t ≤ Cw node Δ lam * (t + 1) ^ 2 := by
  unfold Kwf Cw
  have := Ch_Vt Δ lam t
  have : t ^ 2 ≤ (t + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have : nodeK node Δ lam * t ^ 2 ≤ nodeK node Δ lam * (t + 1) ^ 2 := Nat.mul_le_mul_left _ this
  nlinarith

theorem Kbf_le (lb t : ℕ) : Kbf node Δ lam lb t ≤ Cw node Δ lam * (lb + 1) * (t + 1) ^ 2 := by
  unfold Kbf Cw
  have := Ch_Vt Δ lam t
  have h1 : 1 ≤ (t + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have : t ^ 2 ≤ (t + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have : nodeK node Δ lam * (lb + 1) * t ^ 2 ≤ nodeK node Δ lam * (lb + 1) * (t + 1) ^ 2 :=
    Nat.mul_le_mul_left _ this
  have : lb ≤ (lb + 1) * (t + 1) ^ 2 := by nlinarith
  have : Ch (Vt Δ lam t) ≤ 4 * A0 Δ lam ^ 2 * (lb + 1) * (t + 1) ^ 2 := by nlinarith
  nlinarith

theorem κf_ge (t : ℕ) : ((t : ℝ) + 1) ^ 2 ≤ κf (t - 1) := by
  unfold κf
  rcases Nat.eq_zero_or_pos t with h | h
  · subst h; norm_num
  · rw [Nat.cast_sub h]; push_cast; nlinarith

theorem κf_nonneg (f : ℕ) : 0 ≤ κf f := by unfold κf; positivity

theorem Ψf_nonneg (A B f : ℕ) : 0 ≤ Ψf A B f := by unfold Ψf; positivity

theorem pot_exists (g IQ : ℝ) (hg0 : 0 < g) (hg1 : g ≤ 1 / 2) (hIQ : 0 ≤ IQ) :
    ∃ A B : ℕ, 1 ≤ B ∧ ∀ f : ℕ, κf f * (3 + IQ) + (1 - g / 2) * Ψf A B (f + 1) ≤ Ψf A B f := by
  refine ⟨⌈4 * (3 + IQ) / g⌉₊ + 1, ⌈8 / g⌉₊ + 2, by omega, fun f => ?_⟩
  unfold κf Ψf
  set A : ℝ := ((⌈4 * (3 + IQ) / g⌉₊ + 1 : ℕ) : ℝ) with hA
  set B : ℝ := ((⌈8 / g⌉₊ + 2 : ℕ) : ℝ) with hB
  have hA1 : 4 * (3 + IQ) / g ≤ A := by
    rw [hA]; push_cast; linarith [Nat.le_ceil (4 * (3 + IQ) / g)]
  have hB1 : 8 / g + 2 ≤ B := by
    rw [hB]; push_cast; linarith [Nat.le_ceil (8 / g)]
  have hAg : 4 * (3 + IQ) ≤ A * g := by rwa [div_le_iff₀ hg0] at hA1
  have hBg : 8 ≤ (B - 2) * g := by
    have : 8 / g ≤ B - 2 := by linarith
    rwa [div_le_iff₀ hg0] at this
  have hf0 : (0 : ℝ) ≤ f := Nat.cast_nonneg f
  set a : ℝ := (f : ℝ) + B with ha
  have h8g : 0 ≤ 8 / g := by positivity
  have hfa : (f : ℝ) + 2 ≤ a + 1 := by rw [ha]; linarith
  have ha8 : 8 ≤ g * (a + 1) := by
    have : B - 2 ≤ a + 1 := by rw [ha]; linarith
    nlinarith
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have key : g / 4 * (a + 1) ^ 2 ≤ a ^ 2 - (1 - g / 2) * (a + 1) ^ 2 := by nlinarith
  have hsq : ((f : ℝ) + 2) ^ 2 ≤ (a + 1) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity) hfa
  push_cast
  rw [show (f : ℝ) + 1 + B = a + 1 by rw [ha]; ring]
  have h1 : ((f : ℝ) + 2) ^ 2 * (3 + IQ) ≤ A * (g / 4 * (a + 1) ^ 2) := by
    have : ((f : ℝ) + 2) ^ 2 * (3 + IQ) ≤ (a + 1) ^ 2 * (3 + IQ) :=
      mul_le_mul_of_nonneg_right hsq (by linarith)
    have : (a + 1) ^ 2 * (3 + IQ) ≤ (a + 1) ^ 2 * (A * g / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have h2 : A * (g / 4 * (a + 1) ^ 2) ≤ A * (a ^ 2 - (1 - g / 2) * (a + 1) ^ 2) :=
    mul_le_mul_of_nonneg_left key hA0
  nlinarith

end Consts

def StepHyp (node : Stmt) : Prop :=
  ∀ (Δ : ℕ) (lam : ℚ), Standing Δ lam → ∀ (A B : ℕ),
    (∀ f, κf f * (3 + ItQ Δ lam) + (1 - (gQ Δ lam : ℝ) / 2) * Ψf A B (f + 1) ≤ Ψf A B f) →
    ∀ (I : LocalInstance) (lb j : ℕ) (c₀ : Config), ValidInput I Δ → OracleOK I.oracle Δ lb →
      ParamsOK Δ lam c₀ → (∀ f < j, frCur Δ c₀ f ≤ Δ + 1) →
      ∀ c, Inv Δ lam I lb j c₀ c → j < c.N 810 →
        StepOK Δ lam I κf (Ψf A B) lb j c₀ node (Qbf Δ lam) (Kwf node Δ lam)
          (Kbf node Δ lam lb) c

def InitHyp : Prop :=
  ∀ (Δ : ℕ) (lam : ℚ), Standing Δ lam → ∀ (I : LocalInstance), ValidInput I Δ →
    ∀ (κ Ψ : ℕ → ℝ) (lb : ℕ) (c : Config) (hu : c.L 800 ∈ I.vertices), LabOK lb c →
    ParamsOK Δ lam c → (∀ j' < c.N 800, frCur Δ c j' ≤ Δ + 1) →
    (⟨c.L 800, hu⟩ : I.vertices) ∉ ctxD I (ctxOf Δ c (c.N 800)) →
    residualDegree I.graph (ctxD I (ctxOf Δ c (c.N 800))) ⟨c.L 800, hu⟩ ≤ Δ - 1 →
    c.N 801 = unfoldR I.graph lam (kP Δ lam) (hP Δ lam) (ctxD I (ctxOf Δ c (c.N 800)))
      ⟨c.L 800, hu⟩ →
    c.N 802 = scaleS (kP Δ lam) (c.N 801) → ∀ (V : ℕ),
    fsz Δ * (c.N 800 + 1) + Δ + 16 ≤ V → VC Δ lam ≤ V →
    let cI := fcInit.foldl (exec I.oracle (fun _ => false) noExt) c
    Inv Δ lam I lb (c.N 800) c cI ∧ Valid Δ (c.N 800) cI ∧ cI.N 810 = c.N 800 + 1 ∧
      Jv Δ lam I (c.N 800) cI = (1 + zOf (etaQ Δ lam) (kP Δ lam) (c.N 801)
        (deletionOdds I.graph (lam : ℝ) (ctxD I (ctxOf Δ c (c.N 800))) ⟨c.L 800, hu⟩)) / 2 ∧
      Phi Δ lam κ Ψ (c.N 800) cI = Ψ (c.N 800) ∧ CLe 16 V lb c cI

theorem exit_cost (c : Config) (j : ℕ) (h800 : c.N 800 = j) (h810 : c.N 810 ≤ j)
    (h811 : c.N 811 ≤ 1) (O : Oracle) :
    (exec O (fun _ => false) noExt (jmpC ((Cond.njlt 800 810).after c)) (.ncopy 803 811)).word ≤
        c.word + (4 + 2 * j) ∧
      (exec O (fun _ => false) noExt (jmpC ((Cond.njlt 800 810).after c)) (.ncopy 803 811)).bit ≤
        c.bit + (4 + 2 * j) := by
  have a1 := size_le_self' (c.N 800); have a2 := size_le_self' (c.N 810)
  have a3 := size_le_self' (c.N 811)
  simp only [exec, jmpC, Cond.after, Cond.cw, Cond.cb, Config.charge, Config.next, sz]
  constructor <;> omega

end FAC
end HCLS

end

section
namespace HCLS
namespace FAC
open HardCoreLocalSampling.Local Finset

theorem ItQ_nonneg (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) : 0 ≤ ItQ Δ lam := by
  obtain ⟨-, -, -, -, -, hd, -⟩ := params_facts Δ lam hs
  have hl : (0 : ℝ) < lam := by exact_mod_cast hs.2.1
  have hd' : (0 : ℝ) < deltaQ Δ lam := by exact_mod_cast hd
  unfold ItQ; positivity

theorem hK_word (node : Stmt) (Δ : ℕ) (lam : ℚ) (Cb : ℕ) (t : ℕ) :
    ((Kwf node Δ lam t + Cb + Kwf node Δ lam t + 1 : ℕ) : ℝ) ≤
      ((2 * Cw node Δ lam + Cb + 1 : ℕ) : ℝ) * κf (t - 1) := by
  have h1 := Kwf_le node Δ lam t
  have h2 := κf_ge t
  have h3 : 1 ≤ (t + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h4 : Cb ≤ Cb * (t + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
  have e : (2 * Cw node Δ lam + Cb + 1) * (t + 1) ^ 2 =
      2 * (Cw node Δ lam * (t + 1) ^ 2) + Cb * (t + 1) ^ 2 + (t + 1) ^ 2 := by ring
  have : Kwf node Δ lam t + Cb + Kwf node Δ lam t + 1 ≤
      (2 * Cw node Δ lam + Cb + 1) * (t + 1) ^ 2 := by rw [e]; omega
  calc ((Kwf node Δ lam t + Cb + Kwf node Δ lam t + 1 : ℕ) : ℝ)
      ≤ (((2 * Cw node Δ lam + Cb + 1) * (t + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast this
    _ = ((2 * Cw node Δ lam + Cb + 1 : ℕ) : ℝ) * ((t : ℝ) + 1) ^ 2 := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

theorem hK_bit (node : Stmt) (Δ : ℕ) (lam : ℚ) (Cb lb : ℕ) (t : ℕ) :
    ((Kbf node Δ lam lb t + Cb + Kbf node Δ lam lb t + 1 : ℕ) : ℝ) ≤
      (((2 * Cw node Δ lam + Cb + 1) * (lb + 1) : ℕ) : ℝ) * κf (t - 1) := by
  have h1 := Kbf_le node Δ lam lb t
  have h2 := κf_ge t
  have h3 : 1 ≤ (lb + 1) * (t + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h4 : Cb ≤ Cb * ((lb + 1) * (t + 1) ^ 2) := Nat.le_mul_of_pos_right _ (by omega)
  have e : (2 * Cw node Δ lam + Cb + 1) * (lb + 1) * (t + 1) ^ 2 =
      2 * (Cw node Δ lam * (lb + 1) * (t + 1) ^ 2) + Cb * ((lb + 1) * (t + 1) ^ 2) +
        (lb + 1) * (t + 1) ^ 2 := by ring
  have : Kbf node Δ lam lb t + Cb + Kbf node Δ lam lb t + 1 ≤
      (2 * Cw node Δ lam + Cb + 1) * (lb + 1) * (t + 1) ^ 2 := by rw [e]; omega
  calc ((Kbf node Δ lam lb t + Cb + Kbf node Δ lam lb t + 1 : ℕ) : ℝ)
      ≤ (((2 * Cw node Δ lam + Cb + 1) * (lb + 1) * (t + 1) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast this
    _ = (((2 * Cw node Δ lam + Cb + 1) * (lb + 1) : ℕ) : ℝ) * ((t : ℝ) + 1) ^ 2 := by
        push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

set_option maxHeartbeats 1000000 in
theorem facCode_spec_of (node bern : Stmt) (hn : NodeSpec node) (hb : BernSpec bern)
    (hS : StepHyp node) (hI0 : InitHyp) : FacSpec (facCode node bern) := by
  refine ⟨facCode_wf node bern hn.1 hb.1, ?_⟩
  intro Δ lam hs
  obtain ⟨hg0, hg1, -⟩ := params_facts Δ lam hs
  obtain ⟨A, B, hB1, hpot⟩ := pot_exists (gQ Δ lam : ℝ) (ItQ Δ lam) (by exact_mod_cast hg0)
    (by rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num]; exact_mod_cast hg1)
    (ItQ_nonneg Δ lam hs)
  have hb' := hb
  obtain ⟨-, Cb, hCbm, hbern⟩ := hb'
  set μ0 : ℕ := 2 * Cw node Δ lam + Cb (Qbf Δ lam) + 1 with hμ0
  refine ⟨64 * A0 Δ lam ^ 2 + 16 + μ0 * A * B ^ 2 + 6, ?_⟩
  intro I lb c hu hI hO hlab hPar
  intro j r D u z hcur hD hres hr hSc
  have hV0 : fsz Δ * (c.N 800 + 1) + Δ + 16 ≤ Vt Δ lam (c.N 800) := by
    unfold Vt MC
    have : fsz Δ * (c.N 800 + 1) ≤ fsz Δ * (c.N 800 + 2) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hVc0 : VC Δ lam ≤ Vt Δ lam (c.N 800) := by unfold Vt MC; omega
  obtain ⟨iInv, iVal, -, iJ, iPhi, iC⟩ := hI0 Δ lam hs I hI κf (Ψf A B) lb c hu hlab hPar hcur hD
    hres hr hSc (Vt Δ lam (c.N 800)) hV0 hVc0
  set cI := fcInit.foldl (exec I.oracle (fun _ => false) noExt) c with hcI
  have iJ' : Jv Δ lam I j cI = (1 + z) / 2 := iJ
  have iPhi' : Phi Δ lam κf (Ψf A B) j cI = Ψf A B j := iPhi
  have iCw : cI.word ≤ c.word + 16 * Ch (Vt Δ lam j) := iC.1
  have iCb : cI.bit ≤ c.bit + 16 * (Ch (Vt Δ lam j) + lb) := iC.2
  have hinitD : DExec I.oracle noExt (fSeq fcInit) c cI := fSeq_dexec fcInit (by simp [fcInit]) c
  have hstep := hS Δ lam hs A B hpot I lb j c hI hO hPar hcur
  have hnf : ∀ d, Instr.ncopy 803 811 ≠ .flip d := by simp
  have hCb : ∀ (x : Config), x.N (blk bBern 0) ≤ x.N (blk bBern 1) → 0 < x.N (blk bBern 1) →
      CostBound I.oracle bern x (Cb (x.N (blk bBern 1))) (Cb (x.N (blk bBern 1))) :=
    fun x h1 h2 => (hbern I.oracle x h1 h2).2.2
  have hbAll : ∀ (x : Config), LabOK lb x → x.N (blk bBern 0) ≤ x.N (blk bBern 1) →
      0 < x.N (blk bBern 1) →
      ∀ n, AllDone (fun c' => BernP x c' ∧ LabOK lb c') (sem I.oracle noExt bern n x) :=
    fun x hl h1 h2 n => AllDone_and ((hbern I.oracle x h1 h2).1 n) (lab_alldone hO bern n x hl)
  have hbLaw := fun (x : Config) (h1 : x.N (blk bBern 0) ≤ x.N (blk bBern 1))
      (h2 : 0 < x.N (blk bBern 1)) => (hbern I.oracle x h1 h2).2.1
  have hX : 1 ≤ (j + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have f2 : Ch (Vt Δ lam j) ≤ 4 * (A0 Δ lam ^ 2 * (j + 1) ^ 2) := by
    have := Ch_Vt Δ lam j; rw [← mul_assoc]; exact this
  have hjB : (j + B) ^ 2 ≤ B ^ 2 * (j + 1) ^ 2 := by
    rw [← mul_pow]
    have h1 := Nat.le_mul_of_pos_left j (show 0 < B by omega)
    have h2 : B * (j + 1) = B * j + B := by ring
    exact Nat.pow_le_pow_left (by omega) 2
  have f4 : 4 + 2 * j ≤ 6 * (j + 1) ^ 2 := by
    have : j + 1 ≤ (j + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  have hΨj : Ψf A B j = ((A * (j + B) ^ 2 : ℕ) : ℝ) := by unfold Ψf; push_cast; ring
  refine ⟨fun n => ?_, fun f hf => ?_, fun n => ⟨?_, ?_⟩⟩
  · show AllDone _ (sem I.oracle noExt (.seq (fSeq fcInit)
      (.seq (.loop (.njlt 800 810) (fcBody node bern)) (.ins (.ncopy 803 811)))) n c)
    refine AllDone_seq (fun x => x = cI) _ _ _ n c (AllDone_of_DExec hinitD n) ?_
    intro c' hc'; subst hc'
    refine AllDone_seq (fun x => Inv Δ lam I lb j c x ∧ x.N 810 ≤ j) _ _ _ n _
      (fac_alldone_loop (Δ := Δ) (lam := lam) (I := I) (κ := κf) (Ψ := Ψf A B) (lb := lb) (j := j)
        (c₀ := c) (node := node) (bern := bern) (Qb := Qbf Δ lam) (Kw := Kwf node Δ lam)
        (Kb := Kbf node Δ lam lb) hO hb hstep n _ iInv) ?_
    intro x hx
    refine AllDone_ins _ _ hnf n x ?_
    obtain ⟨⟨hN, hLA, hres', hmem, -⟩, -, -, h811, -⟩ := hx.1
    refine ⟨⟨fun i hi _ => ?_, fun i hi => ?_, ?_⟩, ?_, ?_⟩
    · have : i ≠ 803 := by rintro rfl; exact hi (by decide)
      simp only [exec, Config.next, Config.charge, Function.update_of_ne this]; exact hN i hi
    · simp only [exec, Config.next, Config.charge]; exact hLA i hi
    · simp only [exec, Config.next, Config.charge]; exact hres'
    · intro a ha; simp only [exec, Config.next, Config.charge]; exact hmem a ha
    · simp [exec, Config.next, Config.charge, blk]; exact h811
  · show Ep I.oracle noExt (.seq (fSeq fcInit)
      (.seq (.loop (.njlt 800 810) (fcBody node bern)) (.ins (.ncopy 803 811)))) f c ≤ _
    rw [Ep_dexec_seq hinitD, Ep_seq]
    simp only [Ep_ins _ hnf]
    refine (fac_law_loop (Δ := Δ) (lam := lam) (I := I) (hs := hs) (hI := hI) (κ := κf)
      (Ψ := Ψf A B) (lb := lb) (j := j) (c₀ := c) (node := node) (bern := bern) (Qb := Qbf Δ lam)
      (Kw := Kwf node Δ lam) (Kb := Kbf node Δ lam lb) hO hb hstep f hf cI).trans (le_of_eq ?_)
    unfold Xlaw; rw [if_pos ⟨iInv, iVal⟩, iJ']
    congr 3; ring
  · show E I.oracle noExt (.seq (fSeq fcInit)
      (.seq (.loop (.njlt 800 810) (fcBody node bern)) (.ins (.ncopy 803 811)))) n
      (fun x => (x.word : ENNReal)) (fun x => (x.word : ENNReal)) c ≤ _
    have hK : ∀ t, ((Kwf node Δ lam t + Cb (Qbf Δ lam) + Kwf node Δ lam t + 1 : ℕ) : ℝ) ≤
        (μ0 : ℝ) * κf (t - 1) := fun t => by rw [hμ0]; exact hK_word node Δ lam _ t
    have hloop := fac_cost_loop (Δ := Δ) (lam := lam) (I := I) (hs := hs) (hI := hI) (κ := κf)
      (Ψ := Ψf A B) (hκ0 := κf_nonneg) (hΨ0 := Ψf_nonneg A B) (lb := lb) (j := j) (c₀ := c)
      (node := node) (bern := bern) (Qb := Qbf Δ lam) (Kw := Kwf node Δ lam)
      (Kb := Kbf node Δ lam lb) hb hstep Config.word (Or.inl rfl) (Kwf node Δ lam)
      (fun _ _ _ h1 _ => h1) (fun _ => rfl) (μ0 : ℝ) ((4 + 2 * j : ℕ) : ℝ) (by positivity)
      (by positivity) Cb hCb hCbm hK hbAll hbLaw
      (fun x => ((exec I.oracle (fun _ => false) noExt x (.ncopy 803 811)).word : ENNReal))
      (fun x hx hxj => by
        have h := (exit_cost x j hx.2.1 hxj hx.2.2.2.1 I.oracle).1
        rw [ENNReal.ofReal_natCast]
        exact_mod_cast h) n cI
    have f3 : μ0 * (A * (j + B) ^ 2) ≤ μ0 * A * B ^ 2 * (j + 1) ^ 2 := by
      have := Nat.mul_le_mul_left (μ0 * A) hjB
      calc μ0 * (A * (j + B) ^ 2) = μ0 * A * (j + B) ^ 2 := by ring
        _ ≤ μ0 * A * (B ^ 2 * (j + 1) ^ 2) := this
        _ = μ0 * A * B ^ 2 * (j + 1) ^ 2 := by ring
    calc _ ≤ E I.oracle noExt (.seq (.loop (.njlt 800 810) (fcBody node bern))
            (.ins (.ncopy 803 811))) n (fun x => (x.word : ENNReal)) (fun x => (x.word : ENNReal))
            cI := E_dexec_seq hinitD n _ _ (fun x hx _ =>
              le_trans (by exact_mod_cast hx) (E_word_ge _ n cI))
      _ = E I.oracle noExt (.loop (.njlt 800 810) (fcBody node bern)) n
            (fun x => ((exec I.oracle (fun _ => false) noExt x (.ncopy 803 811)).word : ENNReal))
            (fun x => (x.word : ENNReal)) cI := by
          rw [E_seq]; simp only [E_ins _ hnf]
      _ ≤ _ := hloop
      _ = ((cI.word + (μ0 * (A * (j + B) ^ 2) + (4 + 2 * j)) : ℕ) : ENNReal) := by
          unfold Xcost; rw [if_pos ⟨iInv, iVal⟩, iPhi', hΨj]
          rw [← Nat.cast_mul, ← Nat.cast_add, ENNReal.ofReal_natCast]; push_cast; ring
      _ ≤ _ := by
          have e : (64 * A0 Δ lam ^ 2 + 16 + μ0 * A * B ^ 2 + 6) * (j + 1) ^ 2 =
              64 * (A0 Δ lam ^ 2 * (j + 1) ^ 2) + 16 * (j + 1) ^ 2 +
                μ0 * A * B ^ 2 * (j + 1) ^ 2 + 6 * (j + 1) ^ 2 := by ring
          have : cI.word + (μ0 * (A * (j + B) ^ 2) + (4 + 2 * j)) ≤
              c.word + (64 * A0 Δ lam ^ 2 + 16 + μ0 * A * B ^ 2 + 6) * (j + 1) ^ 2 := by
            rw [e]; omega
          exact_mod_cast this
  · show E I.oracle noExt (.seq (fSeq fcInit)
      (.seq (.loop (.njlt 800 810) (fcBody node bern)) (.ins (.ncopy 803 811)))) n
      (fun x => (x.bit : ENNReal)) (fun x => (x.bit : ENNReal)) c ≤ _
    have hK : ∀ t, ((Kbf node Δ lam lb t + Cb (Qbf Δ lam) + Kbf node Δ lam lb t + 1 : ℕ) : ℝ) ≤
        ((μ0 * (lb + 1) : ℕ) : ℝ) * κf (t - 1) := fun t => by rw [hμ0]; exact hK_bit node Δ lam _ lb t
    have hloop := fac_cost_loop (Δ := Δ) (lam := lam) (I := I) (hs := hs) (hI := hI) (κ := κf)
      (Ψ := Ψf A B) (hκ0 := κf_nonneg) (hΨ0 := Ψf_nonneg A B) (lb := lb) (j := j) (c₀ := c)
      (node := node) (bern := bern) (Qb := Qbf Δ lam) (Kw := Kwf node Δ lam)
      (Kb := Kbf node Δ lam lb) hb hstep Config.bit (Or.inr rfl) (Kbf node Δ lam lb)
      (fun _ _ _ _ h2 => h2) (fun _ => rfl) ((μ0 * (lb + 1) : ℕ) : ℝ) ((4 + 2 * j : ℕ) : ℝ)
      (by positivity) (by positivity) Cb hCb hCbm hK hbAll hbLaw
      (fun x => ((exec I.oracle (fun _ => false) noExt x (.ncopy 803 811)).bit : ENNReal))
      (fun x hx hxj => by
        have h := (exit_cost x j hx.2.1 hxj hx.2.2.2.1 I.oracle).2
        rw [ENNReal.ofReal_natCast]
        exact_mod_cast h) n cI
    have f3 : μ0 * (lb + 1) * (A * (j + B) ^ 2) ≤ μ0 * A * B ^ 2 * (lb + 1) * (j + 1) ^ 2 := by
      have := Nat.mul_le_mul_left (μ0 * (lb + 1) * A) hjB
      calc μ0 * (lb + 1) * (A * (j + B) ^ 2) = μ0 * (lb + 1) * A * (j + B) ^ 2 := by ring
        _ ≤ μ0 * (lb + 1) * A * (B ^ 2 * (j + 1) ^ 2) := this
        _ = μ0 * A * B ^ 2 * (lb + 1) * (j + 1) ^ 2 := by ring
    have g1 : (j + 1) ^ 2 ≤ (lb + 1) * (j + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
    have g2 : lb ≤ (lb + 1) * (j + 1) ^ 2 := by
      have : lb + 1 ≤ (lb + 1) * (j + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    have g3 : A0 Δ lam ^ 2 * (j + 1) ^ 2 ≤ A0 Δ lam ^ 2 * ((lb + 1) * (j + 1) ^ 2) :=
      Nat.mul_le_mul_left _ g1
    calc _ ≤ E I.oracle noExt (.seq (.loop (.njlt 800 810) (fcBody node bern))
            (.ins (.ncopy 803 811))) n (fun x => (x.bit : ENNReal)) (fun x => (x.bit : ENNReal))
            cI := E_dexec_seq hinitD n _ _ (fun x _ hx =>
              le_trans (by exact_mod_cast hx) (E_bit_ge _ n cI))
      _ = E I.oracle noExt (.loop (.njlt 800 810) (fcBody node bern)) n
            (fun x => ((exec I.oracle (fun _ => false) noExt x (.ncopy 803 811)).bit : ENNReal))
            (fun x => (x.bit : ENNReal)) cI := by
          rw [E_seq]; simp only [E_ins _ hnf]
      _ ≤ _ := hloop
      _ = ((cI.bit + (μ0 * (lb + 1) * (A * (j + B) ^ 2) + (4 + 2 * j)) : ℕ) : ENNReal) := by
          unfold Xcost; rw [if_pos ⟨iInv, iVal⟩, iPhi', hΨj]
          rw [← Nat.cast_mul, ← Nat.cast_add, ENNReal.ofReal_natCast]; push_cast; ring
      _ ≤ _ := by
          have e : (64 * A0 Δ lam ^ 2 + 16 + μ0 * A * B ^ 2 + 6) * (lb + 1) * (j + 1) ^ 2 =
              64 * (A0 Δ lam ^ 2 * ((lb + 1) * (j + 1) ^ 2)) + 16 * ((lb + 1) * (j + 1) ^ 2) +
                μ0 * A * B ^ 2 * (lb + 1) * (j + 1) ^ 2 + 6 * ((lb + 1) * (j + 1) ^ 2) := by ring
          have : cI.bit + (μ0 * (lb + 1) * (A * (j + B) ^ 2) + (4 + 2 * j)) ≤
              c.bit + (64 * A0 Δ lam ^ 2 + 16 + μ0 * A * B ^ 2 + 6) * (lb + 1) * (j + 1) ^ 2 := by
            rw [e]; omega
          exact_mod_cast this

end FAC
end HCLS

end

section
namespace HCLS
namespace FAC
open HardCoreLocalSampling.Local Finset

def HypA (node : Stmt) : Prop :=
  ∀ (Δ : ℕ) (lam : ℚ), Standing Δ lam → ∀ (I : LocalInstance), ValidInput I Δ →
    ∀ (κ Ψ : ℕ → ℝ), (∀ f, 0 ≤ κ f) → ∀ (lb j : ℕ) (c₀ : Config), (∀ f < j, frCur Δ c₀ f ≤ Δ + 1) →
    OracleOK I.oracle Δ lb → ParamsOK Δ lam c₀ →
    ∀ (c : Config), Inv Δ lam I lb j c₀ c → j < c.N 810 → c.N 813 = 3 →
    c.N 814 < frD Δ c (c.N 810 - 1) → ∀ (V : ℕ),
    fsz Δ * (c.N 810 + 1) + Δ + 4 ≤ V → Qmax Δ lam ≤ V → VC Δ lam ≤ V →
    ∀ (Qb : ℕ), Qmax Δ lam ≤ Qb → QS Δ lam ≤ Qb → ∀ (Kw Kb : ℕ → ℕ),
    100 * Ch V ≤ Kw (c.N 810) → 100 * (Ch V + lb) ≤ Kb (c.N 810) →
    StepOK Δ lam I κ Ψ lb j c₀ node Qb Kw Kb c

def HypB (node : Stmt) : Prop :=
  ∀ (Δ : ℕ) (lam : ℚ), Standing Δ lam → ∀ (I : LocalInstance), ValidInput I Δ →
    ∀ (κ Ψ : ℕ → ℝ), (∀ f, 0 ≤ κ f) → ∀ (lb j : ℕ) (c₀ : Config), (∀ f < j, frCur Δ c₀ f ≤ Δ + 1) →
    OracleOK I.oracle Δ lb → ParamsOK Δ lam c₀ →
    ∀ (c : Config), Inv Δ lam I lb j c₀ c → j < c.N 810 → c.N 813 = 3 →
    frD Δ c (c.N 810 - 1) ≤ c.N 814 → ∀ (V : ℕ),
    fsz Δ * (c.N 810 + 1) + Δ + 4 ≤ V → Qmax Δ lam ≤ V → VC Δ lam ≤ V →
    ∀ (Qb : ℕ), Qmax Δ lam ≤ Qb → QS Δ lam ≤ Qb → ∀ (Kw Kb : ℕ → ℕ),
    100 * Ch V ≤ Kw (c.N 810) → 100 * (Ch V + lb) ≤ Kb (c.N 810) →
    StepOK Δ lam I κ Ψ lb j c₀ node Qb Kw Kb c

def HypC (node : Stmt) : Prop :=
  ∀ (Δ : ℕ) (lam : ℚ), Standing Δ lam → ∀ (I : LocalInstance), ValidInput I Δ →
    ∀ (κ Ψ : ℕ → ℝ), (∀ f, 0 ≤ κ f) → ∀ (lb j : ℕ) (c₀ : Config), (∀ f < j, frCur Δ c₀ f ≤ Δ + 1) →
    OracleOK I.oracle Δ lb → ParamsOK Δ lam c₀ → NodeSpec node → (∀ f, 0 ≤ Ψ f) →
    (∀ f, κ f * (3 + ItQ Δ lam) + (1 - (gQ Δ lam : ℝ) / 2) * Ψ (f + 1) ≤ Ψ f) →
    ∀ (c : Config), Inv Δ lam I lb j c₀ c → j < c.N 810 → c.N 813 = 0 →
    ∀ (V : ℕ), fsz Δ * (c.N 810 + 1) + Δ + 4 ≤ V → Qmax Δ lam ≤ V →
    ∀ (Qb : ℕ), Qmax Δ lam ≤ Qb → ∀ (Kw Kb : ℕ → ℕ),
    100 * Ch V + nodeK node Δ lam * c.N 810 ^ 2 ≤ Kw (c.N 810) →
    100 * (Ch V + lb) + nodeK node Δ lam * (lb + 1) * c.N 810 ^ 2 ≤ Kb (c.N 810) →
    StepOK Δ lam I κ Ψ lb j c₀ node Qb Kw Kb c

theorem stepHyp_of (node : Stmt) (hn : NodeSpec node) (hA : HypA node) (hB : HypB node)
    (hC : HypC node) : StepHyp node := by
  intro Δ lam hs A B hpot I lb j c₀ hI hO hP0 hcur0 c hinv hjt
  have h813 := hinv.2.2.2.2.1
  set t := c.N 810 with htdef
  have hV : fsz Δ * (t + 1) + Δ + 4 ≤ Vt Δ lam t := by
    unfold Vt MC
    have : fsz Δ * (t + 1) ≤ fsz Δ * (t + 2) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hVQ : Qmax Δ lam ≤ Vt Δ lam t := by unfold Vt MC; omega
  have hVc : VC Δ lam ≤ Vt Δ lam t := by unfold Vt MC; omega
  have hQb : Qmax Δ lam ≤ Qbf Δ lam := by unfold Qbf; omega
  have hQb2 : QS Δ lam ≤ Qbf Δ lam := by unfold Qbf; omega
  have hKw : 100 * Ch (Vt Δ lam t) ≤ Kwf node Δ lam t := by unfold Kwf; omega
  have hKb : 100 * (Ch (Vt Δ lam t) + lb) ≤ Kbf node Δ lam lb t := by unfold Kbf; omega
  rcases (show c.N 813 = 0 ∨ c.N 813 = 1 ∨ c.N 813 = 2 ∨ c.N 813 = 3 by omega) with
    h0 | h1 | h2 | h3
  · exact hC Δ lam hs I hI κf (Ψf A B) κf_nonneg lb j c₀ hcur0 hO hP0 hn (Ψf_nonneg A B) hpot c
      hinv hjt h0 (Vt Δ lam t) hV hVQ (Qbf Δ lam) hQb _ _ (le_refl _) (le_refl _)
  · exact step_stage2 (Δ := Δ) (lam := lam) (I := I) (hs := hs) (hI := hI) (κ := κf)
      (Ψ := Ψf A B) (hκ := κf_nonneg) (lb := lb) (j := j) (c₀ := c₀) (hO := hO) (hP0 := hP0)
      (node := node) c hinv hjt h1 (Vt Δ lam t) hV hVQ (Qbf Δ lam) hQb _ _ hKw hKb
  · exact step_fair (Δ := Δ) (lam := lam) (I := I) (hs := hs) (hI := hI) (κ := κf)
      (Ψ := Ψf A B) (lb := lb) (j := j) (c₀ := c₀) (hcur0 := hcur0) (hO := hO) (hP0 := hP0)
      (node := node) c hinv hjt h2 (Vt Δ lam t) hV (Qbf Δ lam) (by unfold Qbf; omega) _ _ hKw hKb
  · by_cases hsi : c.N 814 < frD Δ c (t - 1)
    · exact hA Δ lam hs I hI κf (Ψf A B) κf_nonneg lb j c₀ hcur0 hO hP0 c hinv hjt h3 hsi
        (Vt Δ lam t) hV hVQ hVc (Qbf Δ lam) hQb hQb2 _ _ hKw hKb
    · exact hB Δ lam hs I hI κf (Ψf A B) κf_nonneg lb j c₀ hcur0 hO hP0 c hinv hjt h3 (not_lt.mp hsi)
        (Vt Δ lam t) hV hVQ hVc (Qbf Δ lam) hQb hQb2 _ _ hKw hKb

end FAC
end HCLS

end

section
namespace HCLS
open HardCoreLocalSampling.Local Finset

def facCode (node bern : Stmt) : Stmt := FAC.facCode node bern

theorem facCode_spec (node bern : Stmt) (hn : NodeSpec node) (hb : BernSpec bern) :
    FacSpec (facCode node bern) := by
  apply FAC.facCode_spec_of node bern hn hb
  · apply FAC.stepHyp_of node hn
    · intro Δ lam hs I hI κ Ψ hκ lb j c₀ hcur0 hO hP0 c hinv hjt h3 hsi V hV hVQ hVc Qb hQb hQb2
        Kw Kb hKw hKb
      exact FAC.step_samp_lt (Δ := Δ) (lam := lam) (I := I) (hs := hs) (hI := hI) (κ := κ)
        (Ψ := Ψ) (hκ := hκ) (lb := lb) (j := j) (c₀ := c₀) (hcur0 := hcur0) (hO := hO)
        (hP0 := hP0) (node := node) (c := c) (hinv := hinv) (hjt := hjt) (h3 := h3) (hsi := hsi)
        (V := V) (hV := hV) (hVQ := hVQ) (hVc := hVc) (Qb := Qb) (hQb := hQb) (hQb2 := hQb2)
        (Kw := Kw) (Kb := Kb) (hKw := hKw) (hKb := hKb)
    · intro Δ lam hs I hI κ Ψ hκ lb j c₀ hcur0 hO hP0 c hinv hjt h3 hsi V hV hVQ hVc Qb hQb hQb2
        Kw Kb hKw hKb
      exact FAC.step_samp_end (Δ := Δ) (lam := lam) (I := I) (hs := hs) (hI := hI) (κ := κ)
        (Ψ := Ψ) (hκ := hκ) (lb := lb) (j := j) (c₀ := c₀) (hcur0 := hcur0) (hO := hO)
        (hP0 := hP0) (node := node) (c := c) (hinv := hinv) (hjt := hjt) (h3 := h3) (hsi := hsi)
        (V := V) (hV := hV) (hVQ := hVQ) (hVc := hVc) (Qb := Qb) (hQb := hQb) (hQb2 := hQb2)
        (Kw := Kw) (Kb := Kb) (hKw := hKw) (hKb := hKb)
    · intro Δ lam hs I hI κ Ψ hκ lb j c₀ hcur0 hO hP0 hn' hΨ0 hΨ c hinv hjt h0 V hV hVQ Qb hQb
        Kw Kb hKw hKb
      exact FAC.step_fresh (Δ := Δ) (lam := lam) (I := I) (hs := hs) (hI := hI) (κ := κ)
        (Ψ := Ψ) (hκ := hκ) (lb := lb) (j := j) (c₀ := c₀) (hcur0 := hcur0) (hO := hO)
        (hP0 := hP0) (node := node) (hn := hn') (hΨ0 := hΨ0) (hΨ := hΨ) c hinv hjt h0 V hV hVQ
        Qb hQb Kw Kb hKw hKb
  · intro Δ lam hs I hI κ Ψ lb c hu hlab hPar hcur hD hres hr hS V hV hVc
    exact FAC.init_ok Δ lam I hs hI κ Ψ lb c hu hlab hPar hcur hD hres hr hS V hV hVc

end HCLS

end


